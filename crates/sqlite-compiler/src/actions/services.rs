use std::mem;
use std::sync::Arc;

use core::random::sqlite3_randomness;
use core::sqliteint::*;
use vfs::os::{vfs_find, VfsEntropy};
use vm::Operand;

use crate::alter::{RenameProvenance, RenameServices};
use crate::build::{catalog, tables};
use crate::expr::analysis_subqueries as subquery;
use crate::expr::ast_affinity::{self as ast, AstCopy};
use crate::expr::emit::{ExprCodeState, ExprEmitServices};
use crate::expr::matching_aggregates::{expr_compare, AggregateAst, ExprComparison};
use crate::resolve::{self, Resolver, ResolverServices};
use crate::select::{emit, output, resolve_aggregate, rewrite};
use crate::trigger::{TriggerCodeServices, TriggerDdlServices};
use crate::where_plan::{emit as scan, terms_stats as terms};
use crate::wherecode::{InLoopIndex, WhereCodeServices, WhereLowerer};
use crate::whereint::WhereInfo;
use crate::whereint::*;
use crate::window::{self, WindowAst, WindowCompare, WindowRewriteHost};

use super::{internal, CompilerActions, Context};

pub(super) fn random_suffix() -> DbResult<u32> {
    let vfs = vfs_find(None)?;
    let entropy = vfs.as_deref().map(VfsEntropy);
    let mut bytes = [0; 4];
    sqlite3_randomness(
        entropy
            .as_ref()
            .map(|source| source as &dyn core::random::EntropySource),
        Some(&mut bytes),
    )?;
    Ok(u32::from_ne_bytes(bytes))
}

impl CompilerActions {
    pub(super) fn unmap_discarded_rename_expr(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        expr: &mut Expr,
    ) -> DbResult<()> {
        if ctx.tail().mode.in_rename_object() {
            crate::alter::unmap_rename_expr(ctx, self, expr)?;
        }
        Ok(())
    }

    pub(super) fn with_lowerer<T>(
        &mut self,
        lower: impl FnOnce(&mut WhereLowerer<Self>) -> T,
    ) -> T {
        let mut lowerer = WhereLowerer(mem::take(self));
        let result = lower(&mut lowerer);
        *self = lowerer.0;
        result
    }

    fn select(&self, id: SelectId) -> DbResult<&Select> {
        self.external_selects
            .iter()
            .find(|select| select.id == Some(id))
            .ok_or_else(|| internal("missing external SELECT scope"))
    }

    pub(super) fn next_expression_id(&mut self) -> DbResult<ExprId> {
        let id = self.next_expr;
        self.next_expr = id.checked_add(1).ok_or_else(|| {
            DbError::new(ResultCode::TOOBIG, "too many parser expression identities")
        })?;
        Ok(ExprId(id))
    }

    pub(super) fn remember_expression_name(
        &mut self,
        term: &mut ExprListItem,
        list: ExprListId,
        index: usize,
    ) -> DbResult<()> {
        let item = u16::try_from(index)
            .map_err(|_| internal("rename expression index out of range"))?;
        self.rename_names.try_reserve(1)?;
        let id = u32::try_from(self.rename_names.len() + 1)
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many rename expression names"))?;
        self.rename_names.push(RenameTarget::ExpressionListName { list, item });
        // Named result/SET items in a rename parse are not ORDER BY terms.
        // Keep their occurrence key in the unused reference slot across moves and copies.
        term.reference = ExprListRef::OrderBy {
            result_column: (id >> 16) as u16,
            alias: id as u16,
        };
        Ok(())
    }

    fn ast_copy<T>(
        &mut self,
        retain: &mut dyn FnMut(CteUseId) -> DbResult<()>,
        copy: impl FnOnce(&mut AstCopy<'_>) -> DbResult<T>,
    ) -> DbResult<T> {
        copy(&mut AstCopy::new(retain, &mut || self.next_expression_id()))
    }

    fn copy_query_references<T>(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        copy: impl FnOnce(&mut AstCopy<'_>) -> DbResult<T>,
    ) -> DbResult<T> {
        self.ast_copy(
            &mut |id| {
                let usage = ctx.cte_use_mut(id)?;
                usage.uses = usage
                    .uses
                    .checked_add(1)
                    .ok_or_else(|| DbError::new(ResultCode::TOOBIG, "too many CTE references"))?;
                Ok(())
            },
            copy,
        )
    }
}

impl RenameProvenance for CompilerActions {
    fn expression_targets(&self, expr: &Expr) -> (Option<RenameTarget>, Option<RenameTarget>) {
        (super::schema::expression_target(expr), None)
    }

    fn source_target(&self, source: &SrcItem) -> Option<RenameTarget> {
        self.rename_sources.get(&source.cursor?).copied()
    }

    fn using_list_id(&self, source: &SrcItem) -> Option<IdListId> {
        self.rename_using.get(&source.cursor?).copied()
    }

    fn expression_name_target(&self, term: &ExprListItem) -> Option<RenameTarget> {
        let ExprListRef::OrderBy {
            result_column,
            alias,
        } = term.reference else {
            return None;
        };
        let id = (u32::from(result_column) << 16) | u32::from(alias);
        self.rename_names.get(id.checked_sub(1)? as usize).copied()
    }

    fn trigger_columns_id(&self, _: &Trigger) -> Option<IdListId> {
        self.rename_trigger_columns
    }

    fn insert_columns_id(&self, sources: &SrcList) -> Option<IdListId> {
        self.rename_insert_columns
            .get(&sources.0.first()?.cursor?)
            .copied()
    }
}

impl RenameServices for CompilerActions {
    fn ensure_trigger_columns(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        db: DbId,
        table: TableId,
    ) -> DbResult<()> {
        let views = self.views.clone();
        tables::view_get_column_names(ctx, self, db, table, &views, random_suffix)
    }

    fn prepare_rename_select(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        select: &mut Select,
    ) -> DbResult<()> {
        resolve_aggregate::select_prep(ctx, self, select, &mut ResolverScopes::default(), None)
    }

    fn resolve_rename_expressions(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        scopes: &mut ResolverScopes<'_>,
        scope: NameContextId,
        expr: Option<&mut Expr>,
        list: Option<&mut ExprList>,
    ) -> DbResult<()> {
        let mut resolver = Resolver::new(self, scopes);
        if let Some(expr) = expr {
            resolver.resolve_expr_names(ctx, scope, expr)?;
        }
        if let Some(list) = list {
            resolver.resolve_expr_list_names(ctx, scope, list)?;
        }
        Ok(())
    }

    fn rename_source_table<'a>(
        &'a self,
        ctx: &'a mut Context<'_, '_, '_>,
        source: &SrcItem,
    ) -> DbResult<&'a Table> {
        self.source_table(ctx, source).map(|(table, _)| table)
    }

    fn copy_rename_sources(&mut self, sources: &SrcList) -> DbResult<SrcList> {
        self.with_ast_copy(|copy| copy.src_list_dup(sources, false))
    }

    fn copy_rename_with(&mut self, with: &With) -> DbResult<With> {
        self.with_ast_copy(|copy| copy.with_dup(with))
    }

    fn with_rename_ctes<T>(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        with: With,
        inspect: impl FnOnce(&mut Self, &mut Context<'_, '_, '_>) -> DbResult<T>,
    ) -> DbResult<T> {
        ctx.rename_cte_scopes.try_reserve(1)?;
        ctx.rename_cte_scopes.push(with);
        let result = inspect(self, ctx);
        ctx.rename_cte_scopes.pop();
        result
    }
}

impl TriggerCodeServices for CompilerActions {
    fn with_ast_copy<T>(
        &mut self,
        copy: impl FnOnce(&mut AstCopy<'_>) -> DbResult<T>,
    ) -> DbResult<T> {
        // Copies for inspection, lowering or replacement are not additional query references.
        self.ast_copy(&mut |_| Ok(()), copy)
    }
}

impl ExprEmitServices for CompilerActions {
    fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
        self.with_ast_copy(|copy| copy.expr_dup(expr, false))
    }

    fn aggregate(&self, id: AggInfoId) -> DbResult<&AggInfo> {
        self.aggregates
            .get(id.0 as usize)
            .ok_or_else(|| internal("missing statement aggregate descriptor"))
    }

    fn code_subselect(&mut self, ctx: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<Register> {
        subquery::code_subselect(ctx, self, expr)
    }

    fn code_in(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        expr: &Expr,
        if_false: Operand,
        if_null: Operand,
        state: &mut ExprCodeState,
    ) -> DbResult<()> {
        subquery::expr_code_in(ctx, self, expr, if_false, if_null, state)
    }
}

impl subquery::SubqueryServices for CompilerActions {
    fn select(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        select: &mut Select,
        dest: &mut SelectDest,
    ) -> DbResult<()> {
        self.with_lowerer(|lowerer| emit::sqlite3_select(ctx, lowerer, select, dest).map(|_| ()))
    }

    fn affinity(&mut self, ctx: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<Affinity> {
        self.expr_affinity(ctx, expr)
    }
}

impl SelectPrepServices for CompilerActions {
    fn convert_compound(
        &mut self,
        _: &mut Context<'_, '_, '_>,
        select: &mut Select,
    ) -> DbResult<()> {
        rewrite::convert_compound_select_to_subquery(select)
    }

    fn resolve_cte(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        expansion: &mut SelectExpansion,
        source: &mut SrcItem,
    ) -> DbResult<bool> {
        rewrite::resolve_from_term_to_cte(ctx, self, expansion, source, random_suffix)
    }

    fn lookup_table(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        source: &SrcItem,
    ) -> DbResult<(DbId, TableId)> {
        catalog::locate_table_item(ctx, LocateFlags::default(), source)?
            .ok_or_else(|| internal("table lookup returned no result"))
    }

    fn copy_view(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        db: DbId,
        table: TableId,
    ) -> DbResult<Box<Select>> {
        let views = self.views.clone();
        tables::view_get_column_names(ctx, self, db, table, &views, random_suffix)?;
        let TableKind::View { select } = &ctx.catalog_table(db, table)?.kind else {
            return Err(internal("view lookup returned a non-view"));
        };
        self.with_ast_copy(|copy| copy.select_dup(select, false))
            .map(Box::new)
    }

    fn expand_subquery(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        source: &mut SrcItem,
    ) -> DbResult<()> {
        rewrite::sqlite3_expand_subquery(ctx, self, source, random_suffix)
    }

    fn lookup_index(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        source: &mut SrcItem,
    ) -> DbResult<()> {
        let table = source
            .table
            .ok_or_else(|| internal("index source has no table"))?;
        if !matches!(source.arguments, SourceArguments::IndexedBy { .. }) {
            return Ok(());
        }
        let db = if Context::is_transient_table_id(table) {
            None
        } else {
            Some(self.database_for_table(ctx, table)?)
        };
        rewrite::sqlite3_indexed_by_lookup(ctx, db, source)
    }

    fn process_join(&mut self, ctx: &mut Context<'_, '_, '_>, select: &mut Select) -> DbResult<()> {
        output::process_join(ctx, self, select)
    }

    fn source_table<'a>(
        &'a self,
        ctx: &'a mut Context<'_, '_, '_>,
        source: &SrcItem,
    ) -> DbResult<(&'a Table, Option<DbId>)> {
        let id = source
            .table
            .ok_or_else(|| internal("unbound source table"))?;
        if Context::is_transient_table_id(id) {
            return Ok((ctx.transient_table(id)?, None));
        }
        let db = self.database_for_table(ctx, id)?;
        Ok((ctx.catalog_table(db, id)?, Some(db)))
    }

    fn rowid_alias<'a>(&self, table: &'a Table) -> Option<&'a [u8]> {
        subquery::rowid_alias(table)
    }

    fn match_nested_name(&self, item: &ExprListItem, table: &[u8]) -> bool {
        resolve::match_e_name(item, None, Some(table), None, false).is_some()
    }

    fn unmap_star_token(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        star: &Expr,
    ) -> DbResult<()> {
        if let Some(target) = super::schema::expression_target(star) {
            ctx.tail().rename_tokens.unmap(target);
        }
        Ok(())
    }

    fn resolve_select_names(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        select: &mut Select,
        scopes: &mut ResolverScopes<'_>,
        outer: Option<NameContextId>,
    ) -> DbResult<()> {
        Resolver::new(self, scopes).resolve_select_names(ctx, select, outer)
    }

    fn subquery_column_types(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        id: TableId,
        select: &Select,
        affinity: Affinity,
    ) -> DbResult<()> {
        let snapshot = ctx.transient_table_owned(id)?;
        let mut table = rewrite::transient_table(
            snapshot.name,
            snapshot.columns,
            TableKind::View {
                select: Box::default(),
            },
        );
        table.flags = snapshot.flags;
        output::subquery_column_types(ctx, self, &mut table, select, affinity)?;
        let descriptor = ctx.transient_table_mut(id)?;
        descriptor.columns = table.columns;
        descriptor.flags = table.flags;
        descriptor.row_size_estimate = table.row_size_estimate;
        Ok(())
    }
}

use resolve_aggregate::{SelectExpansion, SelectPrepServices};

impl TriggerDdlServices for CompilerActions {
    fn fix_trigger_sources(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        db: DbId,
        name: Token<'_>,
        sources: &mut SrcList,
    ) -> DbResult<()> {
        tables::fix_trigger_sources(ctx, db, name, sources)
    }

    fn fix_trigger_body(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        db: DbId,
        trigger: &mut Trigger,
    ) -> DbResult<()> {
        tables::fix_trigger_body(ctx, db, trigger)
    }
}

impl ResolverServices for CompilerActions {
    fn result_columns(&self, select: SelectId) -> DbResult<&ExprList> {
        Ok(&self.select(select)?.result)
    }

    fn copy_external_alias(&mut self, select: SelectId, column: usize) -> DbResult<Expr> {
        let selects = mem::take(&mut self.external_selects);
        let result = selects
            .iter()
            .find(|query| query.id == Some(select))
            .and_then(|query| query.result.0.get(column))
            .ok_or_else(|| internal("missing external SELECT alias"))
            .and_then(|item| ExprEmitServices::duplicate_expr(self, &item.expr));
        self.external_selects = selects;
        result
    }

    fn with_window_definitions<T>(
        &mut self,
        select: SelectId,
        update: impl FnOnce(&mut Self, &[Window]) -> DbResult<T>,
    ) -> DbResult<T> {
        let selects = mem::take(&mut self.external_selects);
        let result = selects
            .iter()
            .find(|query| query.id == Some(select))
            .ok_or_else(|| internal("missing window definition scope"))
            .and_then(|query| update(self, &query.window_defs));
        self.external_selects = selects;
        result
    }

    fn link_external_window(&mut self, select: SelectId, window: &Window) -> DbResult<()> {
        let mut selects = mem::take(&mut self.external_selects);
        let result = selects
            .iter_mut()
            .find(|query| query.id == Some(select))
            .ok_or_else(|| internal("missing window owner SELECT"))
            .and_then(|query| window::window_link(self, query, window, None));
        self.external_selects = selects;
        result
    }

    fn remap_column_tokens(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        original: &Expr,
        bound: &mut Expr,
        table_uses_alias: bool,
    ) -> DbResult<()> {
        if ctx.tail().mode.in_rename_object() {
            super::schema::remap_column(ctx, original, bound, table_uses_alias)?;
        }
        Ok(())
    }

    fn remember_window_function(&mut self, id: FunctionId, function: &FuncDef) -> DbResult<()> {
        if !self.window_functions.contains_key(&id) {
            self.window_functions.try_reserve(1)?;
            self.window_functions.insert(
                id,
                Arc::new(FuncDef {
                    name: Arc::clone(&function.name),
                    arity: function.arity,
                    encoding: function.encoding,
                    flags: function.flags,
                    implementation: function.implementation.clone(),
                    destructor: function.destructor.clone(),
                }),
            );
        }
        Ok(())
    }
}

impl output::SelectOutputCatalog for CompilerActions {
    fn table<'a>(
        &'a mut self,
        ctx: &'a mut Context<'_, '_, '_>,
        table: TableId,
    ) -> DbResult<&'a Table> {
        if Context::is_transient_table_id(table) {
            return ctx.transient_table(table);
        }
        let db = self.database_for_table(ctx, table)?;
        ctx.catalog_table(db, table)
    }

    fn create_column(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        source: &mut SrcItem,
        index: u16,
    ) -> DbResult<Expr> {
        let mut sources = SrcList::default();
        sources.0.try_reserve_exact(1)?;
        sources.0.push(mem::take(source));
        let result = resolve::create_column_expr(ctx, self, &mut sources, 0, i32::from(index));
        *source = sources.0.pop().expect("single source");
        result
    }
}

impl output::SelectOutputTypes for CompilerActions {
    fn affinity(&mut self, ctx: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<Affinity> {
        self.expr_affinity(ctx, expr)
    }

    fn data_type(&mut self, ctx: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<u32> {
        ast::expr_data_type(Some(expr), |id| ctx.table_for_affinity(id))
    }
}

impl rewrite::SelectRewriteAst for CompilerActions {
    fn duplicate_select(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        select: &Select,
    ) -> DbResult<Select> {
        self.copy_query_references(ctx, |copy| copy.select_dup(select, false))
    }

    fn duplicate_pushed_predicate(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        predicate: &Expr,
    ) -> DbResult<Expr> {
        self.copy_query_references(ctx, |copy| copy.expr_dup(predicate, false))
    }
}

impl WherePlanner for CompilerActions {
    fn where_find_term<'a>(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        clauses: (&'a WhereClause, &[&'a WhereClause]),
        column: (CursorId, i16),
        not_ready: Bitmask,
        operators: u32,
        index: Option<&Index>,
    ) -> DbResult<Option<&'a WhereTerm>> {
        terms::where_find_term(ctx, self, clauses, column, not_ready, operators, index)
    }

    fn where_might_rerun_after_write(select: Option<&Select>, writes: DbMask) -> bool {
        terms::where_might_rerun_after_write(select, writes)
    }
}

impl WhereCodeServices for CompilerActions {
    fn where_begin(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        source: &SrcList,
        predicate: Option<&Expr>,
        flags: WhereFlags,
        cursor: Option<CursorId>,
    ) -> DbResult<WhereInfo> {
        let mut source = self.with_ast_copy(|copy| copy.src_list_dup(source, false))?;
        self.with_lowerer(|lowerer| {
            scan::where_begin(
                ctx,
                lowerer,
                scan::WhereBegin {
                    source: &mut source,
                    predicate,
                    order_by: None,
                    result: None,
                    select: None,
                    options: WherePlanOptions {
                        select: None,
                        flags,
                        auxiliary: cursor.map_or(WhereAuxiliary::None, WhereAuxiliary::IndexCursor),
                    },
                },
            )
        })
    }

    fn where_end(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        source: &SrcList,
        info: WhereInfo,
    ) -> DbResult<()> {
        self.with_lowerer(|lowerer| scan::where_end(ctx, lowerer, source, info))
    }

    fn duplicate_source(&mut self, source: &SrcItem) -> DbResult<SrcItem> {
        self.with_ast_copy(|copy| copy.src_item_dup(source, false))
    }

    fn find_in_loop(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        expr: &Expr,
    ) -> DbResult<InLoopIndex> {
        let index = subquery::find_in_index(
            ctx,
            self,
            expr,
            InIndexFlags::LOOP,
            false,
            &mut ExprCodeState::default(),
        )?;
        Ok(InLoopIndex {
            kind: index.kind,
            cursor: index
                .cursor
                .ok_or_else(|| internal("IN loop has no cursor"))?,
            columns: index.columns,
        })
    }

    fn code_rhs_of_in(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        expr: &Expr,
        cursor: CursorId,
    ) -> DbResult<()> {
        subquery::code_rhs_of_in(
            ctx,
            self,
            expr,
            cursor,
            InRhsBloom::Disallow,
            &mut ExprCodeState::default(),
        )
        .map(|_| ())
    }

    fn expr_affinity(&mut self, ctx: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<Affinity> {
        ast::expr_affinity(expr, |id| ctx.table_for_affinity(id))
    }

    fn expr_can_be_null(&mut self, ctx: &mut Context<'_, '_, '_>, expr: &Expr) -> DbResult<bool> {
        subquery::expr_can_be_null(ctx, self, expr)
    }

    fn expr_is_table_constant(&mut self, expr: &Expr, cursor: CursorId) -> DbResult<bool> {
        subquery::expr_is_table_constant(expr, cursor, false)
    }

    fn primary_key_info(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        table: TableId,
    ) -> DbResult<Arc<KeyInfo>> {
        let db = self.database_for_table(ctx, table)?;
        let table = ctx.catalog_table_owned(db, table)?;
        let id = catalog::primary_key_index(ctx, db, &table.indexes)?
            .ok_or_else(|| internal("missing primary key index"))?;
        ctx.catalog_index_key_info(db, id)
    }

    fn transient_index(&self, id: IndexId) -> Option<&Index> {
        let index = u32::MAX.checked_sub(id.0)? as usize;
        self.indexes.get(index)
    }
}

impl scan::WhereEmitServices for CompilerActions {
    fn install_transient_index(&mut self, index: Index) -> DbResult<IndexId> {
        let position = u32::try_from(self.indexes.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many transient indexes"))?;
        self.indexes.try_reserve(1)?;
        self.indexes.push(index);
        Ok(IndexId(u32::MAX - position))
    }
}

impl AggregateAst for CompilerActions {
    fn duplicate_full(&mut self, expr: &Expr) -> DbResult<Expr> {
        ExprEmitServices::duplicate_expr(self, expr)
    }

    fn affinity(&mut self, ctx: &Context<'_, '_, '_>, expr: &Expr) -> DbResult<Affinity> {
        ast::expr_affinity(expr, |table| ctx.table_for_affinity(table))
    }
}

impl emit::SelectEmitServices for CompilerActions {
    fn new_aggregate(&mut self) -> DbResult<AggInfoId> {
        let id = u32::try_from(self.aggregates.len())
            .map_err(|_| DbError::new(ResultCode::TOOBIG, "too many aggregate descriptors"))?;
        self.aggregates.try_reserve(1)?;
        self.aggregates.push(AggInfo::default());
        Ok(AggInfoId(id))
    }

    fn publish_aggregate(&mut self, id: AggInfoId, info: &AggInfo) -> DbResult<()> {
        let slot = self
            .aggregates
            .get_mut(id.0 as usize)
            .ok_or_else(|| internal("missing aggregate to publish"))?;
        let mut columns = Vec::new();
        columns.try_reserve_exact(info.columns.len())?;
        columns.extend(
            info.columns
                .iter()
                .map(|column| AggInfoColumn { ..*column }),
        );
        let mut functions = Vec::new();
        functions.try_reserve_exact(info.functions.len())?;
        functions.extend(
            info.functions
                .iter()
                .map(|function| AggInfoFunc { ..*function }),
        );
        *slot = AggInfo {
            columns,
            functions,
            ..*info
        };
        Ok(())
    }
}

impl WindowAst for CompilerActions {
    fn duplicate_expr(&mut self, expr: &Expr) -> DbResult<Expr> {
        ExprEmitServices::duplicate_expr(self, expr)
    }

    fn duplicate_list(&mut self, list: &ExprList) -> DbResult<ExprList> {
        self.with_ast_copy(|copy| copy.expr_list_dup(list, false))
    }

    fn constant(&mut self, expr: &mut Expr) -> bool {
        subquery::expr_is_constant(None, expr).is_ok_and(|constant| constant)
    }

    fn rename_expr_unmap(&mut self, parse: &mut Parse<'_>, expr: &Expr) {
        crate::alter::sqlite3_rename_expr_unmap(parse, self, expr);
    }

    fn compare_expr(&mut self, left: &Expr, right: &Expr) -> WindowCompare {
        match expr_compare(None, Some(left), Some(right), None) {
            Ok(ExprComparison::Equal) => WindowCompare::Equal,
            Ok(ExprComparison::Different) => WindowCompare::Different,
            _ => WindowCompare::Indeterminate,
        }
    }

    fn is_integer(&mut self, expr: &Expr) -> DbResult<bool> {
        Ok(subquery::expr_is_integer(expr, None, false)?.is_some())
    }
}

impl WindowRewriteHost for CompilerActions {
    fn preserve_aggregates(&mut self, select: &mut Select) -> DbResult<()> {
        if let Some(id) = select.id {
            let copy = self.with_ast_copy(|copy| copy.select_dup(select, false))?;
            if let Some(slot) = self
                .external_selects
                .iter_mut()
                .find(|query| query.id == Some(id))
            {
                *slot = copy;
            } else {
                self.external_selects.try_reserve(1)?;
                self.external_selects.push(copy);
            }
        }
        crate::expr::matching_aggregates::freeze_aggregate_columns(select);
        Ok(())
    }

    fn reserve_subquery_table(&mut self, ctx: &mut Context<'_, '_, '_>) -> DbResult<TableId> {
        ctx.store_transient_table(rewrite::transient_table(
            Box::from(&b"window"[..]),
            Vec::new(),
            TableKind::View {
                select: Box::default(),
            },
        ))
    }

    fn finish_subquery_table(
        &mut self,
        ctx: &mut Context<'_, '_, '_>,
        table: TableId,
        query: &mut Select,
    ) -> DbResult<()> {
        resolve_aggregate::select_prep(ctx, self, query, &mut ResolverScopes::default(), None)?;
        let columns = output::columns_from_expr_list(ctx, self, &query.result, random_suffix)?;
        ctx.transient_table_mut(table)?.columns = columns;
        self.subquery_column_types(ctx, table, query, Affinity::None)
    }

    fn function(&mut self, id: FunctionId) -> DbResult<Arc<FuncDef>> {
        self.window_functions
            .get(&id)
            .cloned()
            .ok_or_else(|| internal("missing bound window function"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::delete::tests::{column, Host, PARENT};
    use crate::select::rewrite::SelectRewriteAst;
    use crate::spine::CompileState;
    use std::num::NonZeroU32;
    use syntax::tokenize::ParseOptions;

    #[test]
    fn persisting_detached_aggregate_guard_preserves_the_original_lowering() {
        use crate::expr::emit::ExprEmitter;
        use crate::expr::matching_aggregates::{expr_analyze_aggregates, AggregateScope};
        use crate::select::emit::SelectEmitServices;
        use syntax::parse::{TK_IF_NULL_ROW, TK_INTEGER};
        use vm::Opcode;

        let literal = |value| {
            let mut expr = Expr::new(ExprOp::Token(TK_INTEGER), ExprOrigin::Offset(0));
            expr.literal = ExprLiteral::Integer(value);
            expr.flags.insert(ExprFlags::INT_VALUE);
            expr
        };
        let mut host = Host::new();
        let program = crate::delete::tests::compile(&mut host, |ctx, _| {
            let mut actions = CompilerActions::default();
            let cursor = ctx.alloc_cursors(NonZeroU32::MIN)?;
            let source = SrcList(vec![SrcItem {
                table: Some(PARENT),
                cursor: Some(cursor),
                ..SrcItem::default()
            }]);
            let mut guard = Expr::new(ExprOp::Token(TK_IF_NULL_ROW), ExprOrigin::Offset(0));
            guard.table_or_register = cursor.0 as i32;
            guard.left = Some(Box::new(literal(7)));
            let mut tree = Select::default();
            ast::expr_list_append(&mut tree.result, guard)?;
            let id = actions.new_aggregate()?;
            let mut info = AggInfo::default();
            let mut scope = AggregateScope {
                sources: &source,
                id,
                info: &mut info,
                group_by: None,
                mode: AggregateAnalysisMode::Discover,
            };
            expr_analyze_aggregates(ctx, &mut actions, &mut scope, &mut tree.result.0[0].expr)?;
            let original = scope.info.columns[0].expr;
            actions.preserve_aggregates(&mut tree)?;
            let guard = &mut tree.result.0[0].expr;
            guard.left = Some(Box::new(literal(9)));
            expr_analyze_aggregates(ctx, &mut actions, &mut scope, guard)?;
            assert_eq!(guard.aggregate_index, 1);
            assert_eq!(scope.info.columns[0].expr, original);
            assert_ne!(scope.info.columns[1].expr, original);
            info.direct_mode = true;
            actions.publish_aggregate(id, &info)?;
            let dest = ctx.alloc_registers(NonZeroU32::MIN)?;
            for column in &info.columns {
                let saved = ExprEmitServices::duplicate_expr(&mut actions, ctx.expr(column.expr)?)?;
                ExprEmitter::new(ctx, &mut actions).expr_code(Some(&saved), dest)?;
            }
            Ok(())
        })
        .unwrap();
        let guarded_values: Vec<_> = program
            .instructions()
            .windows(2)
            .filter(|pair| pair[0].opcode == Opcode::IfNullRow && pair[1].opcode == Opcode::Integer)
            .map(|pair| pair[1].p1)
            .collect();
        assert_eq!(guarded_values, [Operand::Int(7), Operand::Int(9)]);
    }

    #[test]
    fn scratch_window_and_where_copies_do_not_change_cte_coroutine_eligibility() {
        let mut host = Host::new();
        host.parent.columns = vec![column(b"a", Affinity::Integer)];
        host.parent.non_virtual_columns = 1;
        let mut parse = Parse::default();
        let mut state = CompileState::new(&mut host, &mut parse, usize::MAX);
        let mut ctx = Context::new(&mut state, ParseOptions::default(), Default::default(), 0);
        let mut actions = CompilerActions::default();
        let id = ctx.store_cte_use(CteUse { uses: 1, ..CteUse::default() }).unwrap();
        let mut query = Select {
            id: Some(SelectId(1)),
            source: SrcList(vec![SrcItem {
                name: Some(Box::from(&b"p"[..])),
                table: Some(PARENT),
                cursor: Some(ctx.alloc_cursors(NonZeroU32::MIN).unwrap()),
                cte_use: Some(id),
                ..SrcItem::default()
            }]),
            ..Select::default()
        };
        let can_use_coroutine = |ctx: &Context<'_, '_, '_>, query: &Select| {
            resolve_aggregate::from_clause_term_can_be_coroutine(
                &query.source, 0, query.flags, 0, |id| ctx.cte_use(id), |_| Ok(Some(DbId::MAIN)),
            ).unwrap()
        };
        actions.preserve_aggregates(&mut query).unwrap();
        let info = actions.where_begin(&mut ctx, &query.source, None, WhereFlags::default(), None).unwrap();
        actions.where_end(&mut ctx, &query.source, info).unwrap();
        assert_eq!(ctx.cte_use(id).unwrap().uses, 1);
        assert!(can_use_coroutine(&ctx, &query));

        let copy = actions.duplicate_select(&mut ctx, &query).unwrap();
        assert_eq!(copy.source.0[0].cte_use, Some(id));
        assert_eq!(ctx.cte_use(id).unwrap().uses, 2);
        assert!(!can_use_coroutine(&ctx, &query));
    }
}
