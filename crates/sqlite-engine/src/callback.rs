//! Connection-level collation, function and schema lookup.

#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::mem;
use std::sync::Arc;

use compiler::build::catalog::{delete_table, SchemaObjects};
use core::global::SQLITE3_STR_BINARY;
use core::malloc::DbMemory;
use core::printf::{sqlite3_vmprintf_for_connection, PrintfArg, PrintfContext};
use core::sqliteint::{
    CollSeq, CollationComparator, CollationLookup, CollationLookupMode, CollationRegistry, DbError,
    DbFlags, DbResult, Encoding, FuncDef, FuncDefHash, FunctionRegistry, FunctionResolution, InterruptFlag, Parse,
    ResolvedCollation, ResultCode, Schema, SchemaFlags, SchemaLoadState, TriggerId,
    SQLITE_FUNC_BUILTIN,
};
use core::util::{error, error_msg, error_with_msg, ConnectionError};
use storage::btmutex::{BtreeGuard, BtreeLocks};
use storage::btree::{mutation, transaction, Btree};
use storage::pager::ClosePolicy;
use vm::vdbeaux::part_02::StatementExpiration;

use crate::main::part_02::{copy_bytes, CollationNeeded, CollationRegistration};

fn no_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

fn note_oom(memory: &DbMemory, error: &DbError) {
    if error.code == ResultCode::NOMEM {
        memory.memory().oom_fault();
    }
}

/// Connection state used while looking up or registering a collation.
pub struct CollationContext<'a> {
    pub memory: &'a DbMemory,
    pub error: &'a mut ConnectionError,
    pub suppress_errors: bool,
    pub max_length: u32,
    pub active_statements: bool,
    pub statements: &'a mut [StatementExpiration],
}

impl CollationContext<'_> {
    fn missing_collation(&mut self, parse: &mut Parse<'_>, missing: DbError) -> DbError {
        let formatted = error_msg(
            parse,
            &mut self.error.byte_offset,
            self.suppress_errors,
            self.memory.malloc_failed(),
            |_| {
                let message = sqlite3_vmprintf_for_connection(
                    &self.memory.memory(),
                    self.max_length,
                    b"%s",
                    &[PrintfArg::Text(Some(missing.message_bytes()))],
                    &mut PrintfContext::default(),
                )?;
                copy_bytes(&message).map(Cow::Owned)
            },
        );
        parse
            .error
            .get_or_insert_with(|| DbError::new(ResultCode::ERROR_MISSING_COLLSEQ, ""))
            .code = ResultCode::ERROR_MISSING_COLLSEQ;
        match formatted {
            Ok(()) if !self.suppress_errors => missing,
            Ok(()) => DbError::new(ResultCode::ERROR_MISSING_COLLSEQ, ""),
            Err(error) if error.code == ResultCode::TOOBIG => {
                DbError::new(ResultCode::ERROR_MISSING_COLLSEQ, "")
            }
            Err(error) => {
                note_oom(self.memory, &error);
                error
            }
        }
    }
}

#[derive(Default)]
pub struct ConnectionCollations {
    registry: CollationRegistry,
    comparators: Vec<OwnedCollation>,
    pub needed: Arc<CollationNeeded>,
    encoding: Encoding,
    default_slot: Option<Encoding>,
}

#[derive(Clone)]
pub(crate) struct OwnedCollation {
    name: Arc<[u8]>,
    encoding: Encoding,
    aligned: bool,
    compare: Arc<CollationComparator>,
    builtin_binary: bool,
}

impl OwnedCollation {
    pub(crate) fn resolve(&self) -> ResolvedCollation<'_> {
        ResolvedCollation {
            name: &self.name,
            encoding: self.encoding,
            aligned: self.aligned,
            compare: self.compare.as_ref(),
        }
    }

    pub(crate) fn lookup<'a>(
        collations: &'a [Self],
        name: &[u8],
        encoding: Encoding,
    ) -> DbResult<ResolvedCollation<'a>> {
        [encoding, Encoding::Utf16Be, Encoding::Utf16Le, Encoding::Utf8]
            .into_iter()
            .find_map(|encoding| {
                collations.iter().find(|sequence| {
                    sequence.encoding == encoding && sequence.name.eq_ignore_ascii_case(name)
                })
            })
            .map(Self::resolve)
            .ok_or_else(|| DbError::new(ResultCode::ERROR_MISSING_COLLSEQ, "no such collation sequence"))
    }
}

impl ConnectionCollations {
    pub(crate) fn comparators(&self) -> &[OwnedCollation] {
        &self.comparators
    }

    pub(crate) fn family_names(&self) -> impl Iterator<Item = &[u8]> {
        self.registry.family_names()
    }

    pub const fn encoding(&self) -> Encoding {
        self.encoding
    }

    pub(crate) fn binary_collation_is_builtin(&self, resolved_encoding: Option<Encoding>) -> bool {
        let encoding = resolved_encoding.or_else(|| {
            self.registry
                .resolved_coll_seq(SQLITE3_STR_BINARY, self.default_slot?)
                .map(|sequence| sequence.encoding)
        });
        encoding.is_some_and(|encoding| Self::has_builtin_binary(&self.comparators, encoding))
    }

    fn has_builtin_binary(comparators: &[OwnedCollation], encoding: Encoding) -> bool {
        comparators
            .iter()
            .any(|entry| entry.encoding == encoding && entry.builtin_binary)
    }

    pub fn sqlite3_find_coll_seq(
        &mut self,
        memory: &DbMemory,
        encoding: Encoding,
        name: Option<&[u8]>,
        mode: CollationLookupMode,
    ) -> DbResult<CollationLookup<'_>> {
        let Some(name) = name else {
            return match self.default_slot {
                Some(encoding) => self.registry.find_coll_seq(
                    encoding,
                    SQLITE3_STR_BINARY,
                    CollationLookupMode::Existing,
                ),
                None => Ok(CollationLookup::Absent),
            };
        };
        let blocked = mode == CollationLookupMode::Create && memory.malloc_failed();
        let mode = if blocked {
            CollationLookupMode::Existing
        } else {
            mode
        };
        let lookup = self
            .registry
            .find_coll_seq(encoding, name, mode)
            .inspect_err(|error| note_oom(memory, error))?;
        if blocked && matches!(lookup, CollationLookup::Absent) {
            return Err(no_memory());
        }
        Ok(lookup)
    }

    /// Call after installing the initial BINARY family, and on each encoding change.
    pub fn sqlite3_set_text_encoding<'a>(
        &mut self,
        encoding: Encoding,
        statements: impl IntoIterator<Item = &'a mut StatementExpiration>,
    ) -> DbResult<()> {
        self.encoding = encoding;
        let binary = self.registry.find_coll_seq(
            encoding,
            SQLITE3_STR_BINARY,
            CollationLookupMode::Existing,
        )?;
        self.default_slot = (!matches!(binary, CollationLookup::Absent)).then_some(encoding);
        StatementExpiration::expire_all(statements, true);
        Ok(())
    }

    pub fn sqlite3_create_collation(
        &mut self,
        context: &mut CollationContext<'_>,
        sequence: CollSeq,
    ) -> DbResult<()> {
        self.register_collation(context, sequence, false)
    }

    pub(crate) fn register_collation(
        &mut self,
        context: &mut CollationContext<'_>,
        mut sequence: CollSeq,
        builtin_binary: bool,
    ) -> DbResult<()> {
        let existing = self.registry.find_coll_seq(
            sequence.encoding,
            &sequence.name,
            CollationLookupMode::Existing,
        )?;
        if matches!(existing, CollationLookup::Callable(_)) {
            if context.active_statements {
                const MESSAGE: &str =
                    "unable to delete/modify collation sequence due to active statements";
                error_with_msg(
                    context.error,
                    ResultCode::BUSY,
                    || 0,
                    |_| Ok(Some(Cow::Borrowed(MESSAGE.as_bytes()))),
                )?;
                return Err(DbError::new(ResultCode::BUSY, MESSAGE));
            }
            StatementExpiration::expire_all(&mut *context.statements, false);
        } else if matches!(existing, CollationLookup::Absent) && context.memory.malloc_failed() {
            return Err(no_memory());
        }
        let old = self.comparators.iter().position(|collation| {
            collation.encoding == sequence.encoding
                && collation.name.eq_ignore_ascii_case(&sequence.name)
        });
        let owned = if let Some(compare) = sequence.compare.take() {
            if old.is_none() {
                self.comparators
                    .try_reserve(1)
                    .map_err(DbError::from)
                    .inspect_err(|error| note_oom(context.memory, error))?;
            }
            let compare: Arc<CollationComparator> = Arc::from(compare);
            let call = Arc::clone(&compare);
            sequence.compare = Some(Box::new(move |left, right| call(left, right)));
            Some(OwnedCollation {
                name: if let Some(i) = old {
                    Arc::clone(&self.comparators[i].name)
                } else {
                    Arc::from(
                        copy_bytes(&sequence.name)
                            .inspect_err(|error| note_oom(context.memory, error))?,
                    )
                },
                encoding: sequence.encoding,
                aligned: sequence.aligned,
                compare,
                builtin_binary,
            })
        } else {
            None
        };
        self.registry
            .register(sequence)
            .inspect_err(|error| note_oom(context.memory, error))?;
        match (old, owned) {
            (Some(i), Some(sequence)) => self.comparators[i] = sequence,
            (Some(i), None) => {
                self.comparators.swap_remove(i);
            }
            (None, Some(sequence)) => self.comparators.push(sequence),
            (None, None) => {}
        }
        error(context.error, ResultCode::OK, || 0);
        Ok(())
    }

    pub fn sqlite3_get_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        context: &mut CollationContext<'_>,
        encoding: Encoding,
        name: &[u8],
    ) -> DbResult<ResolvedCollation<'_>> {
        self.get_coll_seq_with_identity(parse, context, encoding, name)
            .map(|(sequence, _)| sequence)
    }

    pub(crate) fn get_coll_seq_with_identity(
        &mut self,
        parse: &mut Parse<'_>,
        context: &mut CollationContext<'_>,
        encoding: Encoding,
        name: &[u8],
    ) -> DbResult<(ResolvedCollation<'_>, bool)> {
        self.resolve_coll_seq(parse, context, encoding, name, false)
            .map(|sequence| sequence.expect("required collation resolved"))
    }

    pub(crate) fn function_collation(
        &mut self,
        context: &mut CollationContext<'_>,
        encoding: Encoding,
        name: &[u8],
    ) -> DbResult<Option<ResolvedCollation<'_>>> {
        // The implicit default for NEEDCOLL need not have a comparator to
        // compare non-text values. Still try the collation factory and aliases.
        let optional = name.eq_ignore_ascii_case(SQLITE3_STR_BINARY);
        self.resolve_coll_seq(&mut Parse::default(), context, encoding, name, optional)
            .map(|sequence| sequence.map(|(resolved, _)| resolved))
    }

    fn resolve_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        context: &mut CollationContext<'_>,
        encoding: Encoding,
        name: &[u8],
        optional: bool,
    ) -> DbResult<Option<(ResolvedCollation<'_>, bool)>> {
        let existing =
            self.registry
                .find_coll_seq(encoding, name, CollationLookupMode::Existing)?;
        let preparation = if matches!(existing, CollationLookup::Callable(_)) {
            Ok(())
        } else {
            let needed = Arc::clone(&self.needed);
            let connection = self.encoding;
            let memory = context.memory;
            needed.call(
                &mut Registration {
                    collations: self,
                    context,
                },
                encoding,
                connection,
                name,
                memory,
            )
        };
        let preparation = preparation.inspect_err(|error| note_oom(context.memory, error));
        // Even if preparing the callback's name failed, resolve any fallback
        // and record a missing-collation diagnostic before returning the error.
        let lookup = self.registry.get_coll_seq(name, encoding, |_, _, _| Ok(()));
        if optional && lookup.as_ref().is_err_and(|error| error.code == ResultCode::ERROR_MISSING_COLLSEQ) {
            return preparation.map(|()| None);
        }
        let lookup = lookup.map_err(|error| {
            if error.code == ResultCode::ERROR_MISSING_COLLSEQ {
                context.missing_collation(parse, error)
            } else {
                note_oom(context.memory, &error);
                error
            }
        });
        let sequence = preparation.and(lookup)?;
        // A synthesized collation can resolve to a different encoding's slot.
        let builtin_binary = sequence.encoding == encoding
            && sequence.name.eq_ignore_ascii_case(SQLITE3_STR_BINARY)
            && Self::has_builtin_binary(&self.comparators, sequence.encoding);
        Ok(Some((sequence, builtin_binary)))
    }

    pub fn sqlite3_check_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        context: &mut CollationContext<'_>,
        name: Option<&[u8]>,
    ) -> DbResult<Option<ResolvedCollation<'_>>> {
        let Some(name) = name else {
            return Ok(None);
        };
        let name =
            match self
                .registry
                .find_coll_seq(self.encoding, name, CollationLookupMode::Existing)?
            {
                CollationLookup::Absent => return Ok(None),
                CollationLookup::Unresolved { name: stored, .. } if stored != name => Cow::Owned(
                    copy_bytes(stored).inspect_err(|error| note_oom(context.memory, error))?,
                ),
                _ => Cow::Borrowed(name),
            };
        self.sqlite3_get_coll_seq(parse, context, self.encoding, &name)
            .map(Some)
    }

    pub fn sqlite3_locate_coll_seq(
        &mut self,
        parse: &mut Parse<'_>,
        context: &mut CollationContext<'_>,
        name: &[u8],
        schema_load: SchemaLoadState,
    ) -> DbResult<CollationLookup<'_>> {
        if schema_load == SchemaLoadState::Idle {
            self.sqlite3_get_coll_seq(parse, context, self.encoding, name)
                .map(CollationLookup::Callable)
        } else {
            self.sqlite3_find_coll_seq(
                context.memory,
                self.encoding,
                Some(name),
                CollationLookupMode::Create,
            )
        }
    }
}

struct Registration<'a, 'connection> {
    collations: &'a mut ConnectionCollations,
    context: &'a mut CollationContext<'connection>,
}

impl CollationRegistration for Registration<'_, '_> {
    fn register(&mut self, sequence: CollSeq) -> DbResult<()> {
        self.collations
            .sqlite3_create_collation(self.context, sequence)
    }
}

pub fn sqlite3_function_search<'a>(
    builtins: &'a FuncDefHash,
    name: &'a [u8],
) -> Option<&'a FuncDef> {
    builtins.overloads(name).next()
}

pub fn sqlite3_insert_builtin_funcs(
    builtins: &mut FuncDefHash,
    definitions: impl IntoIterator<Item = FuncDef>,
) -> DbResult<()> {
    for definition in definitions {
        debug_assert_ne!(definition.flags & SQLITE_FUNC_BUILTIN, 0);
        builtins.insert(definition)?;
    }
    Ok(())
}

pub fn sqlite3_find_function<'a>(
    registry: &'a FunctionRegistry,
    builtins: &'a FuncDefHash,
    name: &[u8],
    arity: i16,
    encoding: Encoding,
    flags: DbFlags,
) -> Option<&'a FuncDef> {
    debug_assert!(arity >= -2);
    registry
        .find_function(
            builtins,
            name,
            arity,
            encoding,
            flags.contains(DbFlags::PREFER_BUILTIN),
        )
        .callable()
}

/// Registration lookup is exact, can return a disabled definition, and never sees built-ins.
pub fn sqlite3_find_or_create_function<'a>(
    registry: &'a mut FunctionRegistry,
    memory: &DbMemory,
    name: &[u8],
    arity: i16,
    encoding: Encoding,
) -> DbResult<&'a mut FuncDef> {
    if memory.malloc_failed() {
        // An existing, even disabled, overload does not need an allocation.
        let no_builtins = FuncDefHash::default();
        match registry.find_function(&no_builtins, name, arity, encoding, false) {
            FunctionResolution::Callable(def) | FunctionResolution::Disabled(def)
                if def.arity == arity && def.encoding == encoding => {}
            _ => return Err(no_memory()),
        }
    }
    registry
        .find_or_create_exact(name, arity, encoding)
        .inspect_err(|error| note_oom(memory, error))
}

/// Access the B-tree-owned schema, without borrowing its contents past the data guard.
pub fn sqlite3_schema_get<T>(
    tree: &Btree,
    guard: &BtreeGuard<'_>,
    access: impl FnOnce(&mut Schema) -> T,
) -> DbResult<T> {
    mutation::with_schema(tree, guard, |schema| {
        if schema.file_format == 0 {
            schema.tables.clear();
            schema.indexes.clear();
            schema.triggers.clear();
            schema.foreign_keys.clear();
            schema.encoding = Some(Encoding::Utf8);
        }
        access(schema)
    })
}

/// With no B-tree, the connection owns a fresh temporary schema by value.
pub fn new_temp_schema() -> Schema {
    Schema {
        encoding: Some(Encoding::Utf8),
        ..Schema::default()
    }
}

pub trait SchemaCleanup: SchemaObjects {
    fn release_trigger(&mut self, trigger: TriggerId) -> DbResult<()>;
}

/// Release the schema's references, leaving retained table descriptors to their owners.
/// Under a B-tree data guard, the catalog must defer external callbacks.
pub fn sqlite3_schema_clear(schema: &mut Schema, objects: &mut impl SchemaCleanup) -> DbResult<()> {
    let triggers = mem::take(&mut schema.triggers);
    schema.indexes.clear();
    let mut result = Ok(());
    for entry in triggers.iter() {
        result = result.and(objects.release_trigger(*entry.data()));
    }

    let tables = mem::take(&mut schema.tables);
    for entry in tables.iter() {
        result = result.and(delete_table(schema, objects, Some(*entry.data())));
    }
    schema.foreign_keys.clear();
    schema.sequence_table = None;
    if schema.flags.contains(SchemaFlags::LOADED) {
        schema.generation = schema.generation.wrapping_add(1);
    }
    schema
        .flags
        .remove(SchemaFlags::LOADED.union(SchemaFlags::RESET_WANTED));
    result
}

/// Only storage knows when the last handle to a shared schema has closed.
pub fn close_btree_with_schema(
    locks: &mut BtreeLocks,
    tree: Btree,
    policy: ClosePolicy,
    interrupt: &InterruptFlag,
    objects: &mut impl SchemaCleanup,
) -> DbResult<()> {
    let mut cleanup = Ok(());
    let close = transaction::close_with_schema(locks, tree, policy, interrupt, |mut schema| {
        cleanup = sqlite3_schema_clear(&mut schema, objects);
    });
    cleanup.and(close)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::main::part_02::sqlite3_collation_needed;
    use core::malloc::Heap;
    use core::printf::ErrorOffset;
    use core::sqliteint::{
        BuiltinFunction, FKey, FileName, ForeignKeyId, FunctionImplementation, Index, IndexId,
        Table, TableId, With,
    };
    use core::sqlitelimit::SQLITE_MAX_LENGTH;
    use std::cmp::Ordering;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    use vfs::os::OpenFlags;
    use vfs::os_unix::part_02::{LockingStyle, UnixVfs};

    fn reversed(name: &[u8], encoding: Encoding) -> CollSeq {
        CollSeq {
            name: name.into(),
            encoding,
            compare: Some(Box::new(|a, b| b.cmp(a))),
            aligned: false,
            destructor: None,
        }
    }

    fn collation_context<'a>(
        memory: &'a DbMemory,
        error: &'a mut ConnectionError,
    ) -> CollationContext<'a> {
        CollationContext {
            memory,
            error,
            suppress_errors: false,
            max_length: SQLITE_MAX_LENGTH as u32,
            active_statements: false,
            statements: &mut [],
        }
    }

    #[test]
    fn encoding_change_selects_the_binary_slot_and_expires_all_statements_advisory() {
        let memory = DbMemory::default();
        let mut collations = ConnectionCollations::default();
        for encoding in [Encoding::Utf8, Encoding::Utf16Be] {
            collations
                .registry
                .register(reversed(b"binary", encoding))
                .unwrap();
        }
        let mut statements = [StatementExpiration::Current, StatementExpiration::Immediate];
        collations
            .sqlite3_set_text_encoding(Encoding::Utf16Be, &mut statements)
            .unwrap();
        assert_eq!(collations.encoding(), Encoding::Utf16Be);
        assert_eq!(statements, [StatementExpiration::BeforeRestart; 2]);
        let CollationLookup::Callable(binary) = collations
            .sqlite3_find_coll_seq(&memory, Encoding::Utf8, None, CollationLookupMode::Create)
            .unwrap()
        else {
            panic!("BINARY is registered in the connection encoding");
        };
        assert_eq!(binary.encoding, Encoding::Utf16Be);
        assert_eq!((binary.compare)(b"a", b"b"), Ordering::Greater);
    }

    #[test]
    fn schema_lookup_defers_the_factory_then_reuses_the_synthesized_comparator() {
        let memory = DbMemory::default();
        let mut connection_error = ConnectionError::default();
        let mut context = collation_context(&memory, &mut connection_error);
        let mut collations = ConnectionCollations::default();
        let calls = Arc::new(AtomicUsize::new(0));
        let name = b"MiX\xffEd";
        sqlite3_collation_needed(
            &collations.needed,
            Some(Arc::new({
                let calls = Arc::clone(&calls);
                move |registration, enc, requested| {
                    assert_eq!((enc, requested), (Encoding::Utf8, name.as_slice()));
                    calls.fetch_add(1, Relaxed);
                    registration
                        .register(reversed(name, Encoding::Utf16Le))
                        .unwrap();
                    registration
                        .register(reversed(name, Encoding::Utf16Be))
                        .unwrap();
                }
            })),
        );
        let mut parse = Parse::default();
        for absent in [None, Some(b"absent".as_slice())] {
            assert!(collations
                .sqlite3_check_coll_seq(&mut parse, &mut context, absent)
                .unwrap()
                .is_none());
        }
        assert!(matches!(
            collations
                .sqlite3_locate_coll_seq(
                    &mut parse,
                    &mut context,
                    name,
                    SchemaLoadState::StrictAlterReload
                )
                .unwrap(),
            CollationLookup::Unresolved {
                encoding: Encoding::Utf8,
                ..
            }
        ));
        assert_eq!(calls.load(Relaxed), 0);
        for _ in 0..2 {
            let found = collations
                .sqlite3_check_coll_seq(&mut parse, &mut context, Some(b"mix\xffed"))
                .unwrap()
                .unwrap();
            assert_eq!(found.encoding, Encoding::Utf16Be);
            assert_eq!((found.compare)(b"\0a", b"\0b"), Ordering::Greater);
        }
        assert_eq!(calls.load(Relaxed), 1);

        sqlite3_collation_needed(&collations.needed, None);
        context.error.byte_offset = ErrorOffset::Located(7);
        parse.tail.with = Some(With::default());
        let missing = b"missing\xff";
        let error = collations
            .sqlite3_locate_coll_seq(&mut parse, &mut context, missing, SchemaLoadState::Idle)
            .err()
            .unwrap();
        assert_eq!(error.code, ResultCode::ERROR_MISSING_COLLSEQ);
        assert_eq!(
            error.message_bytes(),
            b"no such collation sequence: missing\xff"
        );
        assert_eq!(parse.errors, 1);
        assert_eq!(parse.error.unwrap(), error);
        assert_eq!(context.error.byte_offset, ErrorOffset::Unknown);
        assert!(parse.tail.with.is_none());
    }

    #[test]
    fn suppressed_missing_collation_preserves_parse_message_count_and_with_context() {
        let heap = Heap::new(false);
        let memory = DbMemory::new(heap.clone(), Arc::default());
        let mut connection_error = ConnectionError::default();
        let mut context = collation_context(&memory, &mut connection_error);
        context.error.byte_offset = ErrorOffset::Located(17);
        context.suppress_errors = true;
        let mut parse = Parse {
            error: Some(DbError::new(ResultCode::ERROR, "prior diagnostic")),
            errors: 2,
            ..Parse::default()
        };
        parse.tail.with = Some(With {
            outermost_view: true,
            ..With::default()
        });

        let mut collations = ConnectionCollations::default();
        assert!(matches!(
            collations.sqlite3_locate_coll_seq(
                &mut parse,
                &mut context,
                b"missing",
                SchemaLoadState::Idle,
            ),
            Err(error) if error.code == ResultCode::ERROR_MISSING_COLLSEQ
                && error.message_bytes().is_empty()
        ));
        assert_eq!(context.error.byte_offset, ErrorOffset::Unknown);
        assert_eq!(parse.errors, 2);

        heap.set_allocation_fault(Some(Arc::new(|_| true)));
        assert!(matches!(
            collations.sqlite3_locate_coll_seq(
                &mut parse,
                &mut context,
                b"missing",
                SchemaLoadState::Idle,
            ),
            Err(error) if error.code == ResultCode::NOMEM
        ));
        assert!(memory.malloc_failed());
        assert_eq!(parse.errors, 3);
        assert!(parse.tail.with.unwrap().outermost_view);
        let error = parse.error.unwrap();
        assert_eq!(error.code, ResultCode::ERROR_MISSING_COLLSEQ);
        assert_eq!(error.message_bytes(), b"prior diagnostic");
    }

    #[test]
    fn collation_factory_allocation_failure_is_sticky_without_losing_existing_fallback() {
        let heap = Heap::new(false);
        let interrupt = Arc::new(InterruptFlag::default());
        let mut memory = DbMemory::new(heap.clone(), Arc::clone(&interrupt));
        memory.set_vm_depth(1);
        let mut connection_error = ConnectionError::default();
        let mut context = collation_context(&memory, &mut connection_error);
        let mut collations = ConnectionCollations::default();
        collations
            .registry
            .register(reversed(b"alternate", Encoding::Utf16Le))
            .unwrap();
        sqlite3_collation_needed(
            &collations.needed,
            Some(Arc::new(|_, _, _| panic!("factory name allocation failed"))),
        );
        heap.set_allocation_fault(Some(Arc::new(|_| true)));
        let mut parse = Parse::default();
        let error = collations
            .sqlite3_get_coll_seq(&mut parse, &mut context, Encoding::Utf8, b"alternate")
            .err()
            .unwrap();
        assert_eq!(error.code, ResultCode::NOMEM);
        assert!(memory.malloc_failed());
        assert!(interrupt.load());
        assert!(matches!(
            collations
                .sqlite3_find_coll_seq(
                    &memory,
                    Encoding::Utf8,
                    Some(b"alternate"),
                    CollationLookupMode::Existing,
                )
                .unwrap(),
            CollationLookup::Callable(collation) if collation.encoding == Encoding::Utf16Le
        ));
        assert!(matches!(
            collations.sqlite3_locate_coll_seq(
                &mut parse,
                &mut context,
                b"new",
                SchemaLoadState::Loading
            ),
            Err(error) if error.code == ResultCode::NOMEM
        ));
        assert!(matches!(
            collations.sqlite3_find_coll_seq(
                &memory,
                Encoding::Utf8,
                Some(b"new"),
                CollationLookupMode::Existing,
            ),
            Ok(CollationLookup::Absent)
        ));
        assert_eq!(parse.errors, 0);
        assert!(parse.error.is_none());
    }

    #[test]
    fn collation_factory_allocation_failure_still_reports_missing_collation() {
        let heap = Heap::new(false);
        let mut memory = DbMemory::new(heap.clone(), Arc::default());
        let mut connection_error = ConnectionError::default();
        let mut context = collation_context(&memory, &mut connection_error);
        context.error.byte_offset = ErrorOffset::Located(7);
        let mut collations = ConnectionCollations::default();
        sqlite3_collation_needed(
            &collations.needed,
            Some(Arc::new(|_, _, _| panic!("factory name allocation failed"))),
        );
        let mut parse = Parse {
            error: Some(DbError::new(ResultCode::ERROR, "prior diagnostic")),
            errors: 2,
            ..Parse::default()
        };
        parse.tail.with = Some(With::default());

        heap.set_allocation_fault(Some(Arc::new(|_| true)));
        assert!(matches!(
            collations.sqlite3_get_coll_seq(&mut parse, &mut context, Encoding::Utf8, b"missing"),
            Err(error) if error.code == ResultCode::NOMEM
        ));
        assert!(memory.malloc_failed());
        assert_eq!(parse.errors, 3);
        assert!(parse.tail.with.is_none());
        let diagnostic = parse.error.unwrap();
        assert_eq!(diagnostic.code, ResultCode::ERROR_MISSING_COLLSEQ);
        assert!(diagnostic.message_bytes().is_empty());
        assert_eq!(context.error.byte_offset, ErrorOffset::Unknown);
        assert_eq!(
            memory.allocator().api_exit(diagnostic.code),
            ResultCode::NOMEM
        );
    }

    #[test]
    fn delivered_factory_reuses_installed_alternate_after_later_oom() {
        let heap = Heap::new(false);
        let interrupt = Arc::new(InterruptFlag::default());
        let mut memory = DbMemory::new(heap.clone(), Arc::clone(&interrupt));
        memory.set_vm_depth(1);
        let mut connection_error = ConnectionError::default();
        let mut context = collation_context(&memory, &mut connection_error);
        let mut collations = ConnectionCollations::default();
        sqlite3_collation_needed(
            &collations.needed,
            Some(Arc::new({
                let memory = memory.memory();
                move |registration, _, name| {
                    registration
                        .register(reversed(name, Encoding::Utf16Be))
                        .unwrap();
                    heap.set_allocation_fault(Some(Arc::new(|_| true)));
                    assert!(matches!(
                        memory.allocate(32),
                        Err(error) if error.code == ResultCode::NOMEM
                    ));
                }
            })),
        );

        let mut parse = Parse::default();
        let found = collations
            .sqlite3_get_coll_seq(&mut parse, &mut context, Encoding::Utf8, b"alternate")
            .unwrap();
        assert_eq!(found.encoding, Encoding::Utf16Be);
        assert_eq!((found.compare)(b"a", b"b"), Ordering::Greater);
        assert!(memory.malloc_failed());
        assert!(interrupt.load());
        assert_eq!(parse.errors, 0);
    }

    #[test]
    fn factory_cannot_replace_active_comparator_and_idle_replacement_expires_statements() {
        let memory = DbMemory::default();
        let mut connection_error = ConnectionError::default();
        let mut statements = [
            StatementExpiration::Current,
            StatementExpiration::BeforeRestart,
        ];
        let mut context = collation_context(&memory, &mut connection_error);
        context.statements = &mut statements;
        let mut collations = ConnectionCollations::default();
        let name = b"alternate";
        let encoding = Encoding::Utf16Le;
        collations
            .sqlite3_create_collation(&mut context, reversed(name, encoding))
            .unwrap();

        let forward = move || CollSeq {
            compare: Some(Box::new(<[u8]>::cmp)),
            ..reversed(name, encoding)
        };
        context.active_statements = true;
        sqlite3_collation_needed(
            &collations.needed,
            Some(Arc::new(move |registration, _, requested| {
                assert_eq!(requested, name);
                assert_eq!(
                    registration.register(forward()).unwrap_err().code,
                    ResultCode::BUSY
                );
            })),
        );
        let found = collations
            .sqlite3_get_coll_seq(&mut Parse::default(), &mut context, Encoding::Utf8, name)
            .unwrap();
        assert_eq!(found.encoding, encoding);
        assert_eq!((found.compare)(b"a", b"b"), Ordering::Greater);
        assert_eq!(context.error.code, ResultCode::BUSY);
        assert_eq!(
            context.statements,
            [
                StatementExpiration::Current,
                StatementExpiration::BeforeRestart
            ]
        );

        context.active_statements = false;
        sqlite3_collation_needed(&collations.needed, None);
        collations
            .sqlite3_create_collation(&mut context, forward())
            .unwrap();
        assert_eq!(context.error.code, ResultCode::OK);
        assert_eq!(context.statements, [StatementExpiration::Immediate; 2]);
        let found = collations
            .sqlite3_get_coll_seq(&mut Parse::default(), &mut context, Encoding::Utf8, name)
            .unwrap();
        assert_eq!((found.compare)(b"a", b"b"), Ordering::Less);
    }

    #[test]
    fn function_lookup_honors_overload_order_arity_encoding_and_builtin_preference() {
        let mut builtins = FuncDefHash::default();
        let implementation = || FunctionImplementation::Scalar(Arc::new(|_, _| {}));
        let builtin = |name: &[u8], arity| {
            FuncDef::builtin(name.into(), arity, BuiltinFunction::Math, implementation())
        };
        sqlite3_insert_builtin_funcs(
            &mut builtins,
            [
                builtin(b"fold", 0),
                builtin(b"fizz", -1),
                builtin(b"fold", -3),
                builtin(b"fold", -4),
                builtin(b"fold", 2),
            ],
        )
        .unwrap();
        assert_eq!(
            sqlite3_function_search(&builtins, b"FOLD").unwrap().arity,
            0
        );
        assert_eq!(
            sqlite3_function_search(&builtins, b"FIZZ").unwrap().arity,
            -1
        );

        let mut registry = FunctionRegistry::default();
        let memory = DbMemory::default();
        let utf8 = Encoding::Utf8;
        let lookup = |registry: &FunctionRegistry, arity, encoding, flags| {
            sqlite3_find_function(registry, &builtins, b"Fold", arity, encoding, flags)
                .map(|def| (def.arity, def.encoding, def.flags))
        };
        let flags = DbFlags::default();
        for (requested, matched) in [(0, 0), (1, -3), (2, 2), (3, -4)] {
            assert_eq!(
                lookup(&registry, requested, utf8, flags).unwrap().0,
                matched
            );
        }

        let le = Encoding::Utf16Le;
        for (arity, enc) in [(-1, utf8), (2, le)] {
            sqlite3_find_or_create_function(&mut registry, &memory, b"FOLD", arity, enc)
                .unwrap()
                .implementation = implementation();
        }
        let disabled =
            sqlite3_find_or_create_function(&mut registry, &memory, b"fold", 2, utf8).unwrap();
        assert_eq!(&*disabled.name, b"fold");
        assert!(!disabled.is_callable());
        assert!(lookup(&registry, 2, utf8, flags).is_none());
        assert_eq!(
            lookup(&registry, 2, Encoding::Utf16Be, flags).unwrap().1,
            le
        );
        assert_eq!(lookup(&registry, -2, utf8, flags).unwrap().1, le);
        assert_ne!(
            lookup(&registry, 2, utf8, DbFlags::PREFER_BUILTIN)
                .unwrap()
                .2
                & SQLITE_FUNC_BUILTIN,
            0
        );

        memory.memory().oom_fault();
        assert!(
            !sqlite3_find_or_create_function(&mut registry, &memory, b"FOLD", 2, utf8)
                .unwrap()
                .is_callable()
        );
        assert!(matches!(
            sqlite3_find_or_create_function(&mut registry, &memory, b"fold", 3, le),
            Err(error) if error.code == ResultCode::NOMEM
        ));
    }

    #[derive(Debug, PartialEq, Eq)]
    enum Release {
        Trigger(TriggerId),
        Table(TableId),
    }

    #[derive(Default)]
    struct Catalog {
        released: Vec<Release>,
        fail_trigger: bool,
    }

    impl SchemaObjects for Catalog {
        fn release_table(&mut self, table: TableId) -> DbResult<Option<Table>> {
            self.released.push(Release::Table(table));
            Ok(None) // A prepared statement still holds the table.
        }

        fn table_mut(&mut self, _: TableId) -> DbResult<&mut Table> {
            panic!("clearing a schema does not edit retained tables");
        }

        fn take_index(&mut self, _: IndexId) -> DbResult<Index> {
            panic!("the retained table still owns its indexes");
        }

        fn unlink_foreign_keys(&mut self, _: &mut Schema, _: TableId, _: &[FKey]) {
            panic!("the retained table still owns its outgoing keys");
        }

        fn clear_vtab(&mut self, _: TableId) {
            panic!("a retained table must not be disconnected");
        }

        fn reset_views(&mut self, _: &mut Schema) {
            panic!("clearing a schema does not reset views");
        }
    }

    impl SchemaCleanup for Catalog {
        fn release_trigger(&mut self, trigger: TriggerId) -> DbResult<()> {
            self.released.push(Release::Trigger(trigger));
            if self.fail_trigger {
                return Err(DbError::new(ResultCode::INTERNAL, "invalid trigger slot"));
            }
            Ok(())
        }
    }

    #[test]
    fn schema_clear_releases_triggers_before_tables_even_when_a_release_fails() {
        let mut schema = new_temp_schema();
        schema.generation = u32::MAX;
        schema.flags = SchemaFlags::LOADED
            .union(SchemaFlags::RESET_WANTED)
            .union(SchemaFlags::UNRESET_VIEWS);
        schema.cache_size = -200;
        schema.cookie = 42;
        schema.file_format = 4;
        let table = TableId(1);
        let trigger = TriggerId(2);
        schema
            .tables
            .insert(b"seq".as_slice().into(), Some(table))
            .unwrap();
        schema
            .triggers
            .insert(b"tr".as_slice().into(), Some(trigger))
            .unwrap();
        schema
            .indexes
            .insert(b"ix".as_slice().into(), Some(IndexId(3)))
            .unwrap();
        schema
            .foreign_keys
            .insert(b"parent".as_slice().into(), Some(vec![ForeignKeyId(4)]))
            .unwrap();
        schema.sequence_table = Some(table);

        let mut catalog = Catalog {
            fail_trigger: true,
            ..Catalog::default()
        };
        assert_eq!(
            sqlite3_schema_clear(&mut schema, &mut catalog)
                .unwrap_err()
                .code,
            ResultCode::INTERNAL
        );
        assert_eq!(
            catalog.released,
            [Release::Trigger(trigger), Release::Table(table)]
        );
        assert_eq!(
            schema.tables.count()
                + schema.triggers.count()
                + schema.indexes.count()
                + schema.foreign_keys.count(),
            0
        );
        assert_eq!(schema.sequence_table, None);
        assert_eq!(schema.flags, SchemaFlags::UNRESET_VIEWS);
        assert_eq!(
            (
                schema.generation,
                schema.cache_size,
                schema.cookie,
                schema.file_format
            ),
            (0, -200, 42, 4)
        );
        sqlite3_schema_clear(&mut schema, &mut catalog).unwrap();
        assert_eq!(schema.generation, 0);
        assert_eq!(catalog.released.len(), 2);
    }

    #[test]
    fn shared_btree_schema_is_initialized_once_and_cleared_by_the_last_close() {
        const OPEN_MEMORY: OpenFlags = OpenFlags::from_bits(0x80);
        const OPEN_SHARED_CACHE: OpenFlags = OpenFlags::from_bits(0x0002_0000);
        let mut locks = BtreeLocks::default();
        let mut peer_locks = BtreeLocks::default();
        let vfs: Arc<dyn vfs::os::Vfs> =
            Arc::new(UnixVfs::new(b"engine-callback-test", LockingStyle::None));
        let name = FileName {
            path: b"engine-callback-shared".as_slice().into(),
            parameters: Vec::new(),
        };
        let flags = OpenFlags::READ_WRITE
            | OpenFlags::CREATE
            | OpenFlags::MAIN_DB
            | OpenFlags::URI
            | OPEN_MEMORY
            | OPEN_SHARED_CACHE;
        let tree = transaction::open(&mut locks, Arc::clone(&vfs), Some(&name), 0, flags).unwrap();
        let peer = transaction::open(&mut peer_locks, vfs, Some(&name), 0, flags).unwrap();
        assert_eq!(tree.id(), peer.id());
        let table = TableId(7);
        {
            let guard = tree.enter(&locks).unwrap();
            sqlite3_schema_get(&tree, &guard, |schema| {
                assert_eq!(schema.encoding, Some(Encoding::Utf8));
                schema.encoding = Some(Encoding::Utf16Le);
                schema.file_format = 4;
                schema
                    .tables
                    .insert(b"table".as_slice().into(), Some(table))
                    .unwrap();
            })
            .unwrap();
        }
        let mut catalog = Catalog::default();
        let interrupt = InterruptFlag::default();
        close_btree_with_schema(
            &mut locks,
            tree,
            ClosePolicy::NoCheckpoint,
            &interrupt,
            &mut catalog,
        )
        .unwrap();
        assert!(catalog.released.is_empty());
        {
            let guard = peer.enter(&peer_locks).unwrap();
            sqlite3_schema_get(&peer, &guard, |schema| {
                assert_eq!(schema.encoding, Some(Encoding::Utf16Le));
                assert_eq!(schema.tables.find(b"TABLE"), Some(&table));
            })
            .unwrap();
        }
        close_btree_with_schema(
            &mut peer_locks,
            peer,
            ClosePolicy::NoCheckpoint,
            &interrupt,
            &mut catalog,
        )
        .unwrap();
        assert_eq!(catalog.released, [Release::Table(table)]);
    }
}
