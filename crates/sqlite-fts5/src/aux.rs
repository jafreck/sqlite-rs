use crate::spine::{Fts5Auxiliary, Fts5Token, Fts5TokenCallback};
use crate::types::{standard_error, Fts5Api, Fts5Context, Fts5Registration, FTS5_CORRUPT};
use core::sqliteint::{
    Affinity, DbError, DbResult, Encoding, FunctionContext, FunctionValue, ResultCode, Value,
};
use core::sqlitelimit::SQLITE_MAX_ALLOCATION_SIZE;
use core::vdbemem::Mem;
use std::cell::Cell;
use std::ops::ControlFlow;

#[derive(Clone, Copy)]
enum Builtin {
    Snippet,
    Highlight,
    Bm25,
    GetLocale,
}

/// Register the built-in FTS5 auxiliary functions on a connection.
pub fn sqlite3_fts5_aux_init(api: &mut dyn Fts5Api) -> DbResult<()> {
    for (name, implementation) in [
        (&b"snippet"[..], Builtin::Snippet),
        (&b"highlight"[..], Builtin::Highlight),
        (&b"bm25"[..], Builtin::Bm25),
        (&b"fts5_get_locale"[..], Builtin::GetLocale),
    ] {
        api.create_function(
            name,
            Fts5Registration {
                implementation: Box::new(implementation),
                user_data: None,
            },
        )?;
    }
    Ok(())
}

impl<'cursor> Fts5Auxiliary<Fts5Context<'cursor>> for Builtin {
    fn call(
        &self,
        cursor: &mut Fts5Context<'cursor>,
        sql: &mut dyn FunctionContext,
        args: &[FunctionValue<'_>],
    ) {
        let result = match self {
            Self::Snippet => snippet(cursor, args).map(|text| text_result(sql, text.as_deref())),
            Self::Highlight => {
                highlight(cursor, args).map(|text| text_result(sql, text.as_deref()))
            }
            Self::Bm25 => bm25(cursor, args).map_err(AuxError::Callback).map(|score| {
                sql.set_result(if score.is_nan() {
                    Value::Null
                } else {
                    Value::Real(score)
                });
            }),
            Self::GetLocale => get_locale(cursor, args).map(|text| text_result(sql, text)),
        };
        match result {
            Err(AuxError::Argument(message)) => {
                sql.set_error(DbError::new(ResultCode::ERROR, message))
            }
            Err(AuxError::Callback(error)) if error.code == ResultCode::NOMEM => {
                sql.set_error_nomem()
            }
            Err(AuxError::Callback(error)) => {
                let connection = (error.code == ResultCode::ERROR)
                    .then(|| sql.connection_error())
                    .flatten()
                    .filter(|error| error.code == ResultCode::ERROR);
                sql.set_error(connection.map_or_else(
                    || standard_error(error.code),
                    |mut error| {
                        error.code = ResultCode::ERROR;
                        error
                    },
                ));
            }
            Ok(()) => {}
        }
    }
}

enum AuxError {
    Argument(&'static str),
    Callback(DbError),
}

impl From<DbError> for AuxError {
    fn from(error: DbError) -> Self {
        Self::Callback(error)
    }
}

fn text_result(sql: &mut dyn FunctionContext, text: Option<&[u8]>) {
    match text {
        Some(text) => sql.set_result_transient(text, Some(Encoding::Utf8)),
        None => sql.set_result(Value::Null),
    }
}

fn corrupt(message: &'static str) -> DbError {
    DbError::new(FTS5_CORRUPT, message)
}

fn out_of_memory() -> DbError {
    DbError::new(ResultCode::NOMEM, "out of memory")
}

fn filled_vec<T: Copy>(count: usize, value: T) -> DbResult<Vec<T>> {
    if count > SQLITE_MAX_ALLOCATION_SIZE / size_of::<T>() {
        return Err(out_of_memory());
    }
    let mut values = Vec::new();
    values.try_reserve_exact(count)?;
    values.resize(count, value);
    Ok(values)
}

fn copy_bytes(bytes: &[u8]) -> DbResult<Vec<u8>> {
    let mut copy = Vec::new();
    copy.try_reserve_exact(bytes.len())?;
    copy.extend_from_slice(bytes);
    Ok(copy)
}

fn clamped_column(value: FunctionValue<'_>) -> i32 {
    value.int_value().clamp(-1, i64::from(i32::MAX)) as i32
}

fn c_text(bytes: &[u8]) -> &[u8] {
    bytes.split(|&byte| byte == 0).next().unwrap_or_default()
}

fn value_text<'a>(cell: &'a mut Mem<'_>) -> DbResult<&'a [u8]> {
    Ok(cell.value_text(Encoding::Utf8)?.map_or(&[][..], c_text))
}

fn tokenize_aux(
    cursor: &mut Fts5Context<'_>,
    text: Option<&[u8]>,
    locale: Option<&[u8]>,
    emit: &mut Fts5TokenCallback<'_>,
) -> DbResult<()> {
    match cursor.tokenize_v2(text, locale, emit)? {
        ControlFlow::Continue(()) => Ok(()),
        ControlFlow::Break(()) => Err(DbError::new(ResultCode::DONE, "no more rows available")),
    }
}

#[derive(Clone, Copy)]
struct Match {
    start: i64,
    end: i64,
}

struct CInstIter {
    column: i32,
    index: i32,
    count: i32,
}

impl CInstIter {
    fn new(cursor: &mut Fts5Context<'_>, column: i32) -> DbResult<Self> {
        Ok(Self {
            column,
            index: 0,
            count: cursor.inst_count()?,
        })
    }

    fn next(&mut self, cursor: &mut Fts5Context<'_>) -> DbResult<Option<Match>> {
        let mut matched: Option<Match> = None;
        while self.index < self.count {
            let instance = cursor.inst(self.index)?;
            if instance.position.column == self.column {
                let start = i64::from(instance.position.offset);
                let end = start + i64::from(cursor.phrase_size(instance.phrase)) - 1;
                if start < 0 || end < start {
                    return Err(corrupt("invalid FTS5 phrase extent"));
                }
                if let Some(span) = &mut matched {
                    if start > span.end {
                        break;
                    }
                    span.end = span.end.max(end);
                } else {
                    matched = Some(Match { start, end });
                }
            }
            self.index += 1;
        }
        Ok(matched)
    }
}

struct HighlightContext<'a> {
    input: &'a [u8],
    open: &'a [u8],
    close: &'a [u8],
    range: (i64, i64),
    matches: std::vec::IntoIter<Match>,
    match_error: Option<DbError>,
    position: i64,
    offset: usize,
    is_open: bool,
    output: Vec<u8>,
}

impl HighlightContext<'_> {
    fn append(&mut self, bytes: &[u8]) -> DbResult<()> {
        let bytes = c_text(bytes);
        let size = self
            .output
            .len()
            .checked_add(bytes.len())
            .ok_or_else(out_of_memory)?;
        if size >= SQLITE_MAX_ALLOCATION_SIZE {
            return Err(out_of_memory());
        }
        self.output.try_reserve(bytes.len())?;
        self.output.extend_from_slice(bytes);
        Ok(())
    }

    fn append_input(&mut self, end: usize) -> DbResult<()> {
        let input = if end < self.offset {
            &self.input[self.offset..]
        } else {
            &self.input[self.offset..end]
        };
        self.append(input)?;
        self.offset = end;
        Ok(())
    }

    fn token(&mut self, token: Fts5Token<'_>) -> DbResult<ControlFlow<()>> {
        if token.flags & Fts5Token::COLOCATED != 0 {
            return Ok(ControlFlow::Continue(()));
        }
        let position = self.position;
        self.position += 1;
        let (start, end) = self.range;
        if end >= 0 && (position < start || position > end) {
            return Ok(ControlFlow::Continue(()));
        }
        if token.start > token.end || token.end > self.input.len() {
            return Err(corrupt("invalid FTS5 token offsets"));
        }
        if end >= 0 && start != 0 && position == start {
            self.offset = token.start;
        }

        let current = self.matches.as_slice().first().copied();
        if self.is_open
            && current.is_none_or(|span| position <= span.start)
            && token.start > self.offset
        {
            self.append(self.close)?;
            self.is_open = false;
        }
        if current.is_some_and(|span| position == span.start) && !self.is_open {
            self.append_input(token.start)?;
            self.append(self.open)?;
            self.is_open = true;
        }
        if current.is_some_and(|span| position == span.end) {
            if !self.is_open {
                self.append(self.open)?;
                self.is_open = true;
            }
            self.append_input(token.end)?;
            self.matches.next();
            if self.matches.as_slice().is_empty() {
                if let Some(error) = self.match_error.take() {
                    return Err(error);
                }
            }
        }
        if position == end {
            if self.is_open {
                if self
                    .matches
                    .as_slice()
                    .first()
                    .is_some_and(|span| position >= span.start)
                {
                    self.append_input(token.end)?;
                }
                self.append(self.close)?;
                self.is_open = false;
            }
            self.append_input(token.end)?;
        }
        Ok(ControlFlow::Continue(()))
    }
}

struct HighlightOptions<'a> {
    open: &'a [u8],
    close: &'a [u8],
    range: (i64, i64),
    prefix: &'a [u8],
    suffix: Option<&'a [u8]>,
}

fn render(
    cursor: &mut Fts5Context<'_>,
    column: i32,
    input: &[u8],
    options: HighlightOptions<'_>,
) -> DbResult<Vec<u8>> {
    let mut iter = CInstIter::new(cursor, column)?;
    let (start, end) = options.range;
    let mut current = iter.next(cursor)?;
    let mut state = HighlightContext {
        input,
        open: options.open,
        close: options.close,
        range: options.range,
        matches: Vec::new().into_iter(),
        match_error: None,
        position: 0,
        offset: 0,
        is_open: false,
        output: Vec::new(),
    };
    state.append(options.prefix)?;
    while current.is_some_and(|span| span.start < start) {
        current = iter.next(cursor)?;
    }
    let locale = cursor.column_locale(column)?.map(copy_bytes).transpose()?;

    // The tokenizer borrows the cursor. Snapshot the ranges first, but surface
    // lookahead errors only when the tokenizer reaches the corresponding match.
    let mut matches = Vec::new();
    while let Some(span) = current {
        matches.try_reserve(1)?;
        matches.push(span);
        if end >= 0 && span.end > end {
            break;
        }
        match iter.next(cursor) {
            Ok(next) => current = next,
            Err(error) => {
                state.match_error = Some(error);
                break;
            }
        }
    }

    state.matches = matches.into_iter();
    tokenize_aux(cursor, Some(input), locale.as_deref(), &mut |token| {
        state.token(token)
    })?;
    if state.is_open {
        state.append(options.close)?;
    }
    if let Some(suffix) = options.suffix {
        state.append(suffix)?;
    } else {
        state.append_input(input.len())?;
    }
    Ok(state.output)
}

fn highlight(
    cursor: &mut Fts5Context<'_>,
    args: &[FunctionValue<'_>],
) -> Result<Option<Vec<u8>>, AuxError> {
    let [column, open, close] = args else {
        return Err(AuxError::Argument(
            "wrong number of arguments to function highlight()",
        ));
    };
    let column = clamped_column(*column);
    let (mut open, mut close) = (open.copy_cell()?, close.copy_cell()?);
    let (open, close) = (value_text(&mut open)?, value_text(&mut close)?);
    let input = match cursor.column_text(column) {
        Ok(Some(input)) => copy_bytes(input)?,
        Ok(None) => return Ok(None),
        Err(error) if error.code == ResultCode::RANGE => return Ok(Some(Vec::new())),
        Err(error) => return Err(error.into()),
    };
    render(
        cursor,
        column,
        &input,
        HighlightOptions {
            open,
            close,
            range: (0, -1),
            prefix: b"",
            suffix: None,
        },
    )
    .map(Some)
    .map_err(Into::into)
}

#[derive(Default)]
struct Fts5SFinder {
    position: i64,
    first: Vec<i64>,
}

impl Fts5SFinder {
    fn token(&mut self, input: &[u8], token: Fts5Token<'_>) -> DbResult<ControlFlow<()>> {
        if token.flags & Fts5Token::COLOCATED == 0 {
            let previous = input
                .get(..token.start)
                .ok_or_else(|| corrupt("invalid FTS5 token offset"))?;
            let sentence_start = previous.last().is_some_and(|byte| sentence_space(*byte))
                && previous
                    .iter()
                    .rev()
                    .find(|&&byte| !sentence_space(byte))
                    .is_some_and(|byte| matches!(byte, b'.' | b':'));
            if self.position == 0 || sentence_start {
                self.first.try_reserve(1)?;
                self.first.push(self.position);
            }
            self.position += 1;
        }
        Ok(ControlFlow::Continue(()))
    }
}

fn sentence_space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\n' | b'\r')
}

fn snippet_score(
    cursor: &mut Fts5Context<'_>,
    seen: &mut [bool],
    column: i32,
    position: i64,
    token_limit: i64,
    doc_size: i64,
) -> DbResult<(i64, i64)> {
    let mut score = 0;
    let mut first = -1;
    let mut last = 0;
    seen.fill(false);
    for index in 0..cursor.inst_count()? {
        let instance = cursor.inst(index)?;
        let offset = i64::from(instance.position.offset);
        if instance.position.column == column
            && (position..position + token_limit).contains(&offset)
        {
            let was_seen = seen
                .get_mut(instance.phrase as usize)
                .ok_or_else(|| corrupt("invalid FTS5 phrase number"))?;
            score += if *was_seen { 1 } else { 1000 };
            *was_seen = true;
            if first < 0 {
                first = offset;
            }
            last = offset + i64::from(cursor.phrase_size(instance.phrase));
        }
    }
    let adjusted = first - (token_limit - (last - first)) / 2;
    Ok((score, adjusted.min(doc_size - token_limit).max(0)))
}

fn snippet(
    cursor: &mut Fts5Context<'_>,
    args: &[FunctionValue<'_>],
) -> Result<Option<Vec<u8>>, AuxError> {
    let [column, open, close, ellipsis, tokens] = args else {
        return Err(AuxError::Argument(
            "wrong number of arguments to function snippet()",
        ));
    };
    let columns = cursor.column_count();
    let column = clamped_column(*column);
    let token_limit = tokens.int_value().clamp(0, 64);
    let (mut open, mut close, mut ellipsis) =
        (open.copy_cell()?, close.copy_cell()?, ellipsis.copy_cell()?);
    let (open, close, ellipsis) = (
        value_text(&mut open)?,
        value_text(&mut close)?,
        value_text(&mut ellipsis)?,
    );
    let phrases =
        usize::try_from(cursor.phrase_count()).map_err(|_| corrupt("invalid FTS5 phrase count"))?;
    if phrases == 0 && (column >= columns || columns == 0) {
        return Err(out_of_memory().into());
    }
    let mut seen = filled_vec(phrases, false)?;
    let instances = cursor.inst_count()?;
    let mut sentences = Fts5SFinder::default();
    let (mut best_column, mut best_start, mut best_score, mut best_size) = (column.max(0), 0, 0, 0);

    for candidate in (0..columns).filter(|&candidate| column < 0 || candidate == column) {
        let input = cursor.column_text(candidate)?.map(copy_bytes).transpose()?;
        let locale = cursor
            .column_locale(candidate)?
            .map(copy_bytes)
            .transpose()?;
        sentences.position = 0;
        sentences.first.clear();
        tokenize_aux(cursor, input.as_deref(), locale.as_deref(), &mut |token| {
            sentences.token(input.as_deref().unwrap_or_default(), token)
        })?;
        let doc_size = i64::from(cursor.column_size(candidate)?);
        for index in 0..instances {
            let instance = cursor.inst(index)?;
            if instance.position.column != candidate {
                continue;
            }
            let offset = i64::from(instance.position.offset);
            if offset < 0 || offset > doc_size {
                return Err(corrupt("FTS5 phrase offset outside the column").into());
            }

            let (score, adjusted) =
                snippet_score(cursor, &mut seen, candidate, offset, token_limit, doc_size)?;
            if score > best_score {
                (best_column, best_start, best_score, best_size) =
                    (candidate, adjusted, score, doc_size);
            }
            if doc_size > token_limit {
                let next = sentences.first.partition_point(|&first| first <= offset);
                if let Some(&start) = next
                    .checked_sub(1)
                    .and_then(|i| sentences.first.get(i))
                    .filter(|&&start| start < offset)
                {
                    let (score, _) =
                        snippet_score(cursor, &mut seen, candidate, start, token_limit, doc_size)?;
                    let score = score + if start == 0 { 120 } else { 100 };
                    if score > best_score {
                        (best_column, best_start, best_score, best_size) =
                            (candidate, start, score, doc_size);
                    }
                }
            }
        }
    }

    let input = cursor
        .column_text(best_column)?
        .map(copy_bytes)
        .transpose()?;
    if best_size == 0 {
        best_size = i64::from(cursor.column_size(best_column)?);
    }
    let Some(input) = input else { return Ok(None) };
    let end = best_start + token_limit - 1;
    render(
        cursor,
        best_column,
        &input,
        HighlightOptions {
            open,
            close,
            range: (best_start, end),
            prefix: if best_start > 0 { ellipsis } else { b"" },
            suffix: (end < best_size - 1).then_some(ellipsis),
        },
    )
    .map(Some)
    .map_err(Into::into)
}

struct Fts5Bm25Data {
    average_length: f64,
    idf: Vec<f64>,
    frequency: Cell<Vec<f64>>,
}

fn bm25_get_data<'a>(cursor: &'a mut Fts5Context<'_>) -> DbResult<&'a Fts5Bm25Data> {
    if cursor.aux_data().is_none() {
        let phrases = cursor.phrase_count();
        let count = usize::try_from(phrases).map_err(|_| corrupt("invalid FTS5 phrase count"))?;
        let mut idf = filled_vec(count, 0.0)?;
        let frequency = filled_vec(count, 0.0)?;
        let rows = cursor.row_count()?;
        let average_length = cursor.column_total_size(-1)? as f64 / rows as f64;
        for phrase in 0..phrases {
            let mut hits = 0_i64;
            cursor.query_phrase(phrase, None, &mut |_| {
                hits += 1;
                Ok(ControlFlow::Continue(()))
            })?;
            let factor = (((rows - hits) as f64 + 0.5) / (hits as f64 + 0.5)).ln();
            idf[phrase as usize] = if factor <= 0.0 { 1e-6 } else { factor };
        }
        cursor.set_aux_data(Some(Box::new(Fts5Bm25Data {
            average_length,
            idf,
            frequency: Cell::new(frequency),
        })))?;
    }
    bm25_cached_data(cursor)
}

fn bm25_cached_data<'a>(cursor: &'a Fts5Context<'_>) -> DbResult<&'a Fts5Bm25Data> {
    cursor
        .aux_data()
        .and_then(|data| data.downcast_ref::<Fts5Bm25Data>())
        .ok_or_else(|| DbError::new(ResultCode::MISUSE, "invalid FTS5 bm25 auxiliary data"))
}

fn bm25(cursor: &mut Fts5Context<'_>, args: &[FunctionValue<'_>]) -> DbResult<f64> {
    let mut frequencies = bm25_get_data(cursor)?.frequency.take();
    frequencies.fill(0.0);
    let row_length = (|| -> DbResult<i32> {
        for index in 0..cursor.inst_count()? {
            let instance = cursor.inst(index)?;
            let weight = match args.get(instance.position.column as usize) {
                Some(value) => value.copy_cell()?.real_value()?,
                None => 1.0,
            };
            *frequencies
                .get_mut(instance.phrase as usize)
                .ok_or_else(|| corrupt("invalid FTS5 phrase number"))? += weight;
        }
        cursor.column_size(-1)
    })();
    let data = bm25_cached_data(cursor)?;
    let result = row_length.map(|length| {
        let k1 = 1.2;
        let b = 0.75;
        let norm = k1 * (1.0 - b + b * f64::from(length) / data.average_length);
        let mut score = 0.0;
        for (&idf, &frequency) in data.idf.iter().zip(&frequencies) {
            score += idf * ((frequency * (k1 + 1.0)) / (frequency + norm));
        }
        -score
    });
    data.frequency.set(frequencies);
    result
}

fn get_locale<'a>(
    cursor: &'a mut Fts5Context<'_>,
    args: &[FunctionValue<'_>],
) -> Result<Option<&'a [u8]>, AuxError> {
    let [value] = args else {
        return Err(AuxError::Argument(
            "wrong number of arguments to function fts5_get_locale()",
        ));
    };
    let non_integer =
        || AuxError::Argument("non-integer argument passed to function fts5_get_locale()");
    let mut cell = value.copy_cell()?;
    if value.is_text() {
        // numeric_type(), unlike affinity, does not coerce decimal or exponent text to INTEGER.
        let (_, flags) = cell.real_value_rc()?;
        if flags <= 0 || flags & 0x12 != 0 {
            return Err(non_integer());
        }
        cell.apply_affinity(Affinity::Numeric, cell.encoding())?;
    }
    let Value::Integer(column) = cell.into_value()? else {
        return Err(non_integer());
    };
    let column = column.clamp(-1, i64::from(i32::MAX)) as i32;
    if column < 0 || column >= cursor.column_count() {
        return Err(standard_error(ResultCode::RANGE).into());
    }
    Ok(cursor.column_locale(column)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{
        Fts5AuxiliaryRegistration, Fts5ExtensionApi, Fts5LegacyTokenizerRegistration,
        Fts5PhraseInstance, Fts5PhraseIter, Fts5PhrasePosition, Fts5QueryPhraseCallback,
        Fts5TokenizerRegistration, Fts5UserData,
    };
    use core::sqliteint::{FuncDestructor, ResolvedCollation};
    use std::any::Any;

    fn unsupported() -> DbError {
        DbError::new(ResultCode::MISUSE, "unexpected fixture operation")
    }

    #[derive(Default)]
    struct Registry {
        functions: Vec<(Vec<u8>, Fts5AuxiliaryRegistration)>,
        reject: Option<&'static [u8]>,
    }

    impl Fts5Api for Registry {
        fn create_function(
            &mut self,
            name: &[u8],
            registration: Fts5AuxiliaryRegistration,
        ) -> DbResult<()> {
            if self.reject == Some(name) {
                return Err(DbError::new(ResultCode::ERROR, "registration failed"));
            }
            self.functions.push((name.to_vec(), registration));
            Ok(())
        }

        fn create_tokenizer(
            &mut self,
            _: &[u8],
            _: Fts5LegacyTokenizerRegistration,
        ) -> DbResult<()> {
            Err(unsupported())
        }
        fn find_tokenizer(&self, _: Option<&[u8]>) -> DbResult<&Fts5LegacyTokenizerRegistration> {
            Err(unsupported())
        }
        fn create_tokenizer_v2(&mut self, _: &[u8], _: Fts5TokenizerRegistration) -> DbResult<()> {
            Err(unsupported())
        }
        fn find_tokenizer_v2(&self, _: Option<&[u8]>) -> DbResult<&Fts5TokenizerRegistration> {
            Err(unsupported())
        }
    }

    #[derive(Default)]
    struct Cursor {
        columns: Vec<Option<&'static [u8]>>,
        locales: Vec<Option<&'static [u8]>>,
        sizes: Vec<i32>,
        phrases: Vec<i32>,
        instances: Vec<Fts5PhraseInstance>,
        fail_instance: Option<i32>,
        fail_token: Option<usize>,
        stop_tokenizer: bool,
        rows: i64,
        tokens: i64,
        hits: Vec<i64>,
        count_calls: usize,
        phrase_calls: Vec<i32>,
        aux: Option<Box<Fts5UserData>>,
        tokenization_locales: Vec<Option<Vec<u8>>>,
    }

    impl Fts5ExtensionApi for Cursor {
        fn user_data(&self) -> Option<&Fts5UserData> {
            None
        }
        fn column_count(&self) -> i32 {
            self.columns.len() as i32
        }
        fn row_count(&mut self) -> DbResult<i64> {
            self.count_calls += 1;
            Ok(self.rows)
        }
        fn column_total_size(&mut self, column: i32) -> DbResult<i64> {
            assert_eq!(column, -1);
            Ok(self.tokens)
        }
        fn tokenize(
            &mut self,
            _: Option<&[u8]>,
            _: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            Err(unsupported())
        }
        fn phrase_count(&self) -> i32 {
            self.phrases.len() as i32
        }
        fn phrase_size(&self, phrase: i32) -> i32 {
            self.phrases[phrase as usize]
        }
        fn inst_count(&mut self) -> DbResult<i32> {
            Ok(self.instances.len() as i32)
        }
        fn inst(&mut self, index: i32) -> DbResult<Fts5PhraseInstance> {
            if self.fail_instance == Some(index) {
                return Err(DbError::new(
                    ResultCode::IOERR_NOMEM,
                    "instance lookup failed",
                ));
            }
            Ok(self.instances[index as usize])
        }
        fn rowid(&self) -> i64 {
            1
        }
        fn column_text(&mut self, column: i32) -> DbResult<Option<&[u8]>> {
            self.columns
                .get(column as usize)
                .copied()
                .ok_or_else(|| DbError::new(ResultCode::RANGE, "column outside fixture"))
        }
        fn column_size(&mut self, column: i32) -> DbResult<i32> {
            if column < 0 {
                Ok(self.sizes.iter().sum())
            } else {
                Ok(self.sizes[column as usize])
            }
        }
        fn query_phrase(
            &mut self,
            phrase: i32,
            _: Option<&Fts5UserData>,
            visit: &mut Fts5QueryPhraseCallback<'_>,
        ) -> DbResult<()> {
            self.phrase_calls.push(phrase);
            for _ in 0..self.hits[phrase as usize] {
                if visit(self)?.is_break() {
                    break;
                }
            }
            Ok(())
        }
        fn set_aux_data(&mut self, data: Option<Box<Fts5UserData>>) -> DbResult<()> {
            self.aux = data;
            Ok(())
        }
        fn aux_data(&self) -> Option<&Fts5UserData> {
            self.aux.as_deref()
        }
        fn take_aux_data(&mut self) -> Option<Box<Fts5UserData>> {
            self.aux.take()
        }
        fn phrase_first(
            &mut self,
            _: i32,
        ) -> DbResult<(Fts5PhraseIter, Option<Fts5PhrasePosition>)> {
            Err(unsupported())
        }
        fn phrase_next(
            &self,
            _: &mut Fts5PhraseIter,
            _: Fts5PhrasePosition,
        ) -> DbResult<Option<Fts5PhrasePosition>> {
            Err(unsupported())
        }
        fn phrase_first_column(&mut self, _: i32) -> DbResult<(Fts5PhraseIter, Option<i32>)> {
            Err(unsupported())
        }
        fn phrase_next_column(&self, _: &mut Fts5PhraseIter, _: i32) -> DbResult<Option<i32>> {
            Err(unsupported())
        }
        fn query_token(&self, _: i32, _: i32) -> DbResult<&[u8]> {
            Err(unsupported())
        }
        fn inst_token(&mut self, _: i32, _: i32) -> DbResult<Option<&[u8]>> {
            Err(unsupported())
        }
        fn column_locale(&mut self, column: i32) -> DbResult<Option<&[u8]>> {
            Ok(self.locales.get(column as usize).copied().flatten())
        }
        fn tokenize_v2(
            &mut self,
            text: Option<&[u8]>,
            locale: Option<&[u8]>,
            emit: &mut Fts5TokenCallback<'_>,
        ) -> DbResult<ControlFlow<()>> {
            self.tokenization_locales.push(locale.map(<[u8]>::to_vec));
            if self.stop_tokenizer {
                return Ok(ControlFlow::Break(()));
            }
            let text = text.unwrap_or_default();
            let separator = |byte| sentence_space(byte) || matches!(byte, b'.' | b':' | 0);
            let (mut start, mut position) = (0, 0);
            while start < text.len() {
                if separator(text[start]) {
                    start += 1;
                    continue;
                }
                let mut end = start + 1;
                while end < text.len() && !separator(text[end]) {
                    end += 1;
                }
                if self.fail_token == Some(position) {
                    return Err(DbError::new(ResultCode::ERROR, "tokenizer diagnostic"));
                }
                let token = Fts5Token {
                    text: &text[start..end],
                    start,
                    end,
                    flags: 0,
                };
                if emit(token)?.is_break()
                    || emit(Fts5Token {
                        flags: Fts5Token::COLOCATED,
                        ..token
                    })?
                    .is_break()
                {
                    return Ok(ControlFlow::Break(()));
                }
                start = end;
                position += 1;
            }
            Ok(ControlFlow::Continue(()))
        }
    }

    struct SqlResult {
        result: DbResult<Value>,
        aggregate: Option<Box<dyn Any + Send>>,
        connection: Option<DbError>,
    }

    impl FunctionContext for SqlResult {
        fn connection_error(&self) -> Option<DbError> {
            self.connection.clone()
        }
        fn set_result(&mut self, value: Value) {
            self.result = Ok(value);
        }
        fn set_result_transient(&mut self, bytes: &[u8], encoding: Option<Encoding>) {
            self.set_result(Value::Text {
                bytes: bytes.to_vec(),
                encoding: encoding.unwrap(),
            });
        }
        fn set_result_pointer(
            &mut self,
            _: Box<dyn Any + Send + Sync>,
            _: &[u8],
            _: Option<FuncDestructor>,
        ) {
            panic!("unexpected pointer result");
        }
        fn set_result_subtype(&mut self, _: u8) {
            panic!("unexpected result subtype");
        }
        fn argument_subtype(&self, _: usize) -> Option<u8> {
            None
        }
        fn set_error(&mut self, error: DbError) {
            self.result = Err(error);
        }
        fn set_error_nomem(&mut self) {
            self.set_error(out_of_memory());
        }
        fn aggregate_state(&mut self) -> &mut Option<Box<dyn Any + Send>> {
            &mut self.aggregate
        }
        fn collation(&self) -> Option<ResolvedCollation<'_>> {
            None
        }
    }

    fn call<'a>(
        function: &dyn Fts5Auxiliary<Fts5Context<'a>>,
        cursor: &'a mut Cursor,
        args: Vec<Value>,
    ) -> DbResult<Value> {
        let cells: Vec<_> = args
            .into_iter()
            .map(|value| Mem::from_value(value, Default::default()))
            .collect();
        let args: Vec<_> = cells.iter().map(Mem::callback_value).collect();
        let mut sql = SqlResult {
            result: Err(unsupported()),
            aggregate: None,
            connection: None,
        };
        function.call(cursor, &mut sql, &args);
        sql.result
    }

    fn text(bytes: &[u8]) -> Value {
        Value::Text {
            bytes: bytes.to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    fn instance(phrase: i32, column: i32, offset: i32) -> Fts5PhraseInstance {
        Fts5PhraseInstance {
            phrase,
            position: Fts5PhrasePosition { column, offset },
        }
    }

    #[test]
    fn registration_order_and_early_failure() {
        let mut registry = Registry::default();
        sqlite3_fts5_aux_init(&mut registry).unwrap();
        let names: Vec<_> = registry
            .functions
            .iter()
            .map(|(name, _)| name.as_slice())
            .collect();
        assert_eq!(
            names,
            [
                b"snippet".as_slice(),
                b"highlight",
                b"bm25",
                b"fts5_get_locale"
            ]
        );
        let result = call(
            registry.functions[1].1.implementation.as_ref(),
            &mut Cursor::default(),
            vec![],
        );
        assert_eq!(
            result.unwrap_err().message_bytes(),
            b"wrong number of arguments to function highlight()"
        );

        let mut registry = Registry {
            reject: Some(b"bm25"),
            ..Registry::default()
        };
        assert_eq!(
            sqlite3_fts5_aux_init(&mut registry)
                .unwrap_err()
                .message_bytes(),
            b"registration failed"
        );
        assert_eq!(registry.functions.len(), 2);
    }

    #[test]
    fn highlight_overlaps_colocated_tokens_and_byte_text() {
        let mut cursor = Cursor {
            columns: vec![Some(b"\xff caf\xc3\xa9 x y.z \0tail"), None],
            locales: vec![Some(b"loc\0\xff")],
            phrases: vec![2, 2, 1],
            instances: vec![instance(0, 0, 1), instance(1, 0, 2), instance(2, 0, 4)],
            ..Cursor::default()
        };
        let args = |column| {
            vec![
                Value::Integer(column),
                Value::Blob(b"<\0discard".to_vec()),
                text(b">"),
            ]
        };
        assert_eq!(
            call(&Builtin::Highlight, &mut cursor, args(0)).unwrap(),
            text(b"\xff <caf\xc3\xa9 x y>.<z> ")
        );
        assert_eq!(
            cursor.tokenization_locales,
            vec![Some(b"loc\0\xff".to_vec())]
        );
        assert_eq!(
            call(&Builtin::Highlight, &mut cursor, args(1)).unwrap(),
            Value::Null
        );
        assert_eq!(
            call(&Builtin::Highlight, &mut cursor, args(1_i64 << 32)).unwrap(),
            text(b"")
        );
    }

    #[test]
    fn highlight_propagates_tokenizer_and_lookahead_diagnostics() {
        let mut cursor = Cursor {
            columns: vec![Some(b"one two three four five")],
            phrases: vec![1],
            instances: vec![instance(0, 0, 1), instance(0, 0, 3), instance(0, 0, 4)],
            fail_instance: Some(2),
            fail_token: Some(0),
            ..Cursor::default()
        };
        let args = || vec![Value::Integer(0), text(b"["), text(b"]")];
        let error = call(&Builtin::Highlight, &mut cursor, args()).unwrap_err();
        assert_eq!(error, standard_error(ResultCode::ERROR));
        let mut sql = SqlResult {
            result: Ok(Value::Null),
            aggregate: None,
            connection: Some(DbError::new(ResultCode::ERROR, "connection diagnostic")),
        };
        let cells = args()
            .into_iter()
            .map(|value| Mem::from_value(value, Default::default()))
            .collect::<Vec<_>>();
        let values = cells.iter().map(Mem::callback_value).collect::<Vec<_>>();
        Builtin::Highlight.call(&mut cursor, &mut sql, &values);
        assert_eq!(
            sql.result,
            Err(DbError::new(ResultCode::ERROR, "connection diagnostic"))
        );
        cursor.fail_token = None;
        let error = call(&Builtin::Highlight, &mut cursor, args()).unwrap_err();
        assert_eq!(error, standard_error(ResultCode::IOERR_NOMEM));
        Builtin::Highlight.call(&mut cursor, &mut sql, &values);
        assert_eq!(sql.result, Err(standard_error(ResultCode::IOERR_NOMEM)));
        cursor.stop_tokenizer = true;
        assert_eq!(
            call(&Builtin::Highlight, &mut cursor, args())
                .unwrap_err()
                .code,
            ResultCode::DONE
        );
    }

    #[test]
    fn snippet_reports_the_standard_corruption_error_for_a_shortened_row() {
        let mut cursor = Cursor {
            columns: vec![Some(b"short")],
            sizes: vec![1],
            phrases: vec![1],
            instances: vec![instance(0, 0, 4)],
            ..Cursor::default()
        };
        assert_eq!(
            call(
                &Builtin::Snippet,
                &mut cursor,
                vec![
                    Value::Integer(0),
                    text(b"["),
                    text(b"]"),
                    text(b"..."),
                    Value::Integer(5)
                ]
            ),
            Err(DbError::new(
                FTS5_CORRUPT,
                "database disk image is malformed"
            ))
        );
    }

    #[test]
    fn snippet_prefers_distinct_phrases_and_sentence_start() {
        let mut cursor = Cursor {
            columns: vec![
                Some(b"zero one two three four"),
                Some(b"aaa bbb: ccc hit end. tail"),
            ],
            locales: vec![None, Some(b"locale")],
            sizes: vec![5, 6],
            phrases: vec![1, 1],
            instances: vec![instance(0, 0, 1), instance(0, 1, 3), instance(1, 1, 4)],
            ..Cursor::default()
        };
        let args = |column| {
            vec![
                Value::Integer(column),
                text(b"["),
                text(b"]"),
                text(b"..."),
                Value::Integer(3),
            ]
        };
        assert_eq!(
            call(&Builtin::Snippet, &mut cursor, args(-22)).unwrap(),
            text(b"...ccc [hit] [end]...")
        );
        assert_eq!(
            cursor.tokenization_locales,
            vec![None, Some(b"locale".to_vec()), Some(b"locale".to_vec())]
        );
        assert_eq!(
            call(&Builtin::Snippet, &mut cursor, args(0)).unwrap(),
            text(b"zero [one] two...")
        );
        assert_eq!(
            call(&Builtin::Snippet, &mut cursor, args(i64::MAX))
                .unwrap_err()
                .code,
            ResultCode::RANGE
        );
        cursor.instances[0].position.offset = 6;
        assert_eq!(
            call(&Builtin::Snippet, &mut cursor, args(0))
                .unwrap_err()
                .code,
            FTS5_CORRUPT
        );
    }

    #[test]
    fn snippet_token_limit_clamps_at_both_ends() {
        let long = b"hit x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x tail";
        let mut cursor = Cursor {
            columns: vec![Some(long)],
            sizes: vec![65],
            phrases: vec![1],
            instances: vec![instance(0, 0, 0)],
            ..Cursor::default()
        };
        let args = |limit| {
            vec![
                Value::Integer(0),
                text(b"["),
                text(b"]"),
                text(b"..."),
                Value::Integer(limit),
            ]
        };
        let mut expected = b"[hit]".to_vec();
        expected.extend_from_slice(long[3..].strip_suffix(b" tail").unwrap());
        expected.extend_from_slice(b"...");
        assert_eq!(
            call(&Builtin::Snippet, &mut cursor, args(i64::MAX)).unwrap(),
            text(&expected)
        );
        let mut expected = b"[hit]".to_vec();
        expected.extend_from_slice(b"...");
        assert_eq!(
            call(&Builtin::Snippet, &mut cursor, args(-1)).unwrap(),
            text(&expected)
        );
    }

    #[test]
    fn snippet_closes_a_phrase_cut_off_by_the_window() {
        let mut cursor = Cursor {
            columns: vec![Some(b"one two three four five"), None, Some(b"")],
            sizes: vec![5, 0, 0],
            phrases: vec![3],
            instances: vec![instance(0, 0, 1)],
            ..Cursor::default()
        };
        let args = |column| {
            vec![
                Value::Integer(column),
                text(b"["),
                text(b"]"),
                text(b"..."),
                Value::Integer(2),
            ]
        };
        assert_eq!(
            call(&Builtin::Snippet, &mut cursor, args(0)).unwrap(),
            text(b"one [two]...")
        );
        assert_eq!(
            call(&Builtin::Snippet, &mut cursor, args(1)).unwrap(),
            Value::Null
        );
        assert_eq!(
            call(&Builtin::Snippet, &mut cursor, args(2)).unwrap(),
            text(b"")
        );
    }

    #[test]
    fn bm25_weights_idf_floor_and_query_cache() {
        let mut cursor = Cursor {
            sizes: vec![3, 2],
            phrases: vec![1, 1],
            instances: vec![instance(0, 0, 0), instance(0, 1, 0), instance(1, 1, 1)],
            rows: 10,
            tokens: 50,
            hits: vec![2, 6],
            ..Cursor::default()
        };
        let args = || vec![text(b"2.5xyz")];
        let Value::Real(first) = call(&Builtin::Bm25, &mut cursor, args()).unwrap() else {
            panic!("expected a score")
        };
        assert!((first + 3.4_f64.ln() * (7.7 / 4.7) + 1e-6).abs() < 1e-14);
        cursor.instances = vec![instance(1, 0, 1)];
        let Value::Real(second) = call(&Builtin::Bm25, &mut cursor, args()).unwrap() else {
            panic!("expected a score")
        };
        assert!((second + 1e-6 * (5.5 / 3.7)).abs() < 1e-20);
        assert_eq!(cursor.count_calls, 1);
        assert_eq!(cursor.phrase_calls, [0, 1]);
    }

    #[test]
    fn locale_accepts_integer_text_and_preserves_explicit_byte_length() {
        let mut cursor = Cursor {
            columns: vec![None, None],
            locales: vec![Some(b"\xff\0loc"), None],
            ..Cursor::default()
        };
        let locale = |cursor: &mut Cursor, value| call(&Builtin::GetLocale, cursor, vec![value]);
        assert_eq!(
            locale(&mut cursor, text(b"  +00 \t")).unwrap(),
            text(b"\xff\0loc")
        );
        assert_eq!(locale(&mut cursor, Value::Integer(1)).unwrap(), Value::Null);
        for value in [
            text(b"0.0"),
            text(b"0e0"),
            Value::Real(0.0),
            Value::Blob(b"0".to_vec()),
            Value::Null,
        ] {
            let error = locale(&mut cursor, value).unwrap_err();
            assert_eq!(error.code, ResultCode::ERROR);
            assert_eq!(
                error.message_bytes(),
                b"non-integer argument passed to function fts5_get_locale()"
            );
        }
        for value in [text(b"9223372036854775807"), Value::Integer(i64::MIN)] {
            assert_eq!(
                locale(&mut cursor, value).unwrap_err().code,
                ResultCode::RANGE
            );
        }
    }
}
