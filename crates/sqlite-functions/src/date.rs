//! SQLite's millisecond-resolution Julian calendar and SQL date functions.

#![forbid(unsafe_code)]

use core::global::{is_space, SQLITE3_CONFIG};
use core::printf::{sqlite3_snprintf, sqlite3_str_appendf, sqlite3_str_new, PrintfArg};
use core::sqliteint::{
    BuiltinFunction, DbError, DbResult, Encoding, FuncDef, FuncDefHash, FunctionContext,
    FunctionImplementation, FunctionValue, LocalTime, ResultCode, StrAccum, Value,
};
use core::util::atof;
use core::vdbemem::real_same_as_int;
use std::sync::Arc;

const DAY_MS: i64 = 86_400_000;
const HALF_DAY_MS: i64 = DAY_MS / 2;
const UNIX_EPOCH_MS: i64 = 210_866_760_000_000;
const LAST_JULIAN_MS: i64 = 464_269_060_799_999;

#[derive(Clone, Copy, Default)]
struct DateTime {
    jd: i64,
    year: i32,
    month: i32,
    day: i32,
    hour: i32,
    minute: i32,
    second: f64,
    timezone: i32,
    floor_days: i32,
    valid_jd: bool,
    valid_ymd: bool,
    valid_hms: bool,
    raw_number: bool,
    is_error: bool,
    subsec: bool,
    is_utc: bool,
    is_local: bool,
}

fn valid_julian_day(jd: i64) -> bool {
    (0..=LAST_JULIAN_MS).contains(&jd)
}

fn days_of_month(year: i32, month: i32) -> i32 {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        2 if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) => 29,
        2 => 28,
        _ => 30,
    }
}

impl DateTime {
    fn datetime_error(&mut self) {
        *self = Self {
            is_error: true,
            ..Self::default()
        };
    }

    fn compute_jd(&mut self) {
        if self.valid_jd {
            return;
        }
        let (mut year, mut month, day) = if self.valid_ymd {
            (self.year, self.month, self.day)
        } else if self.valid_hms && self.hour == 24 {
            self.hour = 0;
            (2000, 1, 2)
        } else {
            (2000, 1, 1)
        };
        if !(-4713..=9999).contains(&year) || self.raw_number {
            self.datetime_error();
            return;
        }
        if month <= 2 {
            year -= 1;
            month += 12;
        }
        let a = (year + 4800) / 100;
        let b = 38 - a + a / 4;
        let x1 = 36525 * (year + 4716) / 100;
        let x2 = 306001 * (month + 1) / 10000;
        self.jd = i64::from(x1 + x2 + day + b - 1524) * DAY_MS - HALF_DAY_MS;
        self.valid_jd = true;
        if self.valid_hms {
            self.jd += i64::from(self.hour) * 3_600_000
                + i64::from(self.minute) * 60_000
                + (self.second * 1000.0 + 0.5) as i64;
            if self.timezone != 0 {
                self.jd -= i64::from(self.timezone) * 60_000;
                self.clear_ymd_hms_timezone();
                self.is_utc = true;
                self.is_local = false;
            }
        }
    }

    fn compute_ymd(&mut self) {
        if self.valid_ymd {
            return;
        }
        if !self.valid_jd {
            (self.year, self.month, self.day) = (2000, 1, 1);
        } else if !valid_julian_day(self.jd) {
            self.datetime_error();
            return;
        } else {
            let z = ((self.jd + HALF_DAY_MS) / DAY_MS) as i32;
            let alpha = ((f64::from(z) + 32044.75) / 36524.25) as i32 - 52;
            let a = z + 1 + alpha - (alpha + 100) / 4 + 25;
            let b = a + 1524;
            let c = ((f64::from(b) - 122.1) / 365.25) as i32;
            let d = 36525 * (c & 32767) / 100;
            let e = (f64::from(b - d) / 30.6001) as i32;
            self.day = b - d - (30.6001 * f64::from(e)) as i32;
            self.month = if e < 14 { e - 1 } else { e - 13 };
            self.year = c - if self.month > 2 { 4716 } else { 4715 };
        }
        self.valid_ymd = true;
    }

    fn compute_hms(&mut self) {
        if self.valid_hms {
            return;
        }
        self.compute_jd();
        let day_ms = ((i128::from(self.jd) + i128::from(HALF_DAY_MS)) % i128::from(DAY_MS)) as i32;
        let day_min = day_ms / 60_000;
        self.second = f64::from(day_ms % 60_000) / 1000.0;
        self.minute = day_min % 60;
        self.hour = day_min / 60;
        self.raw_number = false;
        self.valid_hms = true;
    }

    fn compute_ymd_hms(&mut self) {
        self.compute_ymd();
        self.compute_hms();
    }

    fn compute_floor(&mut self) {
        self.floor_days = (self.day - days_of_month(self.year, self.month)).max(0);
    }

    fn clear_ymd_hms_timezone(&mut self) {
        self.valid_ymd = false;
        self.valid_hms = false;
        self.timezone = 0;
    }

    fn normalize_month(&mut self) {
        let years = (self.month - 1).div_euclid(12);
        self.year += years;
        self.month -= years * 12;
    }

    fn set_raw_date_number(&mut self, number: f64) {
        self.second = number;
        self.raw_number = true;
        if (0.0..5_373_484.5).contains(&number) {
            self.jd = (number * DAY_MS as f64 + 0.5) as i64;
            self.valid_jd = true;
        }
    }

    fn auto_adjust_date(&mut self) {
        if !self.raw_number || self.valid_jd {
            self.raw_number = false;
        } else if (-210_866_760_000.0..=253_402_300_799.0).contains(&self.second) {
            self.set_unix_ms(self.second * 1000.0 + UNIX_EPOCH_MS as f64);
        }
    }

    fn set_unix_ms(&mut self, jd: f64) {
        self.clear_ymd_hms_timezone();
        self.jd = (jd + 0.5) as i64;
        self.valid_jd = true;
        self.raw_number = false;
    }

    fn unixepoch(&self) -> i64 {
        self.jd / 1000 - UNIX_EPOCH_MS / 1000
    }

    fn unixepoch_subsec(&self) -> f64 {
        (self.jd - UNIX_EPOCH_MS) as f64 / 1000.0
    }

    fn julian_day(&self) -> f64 {
        self.jd as f64 / DAY_MS as f64
    }

    fn days_after_jan01(&self) -> i32 {
        let mut jan01 = Self {
            month: 1,
            day: 1,
            valid_jd: false,
            ..*self
        };
        jan01.compute_jd();
        ((self.jd - jan01.jd + HALF_DAY_MS) / DAY_MS) as i32
    }

    fn days_after_monday(&self) -> i32 {
        (((self.jd + HALF_DAY_MS) / DAY_MS) % 7) as i32
    }

    fn days_after_sunday(&self) -> i32 {
        (((self.jd + 3 * HALF_DAY_MS) / DAY_MS) % 7) as i32
    }

    fn iso_thursday(&self) -> Self {
        let mut thursday = Self {
            jd: self.jd + i64::from(3 - self.days_after_monday()) * DAY_MS,
            valid_ymd: false,
            ..*self
        };
        thursday.compute_ymd();
        thursday
    }
}

fn c_string(bytes: &[u8]) -> &[u8] {
    &bytes[..bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len())]
}

fn skip_space(bytes: &[u8]) -> &[u8] {
    &bytes[bytes.iter().take_while(|&&b| is_space(b)).count()..]
}

fn get_digits<const N: usize>(input: &mut &[u8], spec: &[u8]) -> Option<[i32; N]> {
    const MAX: [i32; 6] = [12, 14, 24, 31, 59, 14712];
    debug_assert_eq!(spec.len(), N * 4 - 1);
    let mut result = [0; N];
    for (field, out) in spec.chunks(4).zip(&mut result) {
        let (digits, rest) = input.split_at_checked(usize::from(field[0] - b'0'))?;
        let mut value = 0;
        for &digit in digits {
            if !digit.is_ascii_digit() {
                return None;
            }
            value = value * 10 + i32::from(digit - b'0');
        }
        if !(i32::from(field[1] - b'0')..=MAX[usize::from(field[2] - b'a')]).contains(&value) {
            return None;
        }
        *input = match field.get(3) {
            Some(separator) => rest.strip_prefix(&[*separator])?,
            None => rest,
        };
        *out = value;
    }
    Some(result)
}

fn parse_timezone(input: &[u8], date: &mut DateTime) -> Option<()> {
    date.timezone = 0;
    match skip_space(input) {
        [] => Some(()),
        [b'Z' | b'z', rest @ ..] if skip_space(rest).is_empty() => {
            date.is_local = false;
            date.is_utc = true;
            Some(())
        }
        [sign @ (b'+' | b'-'), rest @ ..] => {
            let mut rest = rest;
            let [hour, minute] = get_digits(&mut rest, b"20b:20e")?;
            if !skip_space(rest).is_empty() {
                return None;
            }
            date.timezone = if *sign == b'-' { -1 } else { 1 } * (hour * 60 + minute);
            if date.timezone == 0 {
                date.is_local = false;
                date.is_utc = true;
            }
            Some(())
        }
        _ => None,
    }
}

fn parse_hhmmss(mut input: &[u8], date: &mut DateTime, allow_timezone: bool) -> Option<()> {
    let [hour, minute] = get_digits(&mut input, b"20c:20e")?;
    let mut seconds = 0;
    let mut fraction = 0.0;
    if let Some(rest) = input.strip_prefix(b":") {
        input = rest;
        [seconds] = get_digits(&mut input, b"20e")?;
        if let [b'.', digit, ..] = input {
            if digit.is_ascii_digit() {
                input = &input[1..];
                let mut scale = 1.0;
                while let Some((&digit, rest)) = input.split_first() {
                    if !digit.is_ascii_digit() {
                        break;
                    }
                    fraction = fraction * 10.0 + f64::from(digit) - f64::from(b'0');
                    scale *= 10.0;
                    input = rest;
                }
                fraction /= scale;
                if fraction > 0.999 {
                    fraction = 0.999;
                }
            }
        }
    }
    if hour == 24 && (minute != 0 || seconds != 0 || fraction != 0.0) {
        return None;
    }
    date.valid_jd = false;
    date.raw_number = false;
    date.valid_hms = true;
    (date.hour, date.minute, date.second) = (hour, minute, f64::from(seconds) + fraction);
    if !allow_timezone && !input.is_empty() {
        return None;
    }
    parse_timezone(input, date)
}

fn parse_yyyymmdd(mut input: &[u8], date: &mut DateTime) -> Option<()> {
    let negative = input.first() == Some(&b'-');
    if negative {
        input = &input[1..];
    }
    let [mut year, mut month, mut day] = get_digits(&mut input, b"40f-21a-21d")?;
    if negative {
        year = -year;
    }
    input = &input[input
        .iter()
        .take_while(|&&b| b == b'T' || is_space(b))
        .count()..];
    if parse_hhmmss(input, date, true).is_some() {
        if date.hour == 24 {
            let max_day = days_of_month(year, month);
            date.hour = 0;
            day += 1;
            if day > max_day {
                day -= max_day;
                month += 1;
                if month > 12 {
                    month = 1;
                    year += 1;
                }
            }
        }
    } else if input.is_empty() {
        date.valid_hms = false;
    } else {
        return None;
    }
    date.valid_jd = false;
    date.valid_ymd = true;
    (date.year, date.month, date.day) = (year, month, day);
    date.compute_floor();
    if date.timezone != 0 {
        date.compute_jd();
    }
    Some(())
}

fn set_date_time_to_current(ctx: &mut dyn FunctionContext, date: &mut DateTime) -> bool {
    let Some(jd) = ctx.stmt_current_time().filter(|&jd| jd > 0) else {
        return false;
    };
    date.jd = jd;
    date.valid_jd = true;
    date.is_utc = true;
    date.is_local = false;
    date.clear_ymd_hms_timezone();
    true
}

fn subsec_modifier(input: &[u8]) -> bool {
    input.eq_ignore_ascii_case(b"subsec") || input.eq_ignore_ascii_case(b"subsecond")
}

fn parse_date_or_time(
    ctx: &mut dyn FunctionContext,
    name: &str,
    input: &[u8],
    date: &mut DateTime,
) -> DbResult<bool> {
    if parse_yyyymmdd(input, date).is_some() || parse_hhmmss(input, date, true).is_some() {
        return Ok(true);
    }
    if input.eq_ignore_ascii_case(b"now") {
        ctx.check_nondeterministic(name)?;
        return Ok(set_date_time_to_current(ctx, date));
    }
    let (number, rc) = atof(input);
    if rc > 0 {
        date.set_raw_date_number(number);
        return Ok(true);
    }
    if subsec_modifier(input) {
        ctx.check_nondeterministic(name)?;
        date.subsec = true;
        return Ok(set_date_time_to_current(ctx, date));
    }
    Ok(false)
}

fn localtime_unavailable() -> DbError {
    DbError::new(ResultCode::ERROR, "local time unavailable")
}

fn os_localtime(unix_seconds: i64) -> DbResult<LocalTime> {
    let (fault, alternate) = {
        let config = SQLITE3_CONFIG.read().map_err(|_| localtime_unavailable())?;
        (config.fail_localtime, config.alternate_localtime.clone())
    };
    if fault {
        return alternate.ok_or_else(localtime_unavailable)?(unix_seconds)
            .map_err(|_| localtime_unavailable());
    }
    local_zone::localtime(unix_seconds)
}

fn to_localtime(
    date: &mut DateTime,
    localtime: impl FnOnce(i64) -> DbResult<LocalTime>,
) -> DbResult<()> {
    const LOCALTIME_MAX: i64 = 213_014_145_600_000;
    date.compute_jd();
    let (unix_seconds, year_diff) = if (UNIX_EPOCH_MS..=LOCALTIME_MAX).contains(&date.jd) {
        (date.unixepoch(), 0)
    } else {
        let mut mapped = *date;
        mapped.compute_ymd_hms();
        let diff = (2000 + mapped.year % 4) - mapped.year;
        mapped.year += diff;
        mapped.valid_jd = false;
        mapped.compute_jd();
        (mapped.unixepoch(), diff)
    };
    let local = localtime(unix_seconds)?;
    date.year = local.year - year_diff;
    date.month = i32::from(local.month);
    date.day = i32::from(local.day);
    date.hour = i32::from(local.hour);
    date.minute = i32::from(local.minute);
    date.second = f64::from(local.second) + (date.jd % 1000) as f64 * 0.001;
    date.valid_ymd = true;
    date.valid_hms = true;
    date.valid_jd = false;
    date.raw_number = false;
    date.timezone = 0;
    date.is_error = false;
    Ok(())
}

fn to_utc(date: &mut DateTime, localtime: impl Fn(i64) -> DbResult<LocalTime>) -> DbResult<()> {
    if !date.is_utc {
        let subsec = date.subsec;
        date.compute_jd();
        let original = date.jd;
        let mut guess = original;
        let mut error = 0;
        for _ in 0..4 {
            guess -= error;
            let mut local = DateTime {
                jd: guess,
                valid_jd: true,
                ..DateTime::default()
            };
            to_localtime(&mut local, &localtime)?;
            local.compute_jd();
            error = local.jd - original;
            if error == 0 {
                break;
            }
        }
        *date = DateTime {
            jd: guess,
            valid_jd: true,
            is_utc: true,
            subsec,
            ..DateTime::default()
        };
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum CalendarShift {
    None,
    Month,
    Year,
}

struct Transform {
    name: &'static [u8],
    limit: f32,
    seconds: f64,
    calendar: CalendarShift,
}

const TRANSFORMS: [Transform; 6] = [
    Transform {
        name: b"second",
        limit: 4.6427e14,
        seconds: 1.0,
        calendar: CalendarShift::None,
    },
    Transform {
        name: b"minute",
        limit: 7.7379e12,
        seconds: 60.0,
        calendar: CalendarShift::None,
    },
    Transform {
        name: b"hour",
        limit: 1.2897e11,
        seconds: 3600.0,
        calendar: CalendarShift::None,
    },
    Transform {
        name: b"day",
        limit: 5_373_485.0,
        seconds: 86_400.0,
        calendar: CalendarShift::None,
    },
    Transform {
        name: b"month",
        limit: 176_546.0,
        seconds: 2_592_000.0,
        calendar: CalendarShift::Month,
    },
    Transform {
        name: b"year",
        limit: 14_713.0,
        seconds: 31_536_000.0,
        calendar: CalendarShift::Year,
    },
];

fn parse_numeric_modifier(input: &[u8], date: &mut DateTime) -> Option<()> {
    let sign = input[0];
    let mut n = 1;
    while let Some(&b) = input.get(n) {
        if b == b':' || is_space(b) {
            break;
        }
        if b == b'-'
            && [(5, &b"40f"[..]), (6, &b"50f"[..])]
                .iter()
                .any(|&(width, spec)| {
                    n == width && get_digits::<1>(&mut &input[1..], spec).is_some()
                })
        {
            break;
        }
        n += 1;
    }
    let (mut amount, rc) = atof(&input[..n]);
    if rc <= 0 {
        return None;
    }
    let time_only = input.get(n) != Some(&b'-');
    let mut tail = input;
    if !time_only {
        if !matches!(sign, b'+' | b'-') {
            return None;
        }
        tail = &input[1..];
        let [year, month, mut day] = get_digits(
            &mut tail,
            if n == 5 {
                b"40f-20a-20d"
            } else {
                b"50f-20a-20d"
            },
        )?;
        if month >= 12 || day >= 31 {
            return None;
        }
        date.compute_ymd_hms();
        date.valid_jd = false;
        if sign == b'-' {
            date.year -= year;
            date.month -= month;
            day = -day;
        } else {
            date.year += year;
            date.month += month;
        }
        date.normalize_month();
        date.compute_floor();
        date.compute_jd();
        date.valid_hms = false;
        date.valid_ymd = false;
        date.jd += i64::from(day) * DAY_MS;
        match tail {
            [] => return Some(()),
            [space, rest @ ..] if is_space(*space) => {
                get_digits::<2>(&mut &rest[..], b"20c:20e")?;
                tail = rest;
                n = 2;
            }
            _ => return None,
        }
    }
    if tail.get(n) == Some(&b':') {
        let mut shift = DateTime::default();
        let clock = if tail[0].is_ascii_digit() {
            tail
        } else {
            &tail[1..]
        };
        parse_hhmmss(clock, &mut shift, false)?;
        let full_day = shift.hour == 24;
        shift.compute_jd();
        let ms = (shift.jd - HALF_DAY_MS) % DAY_MS + if full_day { DAY_MS } else { 0 };
        date.compute_jd();
        date.clear_ymd_hms_timezone();
        date.jd += if sign == b'-' { -ms } else { ms };
        if time_only {
            date.floor_days = 0;
        }
        return Some(());
    }

    let mut unit = skip_space(&input[n..]);
    if !(3..=10).contains(&unit.len()) {
        return None;
    }
    if unit.last().is_some_and(|b| b.eq_ignore_ascii_case(&b's')) {
        unit = &unit[..unit.len() - 1];
    }
    date.compute_jd();
    date.floor_days = 0;
    let transform = TRANSFORMS.iter().find(|transform| {
        let limit = f64::from(transform.limit);
        unit.eq_ignore_ascii_case(transform.name) && amount > -limit && amount < limit
    })?;
    let rounder = if amount < 0.0 { -0.5 } else { 0.5 };
    let whole = amount as i32;
    match transform.calendar {
        CalendarShift::None => {}
        CalendarShift::Month => {
            date.compute_ymd_hms();
            date.month += whole;
            date.normalize_month();
            date.compute_floor();
            date.valid_jd = false;
            amount -= f64::from(whole);
        }
        CalendarShift::Year => {
            date.compute_ymd_hms();
            date.year += whole;
            date.compute_floor();
            date.valid_jd = false;
            amount -= f64::from(whole);
        }
    }
    date.compute_jd();
    date.jd += (amount * 1000.0 * transform.seconds + rounder) as i64;
    date.clear_ymd_hms_timezone();
    Some(())
}

fn strip_ascii_prefix<'a>(input: &'a [u8], prefix: &[u8]) -> Option<&'a [u8]> {
    let (start, rest) = input.split_at_checked(prefix.len())?;
    start.eq_ignore_ascii_case(prefix).then_some(rest)
}

fn start_or_end(date: &mut DateTime, part: &[u8], end: bool) -> bool {
    if !date.valid_jd && !date.valid_ymd && !date.valid_hms {
        return false;
    }
    date.compute_ymd();
    date.valid_hms = true;
    (date.hour, date.minute, date.second) = if end { (23, 59, 59.999) } else { (0, 0, 0.0) };
    date.raw_number = false;
    date.timezone = 0;
    date.valid_jd = false;
    if part.eq_ignore_ascii_case(b"month") {
        date.day = 1;
        if end {
            date.month += 1;
            date.normalize_month();
            date.compute_floor();
            date.compute_jd();
            date.jd -= i64::from(date.floor_days + 1) * DAY_MS;
            date.clear_ymd_hms_timezone();
        } else {
            date.floor_days = 0;
        }
    } else if part.eq_ignore_ascii_case(b"year") {
        (date.month, date.day) = if end { (12, 31) } else { (1, 1) };
        date.floor_days = 0;
    } else if !part.eq_ignore_ascii_case(b"day") {
        return false;
    }
    true
}

fn parse_modifier(
    ctx: &mut dyn FunctionContext,
    name: &str,
    input: &[u8],
    index: usize,
    date: &mut DateTime,
) -> DbResult<bool> {
    let is = |modifier: &[u8]| input.eq_ignore_ascii_case(modifier);
    match input.first().map(u8::to_ascii_lowercase) {
        Some(b'a') if is(b"auto") && index == 1 => date.auto_adjust_date(),
        Some(b'c' | b'f') if is(b"ceiling") || is(b"floor") => {
            date.compute_jd();
            if is(b"floor") {
                date.jd -= i64::from(date.floor_days) * DAY_MS;
            }
            date.floor_days = 0;
            date.clear_ymd_hms_timezone();
        }
        Some(b'e') => {
            return Ok(strip_ascii_prefix(input, b"end of ")
                .is_some_and(|part| start_or_end(date, part, true)));
        }
        Some(b'j') if is(b"julianday") && index == 1 && date.valid_jd && date.raw_number => {
            date.raw_number = false;
        }
        Some(b'l') if is(b"localtime") => {
            ctx.check_nondeterministic(name)?;
            if !date.is_local {
                to_localtime(date, os_localtime)?;
            }
            date.is_utc = false;
            date.is_local = true;
        }
        Some(b'u') if is(b"unixepoch") && index == 1 && date.raw_number => {
            let jd = date.second * 1000.0 + UNIX_EPOCH_MS as f64;
            if !(0.0..(LAST_JULIAN_MS + 1) as f64).contains(&jd) {
                return Ok(false);
            }
            date.set_unix_ms(jd);
        }
        Some(b'u') if is(b"utc") => {
            ctx.check_nondeterministic(name)?;
            to_utc(date, os_localtime)?;
        }
        Some(b'w') => {
            let Some(number) = strip_ascii_prefix(input, b"weekday ") else {
                return Ok(false);
            };
            let (weekday, rc) = atof(number);
            if rc <= 0
                || !(-6.0..=6.0).contains(&weekday)
                || !real_same_as_int(weekday, weekday as i64)
            {
                return Ok(false);
            }
            date.compute_ymd_hms();
            date.timezone = 0;
            date.valid_jd = false;
            date.compute_jd();
            let current = date.days_after_sunday();
            let target = (weekday as i32).abs();
            if current != target {
                let mut days = target - current;
                if current > target {
                    days += 7;
                }
                if number.contains(&b'-') {
                    days -= 7;
                }
                date.jd += i64::from(days) * DAY_MS;
            }
            date.clear_ymd_hms_timezone();
            date.floor_days = 0;
        }
        Some(b's') if subsec_modifier(input) => date.subsec = true,
        Some(b's') => {
            return Ok(strip_ascii_prefix(input, b"start of ")
                .is_some_and(|part| start_or_end(date, part, false)));
        }
        Some(b'+' | b'-' | b'0'..=b'9') => return Ok(parse_numeric_modifier(input, date).is_some()),
        _ => return Ok(false),
    }
    Ok(true)
}

fn is_date(
    ctx: &mut dyn FunctionContext,
    name: &str,
    args: &[FunctionValue<'_>],
) -> DbResult<Option<DateTime>> {
    let mut date = DateTime::default();
    let Some((&first, modifiers)) = args.split_first() else {
        ctx.check_nondeterministic(name)?;
        return Ok(set_date_time_to_current(ctx, &mut date).then_some(date));
    };
    if first.is_null() {
        return Ok(None);
    }
    let number = if first.is_text() || first.borrowed_blob().is_some() {
        None
    } else {
        match first.copy_cell()?.into_value()? {
            Value::Integer(n) | Value::IntReal(n) => Some(n as f64),
            Value::Real(n) => Some(n),
            _ => None,
        }
    };
    if let Some(number) = number {
        date.set_raw_date_number(number);
    } else {
        let mut cell = first.copy_cell()?;
        let Some(text) = cell.value_text(Encoding::Utf8)? else {
            return Ok(None);
        };
        if !parse_date_or_time(ctx, name, c_string(text), &mut date)? {
            return Ok(None);
        }
    }
    for (index, modifier) in modifiers.iter().enumerate() {
        let mut cell = modifier.copy_cell()?;
        let Some(text) = cell.value_text(Encoding::Utf8)? else {
            return Ok(None);
        };
        if !parse_modifier(ctx, name, c_string(text), index + 1, &mut date)? {
            return Ok(None);
        }
    }
    date.compute_jd();
    if date.is_error || !valid_julian_day(date.jd) {
        return Ok(None);
    }
    if date.valid_ymd && date.day > 28 {
        date.valid_ymd = false;
    }
    Ok(Some(date))
}

fn int(n: i32) -> PrintfArg<'static> {
    PrintfArg::Integer(i64::from(n))
}

fn print(out: &mut StrAccum, format: &[u8], args: &[PrintfArg<'_>]) -> DbResult<()> {
    sqlite3_str_appendf(out, format, args, &mut Default::default())
}

fn append_year(out: &mut StrAccum, year: i32) -> DbResult<()> {
    print(
        out,
        if year < 0 { b"-%04d" } else { b"%04d" },
        &[int(year.abs())],
    )
}

fn strftime(ctx: &mut dyn FunctionContext, args: &[FunctionValue<'_>]) -> DbResult<()> {
    let Some((format, args)) = args.split_first() else {
        return Ok(());
    };
    let mut format = format.copy_cell()?;
    let Some(format) = format.value_text(Encoding::Utf8)? else {
        return Ok(());
    };
    let Some(mut date) = is_date(ctx, "strftime", args)? else {
        return Ok(());
    };
    date.compute_ymd_hms();
    let mut rest = c_string(format);
    let mut out = sqlite3_str_new(Some(
        ctx.result_length_limit().try_into().unwrap_or(u32::MAX),
    ));
    let mut error = None;
    while let Some(index) = rest.iter().position(|&b| b == b'%') {
        let (literal, spec) = rest.split_at(index);
        if let Err(append_error) = out.append(literal) {
            error.get_or_insert(append_error);
        }
        let Some((&code, next)) = spec[1..].split_first() else {
            return Ok(());
        };
        rest = next;
        let rendered = match code {
            b'd' | b'e' => print(
                &mut out,
                if code == b'd' { b"%02d" } else { b"%2d" },
                &[int(date.day)],
            ),
            b'f' => {
                let seconds = if date.second > 59.999 {
                    59.999
                } else {
                    date.second
                };
                print(&mut out, b"%06.3f", &[PrintfArg::Real(seconds)])
            }
            b'F' => append_year(&mut out, date.year)
                .and_then(|()| print(&mut out, b"-%02d-%02d", &[int(date.month), int(date.day)])),
            b'G' => append_year(&mut out, date.iso_thursday().year),
            b'g' => print(
                &mut out,
                b"%02d",
                &[int(date.iso_thursday().year.abs() % 100)],
            ),
            b'H' | b'k' => print(
                &mut out,
                if code == b'H' { b"%02d" } else { b"%2d" },
                &[int(date.hour)],
            ),
            b'I' | b'l' => {
                let hour = if date.hour == 0 {
                    12
                } else if date.hour > 12 {
                    date.hour - 12
                } else {
                    date.hour
                };
                print(
                    &mut out,
                    if code == b'I' { b"%02d" } else { b"%2d" },
                    &[int(hour)],
                )
            }
            b'j' => print(&mut out, b"%03d", &[int(date.days_after_jan01() + 1)]),
            b'J' => print(&mut out, b"%.16g", &[PrintfArg::Real(date.julian_day())]),
            b'm' => print(&mut out, b"%02d", &[int(date.month)]),
            b'M' => print(&mut out, b"%02d", &[int(date.minute)]),
            b'p' | b'P' => out.append(match (date.hour >= 12, code) {
                (true, b'p') => b"PM",
                (false, b'p') => b"AM",
                (true, _) => b"pm",
                (false, _) => b"am",
            }),
            b'R' => print(&mut out, b"%02d:%02d", &[int(date.hour), int(date.minute)]),
            b's' if date.subsec => print(
                &mut out,
                b"%.3f",
                &[PrintfArg::Real(date.unixepoch_subsec())],
            ),
            b's' => print(&mut out, b"%lld", &[PrintfArg::Integer(date.unixepoch())]),
            b'S' => print(&mut out, b"%02d", &[int(date.second as i32)]),
            b'T' => print(
                &mut out,
                b"%02d:%02d:%02d",
                &[int(date.hour), int(date.minute), int(date.second as i32)],
            ),
            b'u' | b'w' => {
                let day = date.days_after_sunday() as u8;
                out.append(&[b'0' + if day == 0 && code == b'u' { 7 } else { day }])
            }
            b'U' => print(
                &mut out,
                b"%02d",
                &[int((date.days_after_jan01() - date.days_after_sunday()
                    + 7)
                    / 7)],
            ),
            b'V' => print(
                &mut out,
                b"%02d",
                &[int(date.iso_thursday().days_after_jan01() / 7 + 1)],
            ),
            b'W' => print(
                &mut out,
                b"%02d",
                &[int((date.days_after_jan01() - date.days_after_monday()
                    + 7)
                    / 7)],
            ),
            b'Y' => append_year(&mut out, date.year),
            b'%' => out.append(b"%"),
            _ => return Ok(()),
        };
        if let Err(render_error) = rendered {
            error.get_or_insert(render_error);
        }
    }
    // Unknown conversions return SQL NULL even if a preceding append exceeded the limit.
    if let Some(error) = error {
        return Err(error);
    }
    out.append(rest)?;
    ctx.set_result_transient(&out.finish()?.bytes, Some(Encoding::Utf8));
    Ok(())
}

fn timediff(ctx: &mut dyn FunctionContext, args: &[FunctionValue<'_>]) -> DbResult<()> {
    let [first, second] = args else {
        return Ok(());
    };
    let Some(mut a) = is_date(ctx, "timediff", std::slice::from_ref(first))? else {
        return Ok(());
    };
    let Some(mut b) = is_date(ctx, "timediff", std::slice::from_ref(second))? else {
        return Ok(());
    };
    a.compute_ymd_hms();
    b.compute_ymd_hms();
    let direction = if a.jd >= b.jd { 1 } else { -1 };
    let mut years = direction * (a.year - b.year);
    if years != 0 {
        b.year = a.year;
        b.valid_jd = false;
        b.compute_jd();
    }
    let mut months = direction * (a.month - b.month);
    if months < 0 {
        years -= 1;
        months += 12;
    }
    if months != 0 {
        b.month = a.month;
        b.valid_jd = false;
        b.compute_jd();
    }
    while i64::from(direction) * (a.jd - b.jd) < 0 {
        if months == 0 {
            months = 11;
            years -= 1;
        } else {
            months -= 1;
        }
        b.month -= direction;
        b.normalize_month();
        b.valid_jd = false;
        b.compute_jd();
    }
    const DIFF_ORIGIN: i64 = 148_699_540_800_000;
    a.jd = i64::from(direction) * (a.jd - b.jd) + DIFF_ORIGIN;
    a.clear_ymd_hms_timezone();
    a.compute_ymd_hms();
    let mut out = StrAccum::new(100, 0);
    print(
        &mut out,
        b"%c%04d-%02d-%02d %02d:%02d:%06.3f",
        &[
            int(i32::from(if direction > 0 { b'+' } else { b'-' })),
            int(years),
            int(months),
            int(a.day - 1),
            int(a.hour),
            int(a.minute),
            PrintfArg::Real(a.second),
        ],
    )?;
    ctx.set_result_transient(&out.finish()?.bytes, Some(Encoding::Utf8));
    Ok(())
}

#[derive(Clone, Copy)]
enum Output {
    JulianDay,
    UnixEpoch,
    Date,
    Time,
    DateTime,
    Strftime,
    TimeDiff,
}

impl Output {
    fn invoke(
        self,
        ctx: &mut dyn FunctionContext,
        name: &str,
        args: &[FunctionValue<'_>],
    ) -> DbResult<()> {
        match self {
            Self::Strftime => return strftime(ctx, args),
            Self::TimeDiff => return timediff(ctx, args),
            _ => {}
        }
        let Some(mut date) = is_date(ctx, name, args)? else {
            return Ok(());
        };
        match self {
            Self::JulianDay => ctx.set_result(Value::Real(date.julian_day())),
            Self::UnixEpoch if date.subsec => ctx.set_result(Value::Real(date.unixepoch_subsec())),
            Self::UnixEpoch => ctx.set_result(Value::Integer(date.unixepoch())),
            Self::Date | Self::Time | Self::DateTime => return self.emit_calendar(ctx, &mut date),
            Self::Strftime | Self::TimeDiff => unreachable!(),
        }
        Ok(())
    }

    fn emit_calendar(self, ctx: &mut dyn FunctionContext, date: &mut DateTime) -> DbResult<()> {
        let mut text = [0; 32];
        let mut n = 0;
        if !matches!(self, Self::Time) {
            date.compute_ymd();
            n = sqlite3_snprintf(
                &mut text,
                if date.year < 0 {
                    b"-%04d-%02d-%02d"
                } else {
                    b"%04d-%02d-%02d"
                },
                &[int(date.year.abs()), int(date.month), int(date.day)],
                &mut Default::default(),
            )?;
        }
        if !matches!(self, Self::Date) {
            if n != 0 {
                text[n] = b' ';
                n += 1;
            }
            date.compute_hms();
            let ms = (date.second * 1000.0 + 0.5) as i32;
            let (format, seconds) = if date.subsec {
                (&b"%02d:%02d:%02d.%03d"[..], ms / 1000)
            } else {
                (&b"%02d:%02d:%02d"[..], date.second as i32)
            };
            n += sqlite3_snprintf(
                &mut text[n..],
                format,
                &[
                    int(date.hour),
                    int(date.minute),
                    int(seconds),
                    int(ms % 1000),
                ],
                &mut Default::default(),
            )?;
        }
        ctx.set_result_transient(&text[..n], Some(Encoding::Utf8));
        Ok(())
    }
}

/// Register the date/time scalars for the native SQLite build profile.
pub fn sqlite3_register_date_time_functions(registry: &mut FuncDefHash) -> DbResult<()> {
    use BuiltinFunction::{Date, PureDate};
    use Output::{Date as DateOutput, DateTime, JulianDay, Strftime, Time, TimeDiff, UnixEpoch};
    for (name, arity, flavor, output) in [
        ("julianday", -1, PureDate, JulianDay),
        ("unixepoch", -1, PureDate, UnixEpoch),
        ("date", -1, PureDate, DateOutput),
        ("time", -1, PureDate, Time),
        ("datetime", -1, PureDate, DateTime),
        ("strftime", -1, PureDate, Strftime),
        ("timediff", 2, PureDate, TimeDiff),
        ("current_time", 0, Date, Time),
        ("current_timestamp", 0, Date, DateTime),
        ("current_date", 0, Date, DateOutput),
    ] {
        registry.insert(FuncDef::builtin(
            Arc::from(name.as_bytes()),
            arity,
            flavor,
            FunctionImplementation::Scalar(Arc::new(move |ctx, args| {
                let args = if flavor == Date { &[] } else { args };
                if let Err(error) = output.invoke(ctx, name, args) {
                    if error.code.primary() == ResultCode::NOMEM {
                        ctx.set_error_nomem();
                    } else {
                        ctx.set_error(error);
                    }
                }
            })),
        ))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sqliteint::{
        FunctionRegistry, LocaltimeHook, SQLITE_FUNC_CONSTANT, SQLITE_FUNC_SLOCHNG,
    };
    use core::vdbemem::{DeterminismRequirement, Mem, ScalarInvocation, ValueSettings};
    use std::sync::RwLock;

    static LOCALTIME_CONFIG_TEST: RwLock<()> = RwLock::new(());

    struct RestoreLocaltimeConfig(bool, Option<LocaltimeHook>);

    impl Drop for RestoreLocaltimeConfig {
        fn drop(&mut self) {
            let mut config = SQLITE3_CONFIG.write().unwrap();
            config.fail_localtime = self.0;
            config.alternate_localtime = self.1.take();
        }
    }

    fn text(bytes: impl AsRef<[u8]>) -> Value {
        Value::Text {
            bytes: bytes.as_ref().to_vec(),
            encoding: Encoding::Utf8,
        }
    }

    fn call_with(
        name: &str,
        values: &[Value],
        invocation: ScalarInvocation<'_>,
    ) -> DbResult<Value> {
        let _config = LOCALTIME_CONFIG_TEST.read().unwrap();
        call_with_settings(name, values, invocation, ValueSettings::default())
    }

    fn call_with_settings(
        name: &str,
        values: &[Value],
        invocation: ScalarInvocation<'_>,
        settings: ValueSettings,
    ) -> DbResult<Value> {
        let mut builtins = FuncDefHash::default();
        sqlite3_register_date_time_functions(&mut builtins).unwrap();
        let applications = FunctionRegistry::default();
        let function = applications
            .find_function(
                &builtins,
                name.as_bytes(),
                values.len() as i16,
                Encoding::Utf8,
                false,
            )
            .callable()
            .unwrap();
        let mems: Vec<_> = values
            .iter()
            .cloned()
            .map(|value| Mem::from_value(value, settings))
            .collect();
        let args: Vec<_> = mems.iter().map(Mem::callback_value).collect();
        let mut result = Mem::new(settings);
        result.call_scalar_with_invocation(function, &args, None, invocation)?;
        result.into_value()
    }

    fn call(name: &str, args: &[Value]) -> Value {
        call_with(name, args, ScalarInvocation::default()).unwrap()
    }

    fn check(name: &str, args: &[&str], expected: Option<&str>) {
        let args: Vec<_> = args.iter().map(text).collect();
        assert_eq!(
            call(name, &args),
            expected.map_or(Value::Null, text),
            "{name}({args:?})"
        );
    }

    #[test]
    fn calendar_parsing_normalizes_overflow_and_timezone() {
        for (input, expected) in [
            ("2023-02-31", Some("2023-03-03 00:00:00")),
            ("2024-02-29TT24:00Z", Some("2024-03-01 00:00:00")),
            ("24:00", Some("2000-01-02 00:00:00")),
            ("2000-01-01 00:02 +14:59", Some("1999-12-31 09:03:00")),
            ("-0001-12-31 12:00", Some("-0001-12-31 12:00:00")),
            ("2024-02-29 24:00:00.001", None),
            ("2024-02-29t12:00", None),
            ("2024-01-01 00:00 +15:00", None),
            ("2024-01-01Z", None),
        ] {
            check("datetime", &[input], expected);
        }
        check("time", &["10:20:59.9999", "subsec"], Some("10:20:59.999"));
        check("time", &["10:20:01.1235", "subsec"], Some("10:20:01.124"));
        assert_eq!(
            call("date", &[Value::Blob(b"2000-01-01\0ignored".to_vec())]),
            text("2000-01-01")
        );
        assert_eq!(call("date", &[Value::Null]), Value::Null);
    }

    #[test]
    fn julian_days_unix_numbers_and_modifier_placement() {
        assert_eq!(
            call("julianday", &[text("1970-01-01")]),
            Value::Real(2_440_587.5)
        );
        assert_eq!(
            call("unixepoch", &[text("1969-12-31 23:59:59.999")]),
            Value::Integer(-1)
        );
        assert_eq!(
            call(
                "unixepoch",
                &[text("1969-12-31 23:59:59.999"), text("subsecond")]
            ),
            Value::Real(-0.001)
        );
        assert_eq!(
            call("datetime", &[Value::Integer(0), text("unixepoch")]),
            text("1970-01-01 00:00:00")
        );
        assert_eq!(
            call("datetime", &[Value::Real(0.0), text("auto")]),
            text("-4713-11-24 12:00:00")
        );
        check(
            "datetime",
            &["0", "julianday"],
            Some("-4713-11-24 12:00:00"),
        );
        check("datetime", &["-210866760001", "unixepoch"], None);
        check("datetime", &["2020-01-01", "julianday"], None);
        check("datetime", &["0", "subsec", "unixepoch"], None);
        check("datetime", &["0", "julianday", "auto"], None);
        check("datetime", &["253402300800", "unixepoch"], None);
        check(
            "datetime",
            &["253402300799.999", "unixepoch", "subsec"],
            Some("9999-12-31 23:59:59.999"),
        );
        check("datetime", &["253402300799.999", "auto"], None);
        check("datetime", &["5373484.5"], None);
        check("datetime", &["9999-12-31 24:00"], None);
    }

    #[test]
    fn calendar_modifiers_preserve_floor_and_do_not_accept_invalid_shifts() {
        for (args, expected) in [
            (
                &["2024-02-29", "+1 year", "floor"][..],
                Some("2025-02-28 00:00:00.000"),
            ),
            (
                &["2024-02-29", "+1 year", "ceiling"][..],
                Some("2025-03-01 00:00:00.000"),
            ),
            (
                &["2023-01-31 05:12", "+0000-01-00 04:00", "floor"][..],
                Some("2023-02-28 09:12:00.000"),
            ),
            (
                &["2023-01-31", "+1 month", "+01:00", "floor"][..],
                Some("2023-03-03 01:00:00.000"),
            ),
            (
                &["2023-01-01", "+1.5 months"][..],
                Some("2023-02-16 00:00:00.000"),
            ),
            (
                &["2023-01-02 03:04", "-24:00"][..],
                Some("2023-01-01 03:04:00.000"),
            ),
            (
                &["2024-01-03", "weekday -0"][..],
                Some("2023-12-31 00:00:00.000"),
            ),
            (
                &["2024-01-03", "weekday 0"][..],
                Some("2024-01-07 00:00:00.000"),
            ),
            (
                &["-4713-11-20 12:00", "weekday 6"][..],
                Some("-4713-11-28 12:00:00.000"),
            ),
            (
                &["2024-02-03", "end of month"][..],
                Some("2024-02-29 23:59:59.999"),
            ),
            (
                &["2024-02-03 12:45", "start of year"][..],
                Some("2024-01-01 00:00:00.000"),
            ),
            (
                &["2024-02-03 12:45", "end of day"][..],
                Some("2024-02-03 23:59:59.999"),
            ),
            (&["2024-01-03", "weekday 6.5"][..], None),
            (&["2024-01-03", "start of week"][..], None),
            (&["2024-01-03", "+0000-12-00"][..], None),
            (&["2024-01-03", "+24:01"][..], None),
        ] {
            let mut args = args.to_vec();
            args.push("subsec");
            check("datetime", &args, expected);
        }
    }

    #[test]
    fn strftime_handles_iso_weeks_padding_precision_and_raw_bytes() {
        check(
            "strftime",
            &["%F %G-%g-%V %j %U %W %u %w", "2021-01-01"],
            Some("2021-01-01 2020-20-53 001 00 00 5 5"),
        );
        check(
            "strftime",
            &["%e %k %l %I %R %T %p %P %f %%", "2024-03-02 01:02:03.456"],
            Some(" 2  1  1 01 01:02 01:02:03 AM am 03.456 %"),
        );
        check(
            "strftime",
            &["%J %s %Y", "1970-01-01"],
            Some("2440587.5 0 1970"),
        );
        check(
            "strftime",
            &["%s", "1969-12-31 23:59:59.999", "subsec"],
            Some("-0.001"),
        );
        check("strftime", &["%Q", "2000-01-01"], None);
        check("strftime", &["incomplete %", "2000-01-01"], None);
        check("strftime", &["", "2000-01-01"], Some(""));
        assert_eq!(
            call("strftime", &[text(b"\xff%Y\0%Q"), text("2000-01-01")]),
            text(b"\xff2000")
        );
    }

    #[test]
    fn strftime_length_limit_reports_overflow_only_for_valid_formats() {
        let format = |pattern| {
            call_with_settings(
                "strftime",
                &[text(pattern), text("2024-01-02")],
                ScalarInvocation::default(),
                ValueSettings {
                    length_limit: 20,
                    ..ValueSettings::default()
                },
            )
        };
        assert_eq!(format("%F%T.").unwrap(), text("2024-01-0200:00:00."));
        assert_eq!(
            format("%F%F%F%F").unwrap_err(),
            DbError::new(ResultCode::TOOBIG, "string or blob too big")
        );
        assert_eq!(format("%F%F%F%F%Q").unwrap(), Value::Null);
    }

    #[test]
    fn timediff_is_a_reversible_calendar_modifier_in_both_directions() {
        for (target, base, expected) in [
            ("2023-02-15", "2023-03-15", "-0000-01-00 00:00:00.000"),
            ("2023-03-15", "2023-02-15", "+0000-01-00 00:00:00.000"),
            (
                "2000-01-01 00:00:00.999",
                "1999-12-31 23:59:59.998",
                "+0000-00-00 00:00:01.001",
            ),
            (
                "2024-02-28 07:30:25.123",
                "2023-01-31 12:30:25.120",
                "+0001-00-27 19:00:00.003",
            ),
            (
                "9999-12-31 00:00:00.000",
                "-4713-11-24 12:00:00.000",
                "+14712-01-06 12:00:00.000",
            ),
            (
                "-4713-11-24 12:00:00.000",
                "9999-12-31 00:00:00.000",
                "-14712-01-06 12:00:00.000",
            ),
        ] {
            let diff = call("timediff", &[text(target), text(base)]);
            assert_eq!(diff, text(expected), "{target} - {base}");
            let canonical = call("datetime", &[text(target), text("subsec")]);
            assert_eq!(
                call("datetime", &[text(base), diff, text("subsec")]),
                canonical
            );
        }
        assert_eq!(
            call(
                "timediff",
                &[Value::Integer(1_700_000_000), text("2023-01-01")]
            ),
            Value::Null
        );
    }

    #[test]
    fn clock_and_determinism_are_checked_only_when_the_date_uses_them() {
        let mut clock = || Some(UNIX_EPOCH_MS + 1229);
        for (name, args, expected) in [
            ("current_date", &[][..], "1970-01-01"),
            ("current_time", &[][..], "00:00:01"),
            ("current_timestamp", &[][..], "1970-01-01 00:00:01"),
            ("datetime", &[text("subsec")][..], "1970-01-01 00:00:01.229"),
            ("time", &[text("NoW")][..], "00:00:01"),
            ("strftime", &[text("%F")][..], "1970-01-01"),
        ] {
            let result = call_with(
                name,
                args,
                ScalarInvocation {
                    stmt_current_time: Some(&mut clock),
                    ..ScalarInvocation::default()
                },
            )
            .unwrap();
            assert_eq!(result, text(expected));
        }
        assert_eq!(call("current_date", &[]), Value::Null);

        for args in [
            &[][..],
            &[text("now")][..],
            &[text("subsec")][..],
            &[text("1970-01-01"), text("localtime")][..],
            &[text("1970-01-01 00:00Z"), text("utc")][..],
        ] {
            let result = call_with(
                "datetime",
                args,
                ScalarInvocation {
                    stmt_current_time: Some(&mut || panic!("restricted invocation read the clock")),
                    determinism: Some(DeterminismRequirement::GeneratedColumn),
                    ..ScalarInvocation::default()
                },
            );
            assert_eq!(
                result.unwrap_err(),
                DbError::new(
                    ResultCode::ERROR,
                    "non-deterministic use of datetime() in a generated column"
                )
            );
        }
        assert_eq!(
            call_with(
                "time",
                &[text("00:00Z"), text("subsec")],
                ScalarInvocation {
                    determinism: Some(DeterminismRequirement::Index),
                    ..ScalarInvocation::default()
                }
            )
            .unwrap(),
            text("00:00:00.000")
        );
    }

    #[test]
    fn localtime_maps_out_of_range_years_without_losing_milliseconds() {
        let mut date = DateTime::default();
        parse_yyyymmdd(b"1869-12-31 23:59:59.321Z", &mut date).unwrap();
        let mut mapped = DateTime::default();
        parse_yyyymmdd(b"2001-12-31 23:59:59Z", &mut mapped).unwrap();
        mapped.compute_jd();
        to_localtime(&mut date, |seconds| {
            assert_eq!(seconds, mapped.unixepoch());
            Ok(LocalTime {
                year: 2002,
                month: 1,
                day: 1,
                hour: 0,
                minute: 59,
                second: 59,
            })
        })
        .unwrap();
        assert_eq!(
            (date.year, date.month, date.day, date.hour, date.minute),
            (1870, 1, 1, 0, 59)
        );
        assert_eq!((date.second * 1000.0).round() as i32, 59_321);
    }

    fn one_hour_east(seconds: i64) -> LocalTime {
        let mut local = DateTime {
            jd: UNIX_EPOCH_MS + (seconds + 3600) * 1000,
            valid_jd: true,
            ..DateTime::default()
        };
        local.compute_ymd_hms();
        LocalTime {
            year: local.year,
            month: local.month as u8,
            day: local.day as u8,
            hour: local.hour as u8,
            minute: local.minute as u8,
            second: local.second as u8,
        }
    }

    #[test]
    fn utc_inverts_the_offset_and_keeps_subseconds() {
        let mut date = DateTime::default();
        parse_yyyymmdd(b"1970-01-02 01:00:00.321", &mut date).unwrap();
        date.subsec = true;
        to_utc(&mut date, |seconds| Ok(one_hour_east(seconds))).unwrap();
        assert_eq!(date.jd, UNIX_EPOCH_MS + DAY_MS + 321);
        assert!(date.subsec);
        to_utc(&mut date, |_| panic!("already UTC")).unwrap();
    }

    #[test]
    fn registered_timezone_modifiers_dispatch_the_localtime_fault_hook() {
        let _config = LOCALTIME_CONFIG_TEST.write().unwrap();
        let _restore = {
            let mut config = SQLITE3_CONFIG.write().unwrap();
            let previous =
                RestoreLocaltimeConfig(config.fail_localtime, config.alternate_localtime.take());
            config.fail_localtime = true;
            previous
        };
        let convert = |stamp, modifier| {
            call_with_settings(
                "datetime",
                &[text(stamp), text(modifier), text("subsec")],
                ScalarInvocation::default(),
                ValueSettings::default(),
            )
        };
        let utc = "1970-01-02 00:00:00.321";
        let local = "1970-01-02 01:00:00.321";
        let failing: LocaltimeHook =
            Arc::new(|_| Err(DbError::new(ResultCode::IOERR, "hook error")));
        for hook in [None, Some(failing)] {
            SQLITE3_CONFIG.write().unwrap().alternate_localtime = hook;
            for (stamp, modifier) in [(utc, "localtime"), (local, "utc")] {
                assert_eq!(
                    convert(stamp, modifier).unwrap_err(),
                    DbError::new(ResultCode::ERROR, "local time unavailable"),
                    "{modifier}"
                );
            }
        }
        SQLITE3_CONFIG.write().unwrap().alternate_localtime =
            Some(Arc::new(|seconds| Ok(one_hour_east(seconds))));
        assert_eq!(convert(utc, "localtime").unwrap(), text(local));
        assert_eq!(convert(local, "utc").unwrap(), text(utc));
    }

    #[test]
    fn registration_marks_only_the_argument_sensitive_functions_as_pure() {
        let mut builtins = FuncDefHash::default();
        sqlite3_register_date_time_functions(&mut builtins).unwrap();
        let date = builtins.overloads(b"date").next().unwrap();
        let current = builtins.overloads(b"current_date").next().unwrap();
        assert_eq!(
            date.flags & (SQLITE_FUNC_CONSTANT | SQLITE_FUNC_SLOCHNG),
            SQLITE_FUNC_CONSTANT | SQLITE_FUNC_SLOCHNG
        );
        assert_eq!(
            current.flags & (SQLITE_FUNC_CONSTANT | SQLITE_FUNC_SLOCHNG),
            SQLITE_FUNC_SLOCHNG
        );
        assert_eq!(builtins.overloads(b"timediff").next().unwrap().arity, 2);
    }
}

mod local_zone {
    use super::{
        days_of_month, localtime_unavailable, DateTime, DbResult, LocalTime, UNIX_EPOCH_MS,
    };
    use std::env;
    use std::ffi::OsStr;
    use std::fs;
    use std::io::Read;
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;

    const DAY_SECONDS: i64 = 86_400;
    const TZIF_HEADER_LEN: usize = 44;
    const MAX_TZIF_TYPES: usize = 256;
    const DARWIN_MAX_TRANSITIONS: usize = 1200;
    const DARWIN_MAX_ABBREVIATION_BYTES: usize = 50;
    const DARWIN_ZONE_DIR: &str = "/var/db/timezone/zoneinfo";
    const GREGORIAN_CYCLE_SECONDS: i128 = 146_097 * DAY_SECONDS as i128;
    // Darwin's LP64 tzload buffer holds two headers, two zone states and
    // four extra bytes for each of its 1200 transition slots.
    #[cfg(target_os = "macos")]
    const MAX_TZIF_BYTES: usize = 41_448;
    #[cfg(not(target_os = "macos"))]
    const MAX_TZIF_BYTES: usize = 64 * 1024;
    const POSIX_OFFSET_HOURS: i32 = if cfg!(target_os = "macos") { 167 } else { 24 };

    fn calendar_seconds(year: i32, month: i32, day: i32) -> i64 {
        let mut date = DateTime {
            year,
            month,
            day,
            valid_ymd: true,
            ..DateTime::default()
        };
        date.compute_jd();
        date.unixepoch()
    }

    fn from_seconds(seconds: i64) -> Option<DateTime> {
        let mut date = DateTime {
            jd: UNIX_EPOCH_MS.checked_add(seconds.checked_mul(1000)?)?,
            valid_jd: true,
            ..DateTime::default()
        };
        date.compute_ymd_hms();
        (!date.is_error).then_some(date)
    }

    #[derive(Clone, Copy, Default)]
    struct ZoneOffset {
        east: i32,
        leap_correction: i32,
        leap_hits: u8,
    }

    impl ZoneOffset {
        fn localtime(self, seconds: i64) -> Option<LocalTime> {
            let civil = from_seconds(
                seconds.checked_add(i64::from(self.east) - i64::from(self.leap_correction))?,
            )?;
            Some(LocalTime {
                year: civil.year,
                month: civil.month as u8,
                day: civil.day as u8,
                hour: civil.hour as u8,
                minute: civil.minute as u8,
                second: civil.second as u8 + self.leap_hits,
            })
        }
    }

    fn open_tzif(path: &Path) -> Option<fs::File> {
        if !fs::metadata(path).ok()?.is_file() {
            return None;
        }
        let mut options = fs::OpenOptions::new();
        options.read(true);
        #[cfg(target_os = "macos")]
        {
            use std::os::unix::fs::OpenOptionsExt;
            const O_NONBLOCK: i32 = 0x0004;
            // A regular file may have been replaced by a FIFO since the first stat.
            options.custom_flags(O_NONBLOCK);
        }
        let file = options.open(path).ok()?;
        if !file.metadata().ok()?.is_file() {
            return None;
        }
        Some(file)
    }

    fn read_tzif(
        path: &Path,
        seconds: i64,
        retarget: Option<(i32, i32)>,
    ) -> DbResult<Option<ZoneOffset>> {
        let Some(file) = open_tzif(path) else {
            return Ok(None);
        };
        read_zone_offset_with(file, seconds, retarget, || {
            load_posixrules(Path::new(DARWIN_ZONE_DIR))
        })
    }

    fn load_posixrules(zone_dir: &Path) -> Option<TzifData> {
        TzifData::read(open_tzif(&zone_dir.join("posixrules"))?, false)
    }

    pub(super) fn localtime(seconds: i64) -> DbResult<LocalTime> {
        localtime_with_env(
            seconds,
            env::var_os("TZ").as_deref(),
            env::var_os("TZDIR").as_deref(),
            |path, seconds| read_tzif(path, seconds, None),
        )
    }

    fn localtime_with_env(
        seconds: i64,
        zone: Option<&OsStr>,
        tzdir: Option<&OsStr>,
        load_zone: impl FnOnce(&Path, i64) -> DbResult<Option<ZoneOffset>>,
    ) -> DbResult<LocalTime> {
        let zone_dir = if cfg!(target_os = "macos") {
            Path::new(DARWIN_ZONE_DIR)
        } else {
            tzdir
                .filter(|path| !path.is_empty())
                .map_or(Path::new("/usr/share/zoneinfo"), Path::new)
        };
        // As with localtime(), an unavailable zone file is not itself a
        // conversion failure: try a POSIX rule and then use GMT.
        let offset = match zone {
            None => load_zone(Path::new("/etc/localtime"), seconds)?.unwrap_or_default(),
            Some(zone) => {
                let name = zone.as_bytes();
                if name.is_empty() {
                    ZoneOffset::default()
                } else {
                    let file_only = name.strip_prefix(b":");
                    let path = zone_dir.join(OsStr::from_bytes(file_only.unwrap_or(name)));
                    if let Some(offset) = load_zone(&path, seconds)? {
                        offset
                    } else if cfg!(target_os = "macos") && file_only.is_some() {
                        ZoneOffset::default()
                    } else if let Some(zone) = PosixZone::parse(name) {
                        zone.at(seconds, zone_dir)
                            .ok_or_else(localtime_unavailable)?
                    } else {
                        ZoneOffset::default()
                    }
                }
            }
        };
        offset.localtime(seconds).ok_or_else(localtime_unavailable)
    }

    struct TzifHeader {
        version: u8,
        width: usize,
        lengths: [usize; 7],
        block_len: usize,
    }

    impl TzifHeader {
        fn read(input: &mut impl Read, width: usize, budget: &mut usize) -> Option<Self> {
            *budget = budget.checked_sub(TZIF_HEADER_LEN)?;
            let mut header = [0; TZIF_HEADER_LEN];
            input.read_exact(&mut header).ok()?;
            let version = header[4];
            if &header[..4] != b"TZif" || !matches!(version, 0 | b'2'..=b'4') {
                return None;
            }
            let mut counts = &header[20..];
            let mut count =
                || Some(u32::from_be_bytes(take(&mut counts, 4)?.try_into().ok()?) as usize);
            let (utc, standard, leaps, times, types, chars) =
                (count()?, count()?, count()?, count()?, count()?, count()?);
            if !(1..=MAX_TZIF_TYPES).contains(&types)
                || (utc != 0 && utc != types)
                || (standard != 0 && standard != types)
                || (cfg!(target_os = "macos")
                    && (leaps > 50
                        || times > DARWIN_MAX_TRANSITIONS
                        || chars > DARWIN_MAX_ABBREVIATION_BYTES))
            {
                return None;
            }
            let lengths = [
                times.checked_mul(width)?,
                times,
                types * 6,
                chars,
                leaps.checked_mul(width + 4)?,
                standard,
                utc,
            ];
            let block_len = lengths.into_iter().try_fold(0usize, usize::checked_add)?;
            *budget = budget.checked_sub(block_len)?;
            Some(Self {
                version,
                width,
                lengths,
                block_len,
            })
        }

        fn read_data(&self, input: &mut impl Read, data: &mut Vec<u8>) -> Option<()> {
            data.try_reserve_exact(self.block_len.saturating_sub(data.len()))
                .ok()?;
            data.resize(self.block_len, 0);
            input.read_exact(data).ok()
        }
    }

    struct TzifData {
        header: TzifHeader,
        bytes: Vec<u8>,
        footer: Vec<u8>,
    }

    impl TzifData {
        fn read(mut input: impl Read, extend: bool) -> Option<Self> {
            let mut budget = MAX_TZIF_BYTES;
            let mut header = TzifHeader::read(&mut input, 4, &mut budget)?;
            let mut data = Vec::new();
            header.read_data(&mut input, &mut data)?;
            if header.version != 0 {
                if cfg!(target_os = "macos") {
                    Tzif::block(&data, &header)?;
                }
                let extended = TzifHeader::read(&mut input, 8, &mut budget)?;
                if header.version != extended.version {
                    return None;
                }
                extended.read_data(&mut input, &mut data)?;
                header = extended;
            }
            let mut footer = Vec::new();
            if header.version != 0 && extend {
                // Darwin tests the last byte of its read, not the last byte of the file.
                let lookahead = usize::from(!cfg!(target_os = "macos"));
                input
                    .take((budget + lookahead) as u64)
                    .read_to_end(&mut footer)
                    .ok()?;
                if footer.len() > budget {
                    footer.clear();
                }
            }
            Some(Self {
                header,
                bytes: data,
                footer,
            })
        }

        fn zone(&self) -> Option<Tzif<'_>> {
            let mut zone = Tzif::block(&self.bytes, &self.header)?;
            zone.future = self
                .footer
                .strip_prefix(b"\n")
                .and_then(|rule| rule.strip_suffix(b"\n"))
                .and_then(|rule| {
                    PosixZone::parse_footer(rule, zone.types.len() / 6, zone.chars.len())
                });
            Some(zone)
        }
    }

    #[cfg(test)]
    fn read_zone_offset(
        input: impl Read,
        seconds: i64,
        retarget: Option<(i32, i32)>,
    ) -> Option<ZoneOffset> {
        read_zone_offset_with(input, seconds, retarget, || {
            load_posixrules(Path::new(DARWIN_ZONE_DIR))
        })
        .unwrap()
    }

    fn read_zone_offset_with(
        input: impl Read,
        seconds: i64,
        retarget: Option<(i32, i32)>,
        load_default: impl FnOnce() -> Option<TzifData>,
    ) -> DbResult<Option<ZoneOffset>> {
        // Darwin reads the POSIX default rule file without extending its table.
        let Some(data) = TzifData::read(input, !(cfg!(target_os = "macos") && retarget.is_some()))
        else {
            return Ok(None);
        };
        let Some(zone) = data.zone() else {
            return Ok(None);
        };
        if cfg!(target_os = "macos") {
            let lookup = || {
                if let Some((standard, daylight)) = retarget {
                    let mut table = zone.darwin_table(zone.indices.len())?;
                    let repeats = darwin_repeats(&table);
                    retarget_darwin(
                        &mut table,
                        offset_type(standard, false),
                        offset_type(daylight, true),
                    )?;
                    return darwin_lookup(seconds, &table, repeats, standard, Some(&zone));
                }
                let defaults = zone.future.and_then(|_| load_default());
                zone.darwin_at(seconds, defaults.as_ref().and_then(TzifData::zone).as_ref())
            };
            return lookup().map(Some).ok_or_else(localtime_unavailable);
        }
        Ok(zone
            .east_at(seconds, retarget)
            .and_then(|east| zone.offset(seconds, east)))
    }

    fn take<'a>(input: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
        let (part, rest) = input.split_at_checked(n)?;
        *input = rest;
        Some(part)
    }

    fn signed(bytes: &[u8]) -> Option<i64> {
        match bytes.len() {
            4 => Some(i64::from(i32::from_be_bytes(bytes.try_into().ok()?))),
            8 => Some(i64::from_be_bytes(bytes.try_into().ok()?)),
            _ => None,
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    struct TimeType<'a> {
        east: i32,
        dst: bool,
        standard_transition: bool,
        utc_transition: bool,
        abbreviation: &'a [u8],
    }

    fn offset_type(east: i32, dst: bool) -> TimeType<'static> {
        TimeType {
            east,
            dst,
            standard_transition: false,
            utc_transition: false,
            abbreviation: b"",
        }
    }

    type Transition<'a> = (i64, TimeType<'a>);

    #[derive(Default)]
    struct Repeats {
        back: bool,
        ahead: bool,
    }

    fn darwin_repeats(table: &[Transition<'_>]) -> Repeats {
        let (Some(&(first, initial)), Some(&(last, final_type))) = (table.first(), table.last())
        else {
            return Repeats::default();
        };
        Repeats {
            back: table.iter().any(|&(time, ty)| {
                ty == initial && i128::from(time) - i128::from(first) == GREGORIAN_CYCLE_SECONDS
            }),
            ahead: table.iter().rev().any(|&(time, ty)| {
                ty == final_type && i128::from(last) - i128::from(time) == GREGORIAN_CYCLE_SECONDS
            }),
        }
    }

    fn retarget_darwin<'a>(
        table: &mut [Transition<'a>],
        standard: TimeType<'a>,
        daylight: TimeType<'a>,
    ) -> Option<()> {
        let mut source_standard = table
            .iter()
            .find(|(_, ty)| !ty.dst)
            .map_or(0, |(_, ty)| ty.east);
        for (time, source) in table {
            // Darwin always adjusts non-UTC transitions in standard time.
            if !source.utc_transition {
                *time = time.checked_add(i64::from(source_standard) - i64::from(standard.east))?;
            }
            if source.dst {
                *source = daylight;
            } else {
                source_standard = source.east;
                *source = standard;
            }
        }
        Some(())
    }

    fn darwin_lookup(
        mut seconds: i64,
        table: &[Transition<'_>],
        repeats: Repeats,
        initial_east: i32,
        leaps: Option<&Tzif<'_>>,
    ) -> Option<ZoneOffset> {
        let mut east = initial_east;
        if let (Some(&(first, _)), Some(&(last, _))) = (table.first(), table.last()) {
            let t = i128::from(seconds);
            let gap = if repeats.back && seconds < first {
                i128::from(first) - t
            } else if repeats.ahead && seconds > last {
                i128::from(last) - t
            } else {
                0
            };
            if gap != 0 {
                let cycles = (gap.abs() - 1) / GREGORIAN_CYCLE_SECONDS + 1;
                seconds =
                    i64::try_from(t + gap.signum() * cycles * GREGORIAN_CYCLE_SECONDS).ok()?;
                if seconds < first || seconds > last {
                    return None;
                }
            }
            if seconds >= first {
                // Retargeted or year-boundary rules can leave the table out of
                // order. Use Darwin's search bounds rather than sorting it.
                let (mut lo, mut hi) = (1, table.len());
                while lo < hi {
                    let mid = lo + (hi - lo) / 2;
                    if seconds < table[mid].0 {
                        hi = mid;
                    } else {
                        lo = mid + 1;
                    }
                }
                east = table[lo - 1].1.east;
            }
        }
        match leaps {
            Some(zone) => zone.darwin_offset(seconds, east),
            None => Some(ZoneOffset {
                east,
                ..ZoneOffset::default()
            }),
        }
    }

    // Both TZif data blocks have the same layout, but different timestamp widths.
    #[derive(Clone, Copy)]
    struct Tzif<'a> {
        times: &'a [u8],
        indices: &'a [u8],
        types: &'a [u8],
        chars: &'a [u8],
        leaps: &'a [u8],
        standard: &'a [u8],
        utc: &'a [u8],
        width: usize,
        future: Option<PosixZone<'a>>,
    }

    impl<'a> Tzif<'a> {
        fn block(mut data: &'a [u8], header: &TzifHeader) -> Option<Self> {
            let [times, indices, types, chars, leaps, standard, utc] = header.lengths;
            let times = take(&mut data, times)?;
            let indices = take(&mut data, indices)?;
            let types = take(&mut data, types)?;
            let abbreviations = take(&mut data, chars)?;
            let leaps = take(&mut data, leaps)?;
            let standard = take(&mut data, standard)?;
            let utc = take(&mut data, utc)?;
            let records = types.as_chunks::<6>().0;
            // Darwin adds a NUL after the abbreviation table, allowing an index equal to chars.
            if cfg!(target_os = "macos")
                && (indices
                    .iter()
                    .any(|&index| usize::from(index) >= records.len())
                    || records
                        .iter()
                        .any(|ty| ty[4] > 1 || usize::from(ty[5]) > chars)
                    || standard.iter().chain(utc).any(|&flag| flag > 1))
            {
                return None;
            }
            let (times, indices) = if cfg!(target_os = "macos") {
                // Darwin validates all records, then keeps only the nondecreasing prefix.
                let mut previous = i64::MIN;
                let mut count = 0;
                for instant in times.chunks_exact(header.width) {
                    let instant = signed(instant)?;
                    if instant < previous {
                        break;
                    }
                    previous = instant;
                    count += 1;
                }
                (&times[..count * header.width], &indices[..count])
            } else {
                (times, indices)
            };
            Some(Self {
                times,
                indices,
                types,
                chars: abbreviations,
                leaps,
                standard,
                utc,
                width: header.width,
                future: None,
            })
        }

        fn time_type(&self, n: usize) -> Option<TimeType<'a>> {
            let record = self.types.get(n * 6..n * 6 + 6)?;
            Some(TimeType {
                east: signed(&record[..4])? as i32,
                dst: *record.get(4)? != 0,
                standard_transition: self.standard.get(n) == Some(&1),
                utc_transition: self.utc.get(n) == Some(&1),
                abbreviation: self
                    .chars
                    .get(usize::from(record[5])..)
                    .and_then(|name| name.split(|&b| b == 0).next())
                    .unwrap_or_default(),
            })
        }

        fn initial_type(&self) -> Option<TimeType<'a>> {
            let first = self.time_type(0)?;
            if !self.indices.contains(&0) {
                return Some(first);
            }
            let at_first = usize::from(*self.indices.first()?);
            if self.time_type(at_first)?.dst {
                for n in (0..at_first).rev() {
                    let ty = self.time_type(n)?;
                    if !ty.dst {
                        return Some(ty);
                    }
                }
            }
            (0..self.types.len() / 6)
                .filter_map(|n| self.time_type(n))
                .find(|ty| !ty.dst)
                .or(Some(first))
        }

        fn leap_records(&self) -> impl DoubleEndedIterator<Item = Option<(i64, i32)>> + '_ {
            self.leaps.chunks_exact(self.width + 4).map(|leap| {
                let (instant, correction) = leap.split_at(self.width);
                Some((
                    signed(instant)?,
                    i32::from_be_bytes(correction.try_into().ok()?),
                ))
            })
        }

        fn offset(&self, seconds: i64, east: i32) -> Option<ZoneOffset> {
            let mut result = ZoneOffset {
                east,
                ..ZoneOffset::default()
            };
            let mut previous = 0;
            for leap in self.leap_records() {
                let (instant, correction) = leap?;
                if seconds < instant {
                    break;
                }
                result.leap_correction = correction;
                result.leap_hits = u8::from(seconds == instant && correction > previous);
                previous = correction;
            }
            Some(result)
        }

        fn darwin_offset(&self, seconds: i64, east: i32) -> Option<ZoneOffset> {
            let mut result = ZoneOffset {
                east,
                ..ZoneOffset::default()
            };
            let mut leaps = self.leap_records().rev().peekable();
            while let Some(leap) = leaps.next() {
                let (instant, correction) = leap?;
                if seconds < instant {
                    continue;
                }
                result.leap_correction = correction;
                if seconds == instant {
                    let (_, previous_correction) = leaps.peek().copied().unwrap_or(Some((0, 0)))?;
                    if correction > previous_correction {
                        result.leap_hits = 1;
                        let mut later = (instant, correction);
                        for previous in leaps {
                            let previous = previous?;
                            if previous.0.checked_add(1) != Some(later.0)
                                || previous.1.checked_add(1) != Some(later.1)
                            {
                                break;
                            }
                            result.leap_hits += 1;
                            later = previous;
                        }
                    }
                }
                break;
            }
            Some(result)
        }

        fn darwin_table(&self, capacity: usize) -> Option<Vec<Transition<'a>>> {
            let mut table = Vec::new();
            table.try_reserve_exact(capacity).ok()?;
            for (time, &index) in self.times.chunks_exact(self.width).zip(self.indices) {
                table.push((signed(time)?, self.time_type(usize::from(index))?));
            }
            Some(table)
        }

        fn darwin_at(&self, seconds: i64, defaults: Option<&Tzif<'a>>) -> Option<ZoneOffset> {
            let capacity = self
                .future
                .map_or(self.indices.len(), |_| DARWIN_MAX_TRANSITIONS);
            let mut abbreviations = [0; DARWIN_MAX_ABBREVIATION_BYTES];
            let mut explicit = *self;
            if let Some(zone) = self.future {
                // The footer starts at the old sentinel, which may be referenced
                // by an explicit type or terminate one of its abbreviations.
                let chars = self.chars.len();
                let std_end = chars + zone.standard_name.len();
                let dst_start = std_end + 1;
                let dst_end = dst_start + zone.daylight_name.len();
                abbreviations[..chars].copy_from_slice(self.chars);
                abbreviations[chars..std_end].copy_from_slice(zone.standard_name);
                abbreviations[dst_start..dst_end].copy_from_slice(zone.daylight_name);
                explicit.chars = &abbreviations;
            }
            let mut table = explicit.darwin_table(capacity)?;
            if let Some(zone) = self.future {
                let cutoff = table.last().map(|&(time, _)| time);
                let (future, _) = zone.darwin_table(defaults)?;
                table.extend(
                    future
                        .into_iter()
                        .skip_while(|&(time, _)| cutoff.is_some_and(|cutoff| time <= cutoff))
                        .take(capacity - table.len()),
                );
            }
            let initial_east = (0..self.types.len() / 6)
                .filter_map(|index| self.time_type(index))
                .find(|ty| !ty.dst)
                .map(|ty| ty.east)
                .or(self.future.map(|zone| zone.standard))
                .unwrap_or(self.time_type(0)?.east);
            darwin_lookup(
                seconds,
                &table,
                darwin_repeats(&table),
                initial_east,
                Some(self),
            )
        }

        fn east_at(&self, seconds: i64, retarget: Option<(i32, i32)>) -> Option<i32> {
            let mut ty = self.initial_type()?;
            let mut standard_east = if ty.dst {
                (0..self.types.len() / 6)
                    .filter_map(|n| self.time_type(n))
                    .find(|ty| !ty.dst)
                    .map_or(ty.east, |ty| ty.east)
            } else {
                ty.east
            };
            let mut past_last = true;
            for (instant, &index) in self.times.chunks_exact(self.width).zip(self.indices) {
                let mut instant = signed(instant)?;
                let next = self.time_type(usize::from(index))?;
                if let Some((std, dst)) = retarget {
                    if !next.utc_transition {
                        let (source, target) = if ty.dst && !next.standard_transition {
                            (ty.east, dst)
                        } else {
                            (standard_east, std)
                        };
                        instant = instant.checked_add(i64::from(source) - i64::from(target))?;
                    }
                }
                if seconds < instant {
                    past_last = false;
                    break;
                }
                past_last = seconds > instant;
                ty = next;
                if !ty.dst {
                    standard_east = ty.east;
                }
            }
            let explicit_east = if let Some((std, dst)) = retarget {
                if ty.dst {
                    dst
                } else {
                    std
                }
            } else {
                ty.east
            };
            if let Some(zone) = self.future.filter(|_| past_last) {
                zone.east_at(seconds, retarget)
            } else {
                Some(explicit_east)
            }
        }
    }

    #[derive(Clone, Copy)]
    enum RuleDay {
        JulianNoLeap(i32),
        Julian(i32),
        MonthWeekday(i32, i32, i32),
    }

    #[derive(Clone, Copy)]
    enum RuleBasis {
        Wall,
        Standard,
        Utc,
    }

    #[derive(Clone, Copy)]
    struct Rule {
        day: RuleDay,
        seconds: i32,
        basis: RuleBasis,
    }

    impl Rule {
        fn utc_seconds(self, year: i32, standard: i32, wall: i32) -> i64 {
            let day = match self.day {
                RuleDay::JulianNoLeap(day) => {
                    calendar_seconds(year, 1, 1)
                        + i64::from(day - 1 + i32::from(day >= 60 && days_of_month(year, 2) == 29))
                            * DAY_SECONDS
                }
                RuleDay::Julian(day) => calendar_seconds(year, 1, 1) + i64::from(day) * DAY_SECONDS,
                RuleDay::MonthWeekday(month, week, weekday) => {
                    let first = calendar_seconds(year, month, 1);
                    let first_weekday = ((first / DAY_SECONDS + 4).rem_euclid(7)) as i32;
                    let mut day = (weekday - first_weekday).rem_euclid(7) + (week - 1) * 7;
                    if day >= days_of_month(year, month) {
                        day -= 7;
                    }
                    first + i64::from(day) * DAY_SECONDS
                }
            };
            let east = match self.basis {
                RuleBasis::Wall => wall,
                RuleBasis::Standard => standard,
                RuleBasis::Utc => 0,
            };
            day + i64::from(self.seconds) - i64::from(east)
        }

        fn parse(input: &mut &[u8]) -> Option<Self> {
            let day = match input.first()? {
                b'J' => {
                    *input = &input[1..];
                    RuleDay::JulianNoLeap(number(input, 1, 365)?)
                }
                b'M' => {
                    *input = &input[1..];
                    let month = number(input, 1, 12)?;
                    *input = input.strip_prefix(b".")?;
                    let week = number(input, 1, 5)?;
                    *input = input.strip_prefix(b".")?;
                    RuleDay::MonthWeekday(month, week, number(input, 0, 6)?)
                }
                _ => RuleDay::Julian(number(input, 0, 365)?),
            };
            let mut seconds = 7200;
            let mut basis = RuleBasis::Wall;
            if let Some(rest) = input.strip_prefix(b"/") {
                *input = rest;
                if cfg!(target_os = "macos") {
                    // Darwin only accepts unsigned wall-clock transition times.
                    seconds = clock_unsigned(input, 167)?;
                } else {
                    seconds = clock(input, 167)?;
                    if let Some(kind) = match input.first() {
                        Some(b's') => Some(RuleBasis::Standard),
                        Some(b'u' | b'g' | b'z') => Some(RuleBasis::Utc),
                        Some(b'w') => Some(RuleBasis::Wall),
                        _ => None,
                    } {
                        basis = kind;
                        *input = &input[1..];
                    }
                }
            }
            Some(Self {
                day,
                seconds,
                basis,
            })
        }
    }

    fn number(input: &mut &[u8], min: i32, max: i32) -> Option<i32> {
        let mut n = 0;
        let mut any = false;
        while let Some((&digit, rest)) = input.split_first() {
            if !digit.is_ascii_digit() {
                break;
            }
            n = n * 10 + i32::from(digit - b'0');
            if n > max {
                return None;
            }
            any = true;
            *input = rest;
        }
        (any && n >= min).then_some(n)
    }

    fn clock(input: &mut &[u8], max_hour: i32) -> Option<i32> {
        let sign = match input.first() {
            Some(b'-') => {
                *input = &input[1..];
                -1
            }
            Some(b'+') => {
                *input = &input[1..];
                1
            }
            _ => 1,
        };
        Some(sign * clock_unsigned(input, max_hour)?)
    }

    fn clock_unsigned(input: &mut &[u8], max_hour: i32) -> Option<i32> {
        let mut seconds = number(input, 0, max_hour)? * 3600;
        if let Some(rest) = input.strip_prefix(b":") {
            *input = rest;
            seconds += number(input, 0, 59)? * 60;
            if let Some(rest) = input.strip_prefix(b":") {
                *input = rest;
                seconds += number(input, 0, 60)?;
            }
        }
        Some(seconds)
    }

    fn abbreviation<'a>(input: &mut &'a [u8]) -> Option<&'a [u8]> {
        if let Some(quoted) = input.strip_prefix(b"<") {
            let end = quoted.iter().position(|&b| b == b'>')?;
            if !cfg!(target_os = "macos")
                && (end < 3
                    || !quoted[..end]
                        .iter()
                        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-')))
            {
                return None;
            }
            *input = &quoted[end + 1..];
            Some(&quoted[..end])
        } else {
            let n = if cfg!(target_os = "macos") {
                input
                    .iter()
                    .take_while(|&&b| !b.is_ascii_digit() && !matches!(b, b'+' | b'-' | b','))
                    .count()
            } else {
                input.iter().take_while(|b| b.is_ascii_alphabetic()).count()
            };
            if !cfg!(target_os = "macos") && n < 3 {
                return None;
            }
            let (name, rest) = input.split_at(n);
            *input = rest;
            Some(name)
        }
    }

    #[derive(Clone, Copy)]
    struct PosixZone<'a> {
        standard: i32,
        daylight: Option<i32>,
        standard_name: &'a [u8],
        daylight_name: &'a [u8],
        rules: Option<(Rule, Rule)>,
    }

    impl<'a> PosixZone<'a> {
        fn parse_footer(input: &'a [u8], types: usize, chars: usize) -> Option<Self> {
            let zone = Self::parse(input)?;
            let abbreviation_bytes = zone.standard_name.len()
                + 1
                + if zone.daylight_name.is_empty() {
                    0
                } else {
                    zone.daylight_name.len() + 1
                };
            // Darwin merges only standard/daylight pairs whose names fit, including NULs.
            (!cfg!(target_os = "macos")
                || (zone.daylight.is_some()
                    && types + 2 <= MAX_TZIF_TYPES
                    && chars + abbreviation_bytes <= DARWIN_MAX_ABBREVIATION_BYTES))
                .then_some(zone)
        }

        fn parse(mut input: &'a [u8]) -> Option<Self> {
            if cfg!(target_os = "macos") {
                input = input.split(|&b| b == 0).next()?;
            }
            let standard_name = abbreviation(&mut input)?;
            let standard = -clock(&mut input, POSIX_OFFSET_HOURS)?;
            if input.is_empty() {
                return Some(Self {
                    standard,
                    daylight: None,
                    standard_name,
                    daylight_name: b"",
                    rules: None,
                });
            }
            let daylight_name = abbreviation(&mut input)?;
            let daylight = if input.is_empty() || matches!(input[0], b',' | b';') {
                standard + 3600
            } else {
                -clock(&mut input, POSIX_OFFSET_HOURS)?
            };
            let rules = if input.is_empty() {
                None
            } else {
                let [b',' | b';', rest @ ..] = input else {
                    return None;
                };
                input = rest;
                let start = Rule::parse(&mut input)?;
                input = input.strip_prefix(b",")?;
                let end = Rule::parse(&mut input)?;
                Some((start, end))
            };
            input.is_empty().then_some(Self {
                standard,
                daylight: Some(daylight),
                standard_name,
                daylight_name,
                rules,
            })
        }

        fn at(self, seconds: i64, zone_dir: &Path) -> Option<ZoneOffset> {
            if cfg!(target_os = "macos") {
                let defaults = load_posixrules(zone_dir);
                return self
                    .darwin_at(seconds, defaults.as_ref().and_then(TzifData::zone).as_ref());
            }
            if let Some(dst) = self.daylight.filter(|_| self.rules.is_none()) {
                if let Some(offset) = read_tzif(
                    &zone_dir.join("posixrules"),
                    seconds,
                    Some((self.standard, dst)),
                )
                .ok()?
                {
                    return Some(offset);
                }
            }
            Some(ZoneOffset {
                east: self.east_at(seconds, None)?,
                ..ZoneOffset::default()
            })
        }

        fn darwin_at(self, seconds: i64, defaults: Option<&Tzif<'a>>) -> Option<ZoneOffset> {
            let (table, repeats) = self.darwin_table(defaults)?;
            darwin_lookup(seconds, &table, repeats, self.standard, defaults)
        }

        fn darwin_table(
            self,
            defaults: Option<&Tzif<'a>>,
        ) -> Option<(Vec<Transition<'a>>, Repeats)> {
            let Some(daylight) = self.daylight else {
                return Some((Vec::new(), Repeats::default()));
            };
            let mut table = if let Some(defaults) = defaults {
                defaults.darwin_table(defaults.indices.len())?
            } else {
                Vec::new()
            };
            let repeats = darwin_repeats(&table);
            let use_defaults = self.rules.is_none() && defaults.is_some();
            let make_type = |index, east, dst, abbreviation| TimeType {
                east,
                dst,
                abbreviation,
                ..defaults
                    .and_then(|zone| zone.time_type(index))
                    .unwrap_or_else(|| offset_type(east, dst))
            };
            let std = make_type(
                usize::from(!use_defaults),
                self.standard,
                false,
                self.standard_name,
            );
            let dst = make_type(
                usize::from(use_defaults),
                daylight,
                true,
                self.daylight_name,
            );
            if use_defaults {
                retarget_darwin(&mut table, std, dst)?;
            } else {
                table.clear();
                table.try_reserve_exact(DARWIN_MAX_TRANSITIONS).ok()?;
                table.extend(self.darwin_transitions(std, dst));
            }
            Some((table, repeats))
        }

        fn transition_rules(self) -> (Rule, Rule) {
            let (start_day, end_day) = if cfg!(target_os = "macos") {
                (
                    RuleDay::MonthWeekday(4, 1, 0),
                    RuleDay::MonthWeekday(10, 5, 0),
                )
            } else {
                (
                    RuleDay::MonthWeekday(3, 2, 0),
                    RuleDay::MonthWeekday(11, 1, 0),
                )
            };
            self.rules.unwrap_or((
                Rule {
                    day: start_day,
                    seconds: 7200,
                    basis: RuleBasis::Wall,
                },
                Rule {
                    day: end_day,
                    seconds: 7200,
                    basis: RuleBasis::Wall,
                },
            ))
        }

        fn darwin_transitions(
            self,
            standard: TimeType<'a>,
            daylight: TimeType<'a>,
        ) -> impl Iterator<Item = Transition<'a>> {
            let (start, end) = self.transition_rules();
            (1970..1970 + DARWIN_MAX_TRANSITIONS as i32 / 2).flat_map(move |year| {
                let start = start.utc_seconds(year, standard.east, standard.east);
                let end = end.utc_seconds(year, standard.east, daylight.east);
                if end < start {
                    [(end, standard), (start, daylight)]
                } else {
                    [(start, daylight), (end, standard)]
                }
            })
        }

        fn east_at(self, seconds: i64, retarget: Option<(i32, i32)>) -> Option<i32> {
            let (standard, daylight) =
                retarget.unwrap_or((self.standard, self.daylight.unwrap_or(self.standard)));
            if self.daylight.is_none() {
                return Some(standard);
            }
            let (start, end) = self.transition_rules();
            let year = from_seconds(seconds)?.year;
            let mut most_recent = i64::MIN;
            let mut east = standard;
            for year in year - 1..=year + 1 {
                for (instant, offset) in [
                    (end.utc_seconds(year, standard, daylight), standard),
                    (start.utc_seconds(year, standard, standard), daylight),
                ] {
                    if instant >= most_recent && instant <= seconds {
                        most_recent = instant;
                        east = offset;
                    }
                }
            }
            Some(east)
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::io::Write;

        #[cfg(target_os = "macos")]
        fn not_a_zone_directory() -> std::path::PathBuf {
            Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml")
        }

        #[test]
        fn posix_rules_cover_transition_instants_and_southern_seasons() {
            let eastern = PosixZone::parse(b"EST5EDT,M3.2.0/2,M11.1.0/2").unwrap();
            let march = calendar_seconds(2024, 3, 10) + 7 * 3600;
            let november = calendar_seconds(2024, 11, 3) + 6 * 3600;
            assert_eq!(eastern.east_at(march - 1, None), Some(-18_000));
            assert_eq!(eastern.east_at(march, None), Some(-14_400));
            assert_eq!(eastern.east_at(november - 1, None), Some(-14_400));
            assert_eq!(eastern.east_at(november, None), Some(-18_000));
            let sydney = PosixZone::parse(b"AEST-10AEDT,M10.1.0,M4.1.0/3").unwrap();
            assert_eq!(
                sydney.east_at(calendar_seconds(2024, 1, 5), None),
                Some(39_600)
            );
            assert_eq!(
                sydney.east_at(calendar_seconds(2024, 7, 5), None),
                Some(36_000)
            );
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_uses_april_and_october_when_posixrules_is_unavailable() {
            let zone = PosixZone::parse(b"XST5XDT").unwrap();
            let not_a_directory = not_a_zone_directory();
            for (month, day, east) in [(3, 20, -18_000), (4, 8, -14_400), (10, 28, -18_000)] {
                let seconds = calendar_seconds(2024, month, day);
                assert_eq!(zone.at(seconds, &not_a_directory).unwrap().east, east);
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_accepts_posix_standard_and_daylight_offsets_above_24_hours() {
            let seconds = calendar_seconds(2024, 1, 15) + 12 * 3600;
            let local =
                localtime_with_env(seconds, Some(OsStr::new("XST25")), None, |_, _| Ok(None))
                    .unwrap();
            assert_eq!(
                (local.year, local.month, local.day, local.hour),
                (2024, 1, 14, 11)
            );

            let zone = PosixZone::parse(b"XST25XDT26,M4.1.0,M10.5.0").unwrap();
            assert_eq!(
                zone.east_at(calendar_seconds(2024, 7, 15), None),
                Some(-26 * 3600)
            );
            assert!(PosixZone::parse(b"XST167").is_some());
            assert!(PosixZone::parse(b"XST168").is_none());
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_named_zones_are_not_overridden_by_tzdir() {
            let seconds = calendar_seconds(2024, 1, 15) + 12 * 3600;
            let mut ny = tzif_header(0, [0, 0, 0, 0, 1, 4]);
            ny.extend_from_slice(&(-18_000i32).to_be_bytes());
            ny.extend_from_slice(b"\0\0EST\0");
            let local = localtime_with_env(
                seconds,
                Some(OsStr::new("America/New_York")),
                Some(not_a_zone_directory().as_os_str()),
                |path, seconds| {
                    assert_eq!(
                        path,
                        Path::new("/var/db/timezone/zoneinfo/America/New_York")
                    );
                    read_zone_offset_with(ny.as_slice(), seconds, None, || None)
                },
            )
            .unwrap();
            assert_eq!(
                (local.year, local.month, local.day, local.hour),
                (2024, 1, 15, 7)
            );
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_colon_prefix_uses_only_a_zone_file() {
            let noon = calendar_seconds(2024, 1, 15) + 12 * 3600;
            let local = localtime_with_env(noon, Some(OsStr::new(":XST5")), None, |path, _| {
                assert_eq!(path, Path::new(DARWIN_ZONE_DIR).join("XST5"));
                Ok(None)
            })
            .unwrap();
            assert_eq!(local.hour, 12);

            with_tzif_file("colon", &tzif_block(0, 4, false), |path| {
                let mut name = std::ffi::OsString::from(":");
                name.push(path);
                let local = localtime_with_env(noon, Some(&name), None, |actual, seconds| {
                    assert_eq!(actual, path);
                    read_tzif(actual, seconds, None)
                })
                .unwrap();
                assert_eq!(local.hour, 13);
            });
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_direct_rules_start_in_1970_and_end_wins_at_equal_times() {
            let missing = not_a_zone_directory();
            let sydney = PosixZone::parse(b"AEST-10AEDT,M10.1.0,M4.1.0/3").unwrap();
            for (year, expected) in [(1970, 22), (1971, 23)] {
                let noon = calendar_seconds(year, 1, 15) + 12 * 3600;
                let local = sydney.at(noon, &missing).unwrap().localtime(noon).unwrap();
                assert_eq!(local.hour, expected);
            }
            let coincident = PosixZone::parse(b"XST0XDT-1,M3.2.0/2,M3.2.0/3").unwrap();
            let transition = calendar_seconds(2024, 3, 10) + 2 * 3600;
            for instant in [transition - 1, transition, transition + 1] {
                assert_eq!(coincident.at(instant, &missing).unwrap().east, 0);
            }
        }

        fn tzif_header(version: u8, counts: [u32; 6]) -> Vec<u8> {
            let mut bytes = b"TZif".to_vec();
            bytes.push(version);
            bytes.extend_from_slice(&[0; 15]);
            for count in counts {
                bytes.extend_from_slice(&count.to_be_bytes());
            }
            bytes
        }

        fn tzif_block(version: u8, width: usize, with_leap: bool) -> Vec<u8> {
            tzif_block_with_tables(version, width, &[100], 2, 8, with_leap)
        }

        fn tzif_block_with_tables(
            version: u8,
            width: usize,
            times: &[i64],
            types: u32,
            chars: u32,
            with_leap: bool,
        ) -> Vec<u8> {
            let mut bytes = tzif_header(
                version,
                [0, 0, u32::from(with_leap), times.len() as u32, types, chars],
            );
            for time in times {
                bytes.extend_from_slice(&time.to_be_bytes()[8 - width..]);
            }
            bytes.resize(bytes.len() + times.len(), 1);
            bytes.extend_from_slice(&[0, 0, 0, 0, 0, 0]);
            bytes.extend_from_slice(&3600i32.to_be_bytes());
            bytes.extend_from_slice(&[1, 4]);
            bytes.resize(bytes.len() + (types as usize - 2) * 6, 0);
            bytes.extend_from_slice(b"STD\0DST\0");
            bytes.resize(bytes.len() + chars as usize - 8, 0);
            if with_leap {
                bytes.extend_from_slice(&200i64.to_be_bytes()[8 - width..]);
                bytes.extend_from_slice(&1i32.to_be_bytes());
            }
            bytes
        }

        fn tzif_v2(footer: &[u8]) -> Vec<u8> {
            let mut bytes = tzif_block(b'2', 4, false);
            bytes.extend(tzif_block(b'2', 8, false));
            bytes.extend_from_slice(footer);
            bytes
        }

        fn with_tzif_file<T>(label: &str, bytes: &[u8], read: impl FnOnce(&Path) -> T) -> T {
            let path = env::temp_dir().join(format!(
                "sqlite-functions-tzif-{}-{label}",
                std::process::id()
            ));
            let written = fs::File::create_new(&path).unwrap().write_all(bytes);
            let result = written.map(|()| read(&path));
            fs::remove_file(&path).unwrap();
            result.unwrap()
        }

        #[cfg(target_os = "macos")]
        fn frozen_footer(extended: &[u8], end: &[u8], footer_end: usize) -> Vec<u8> {
            let mut bytes = tzif_block(b'2', 4, false);
            bytes.extend_from_slice(extended);
            bytes.extend_from_slice(b"\nUTC");
            bytes.resize(footer_end - end.len(), b'0');
            bytes.extend_from_slice(end);
            bytes.resize(128 * 1024, b'x');
            bytes
        }

        #[cfg(target_os = "macos")]
        fn darwin_fixture_hour(label: &str, bytes: &[u8]) -> u8 {
            let seconds = calendar_seconds(2024, 1, 15) + 12 * 3600;
            with_tzif_file(label, bytes, |path| {
                localtime_with_env(seconds, Some(path.as_os_str()), None, |path, seconds| {
                    read_tzif(path, seconds, None)
                })
            })
            .unwrap()
            .hour
        }

        #[test]
        fn tzif_selects_the_transition_type_and_applies_positive_leaps() {
            let bytes = tzif_block(0, 4, true);
            let offset = |seconds| read_zone_offset(bytes.as_slice(), seconds, None).unwrap();
            assert_eq!(offset(99).east, 0);
            assert_eq!(offset(100).east, 3600);
            let leap = offset(200);
            assert_eq!(leap.leap_correction, 1);
            assert_eq!(leap.leap_hits, 1);
            assert_eq!(offset(201).leap_hits, 0);
            assert!(read_zone_offset(&bytes[..bytes.len() - 1], 100, None).is_none());
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_pretransition_uses_first_standard_type_or_type_zero_if_all_dst() {
            let mut bytes = tzif_block(0, 4, false);
            let types = TZIF_HEADER_LEN + 4 + 1;
            bytes[types..types + 4].copy_from_slice(&3600i32.to_be_bytes());
            bytes[types + 4] = 1;
            bytes[types + 6..types + 10].copy_from_slice(&0i32.to_be_bytes());
            bytes[types + 10] = 0;
            assert_eq!(
                read_zone_offset(bytes.as_slice(), 99, None).unwrap().east,
                0
            );
            bytes[types + 10] = 1;
            assert_eq!(
                read_zone_offset(bytes.as_slice(), 99, None).unwrap().east,
                3600
            );
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_tzif_repeats_both_ends_and_uses_the_mapped_leap_state() {
            let times = [1625, 1626, 2025].map(|year| calendar_seconds(year, 1, 1));
            let mut data = tzif_block(b'2', 4, false);
            let header = data.len();
            data.extend(tzif_block_with_tables(b'2', 8, &times, 3, 12, true));
            let indices = header + TZIF_HEADER_LEN + times.len() * 8;
            let types = indices + times.len();
            let names = types + 3 * 6;
            data[indices..types].copy_from_slice(&[0, 1, 2]);
            data[types + 2 * 6 + 5] = 8;
            data[names + 8..names + 12].copy_from_slice(b"STD\0");
            data.extend_from_slice(b"\n\n");

            for (year, expected_leap) in [(1624, 1), (2026, 0)] {
                let offset =
                    read_zone_offset(data.as_slice(), calendar_seconds(year, 1, 15), None).unwrap();
                assert_eq!((offset.east, offset.leap_correction), (3600, expected_leap));
            }
            // Different abbreviation text prevents repetition, despite equal offsets.
            data[names + 8] = b'X';
            for year in [1624, 2026] {
                assert_eq!(
                    read_zone_offset(data.as_slice(), calendar_seconds(year, 1, 15), None)
                        .unwrap()
                        .east,
                    0
                );
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_tzif_repeat_uses_the_merged_footer_abbreviations() {
            let times = [2000, 2001, 2400].map(|year| calendar_seconds(year, 1, 1));
            let mut data = tzif_block(b'2', 4, false);
            data.extend(tzif_header(b'2', [0, 0, 0, 3, 3, 1]));
            for time in times {
                data.extend_from_slice(&time.to_be_bytes());
            }
            data.extend_from_slice(&[0, 1, 2]);
            let types = data.len();
            data.extend_from_slice(&[0, 0, 0, 0, 0, 1]);
            data.extend_from_slice(&3600i32.to_be_bytes());
            data.extend_from_slice(&[1, 0, 0, 0, 0, 0, 0, 0]);
            data.extend_from_slice(b"\0\nXST0XDT,M3.2.0,M11.1.0\n");

            let seconds = calendar_seconds(1980, 7, 15) + 12 * 3600;
            let hour = |data: &[u8]| {
                read_zone_offset_with(data, seconds, None, || None)
                    .unwrap()
                    .unwrap()
                    .localtime(seconds)
                    .unwrap()
                    .hour
            };
            assert_eq!(hour(&data), 12);
            data[types + 5] = 0;
            assert_eq!(hour(&data), 13);
        }

        #[cfg(target_os = "macos")]
        fn darwin_default_rules_fixture() -> TzifData {
            let spring = calendar_seconds(2024, 3, 10) + 7 * 3600;
            let fall = calendar_seconds(2024, 11, 3) + 6 * 3600;
            let mut bytes = tzif_block_with_tables(0, 4, &[spring, fall], 3, 12, true);
            let indices = TZIF_HEADER_LEN + 2 * 4;
            let types = indices + 2;
            bytes[indices..types].copy_from_slice(&[1, 2]);
            for (index, east) in [(0, -21600i32), (1, -14400), (2, -18000)] {
                bytes[types + index * 6..types + index * 6 + 4]
                    .copy_from_slice(&east.to_be_bytes());
            }
            TzifData::read(bytes.as_slice(), false).unwrap()
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_retargets_direct_and_footer_default_rules_using_standard_offsets() {
            let direct = PosixZone::parse(b"XST5XDT3").unwrap();
            let tzif = tzif_v2(b"\nXST5XDT3\n");
            let spring = calendar_seconds(2024, 3, 10) + 7 * 3600;
            let fall = calendar_seconds(2024, 11, 3) + 6 * 3600;
            let defaults = darwin_default_rules_fixture();
            let defaults = defaults.zone().unwrap();
            for (time, east) in [(spring, -10800), (fall - 1800, -10800), (fall, -18000)] {
                assert_eq!(direct.darwin_at(time, Some(&defaults)).unwrap().east, east);
                let merged = read_zone_offset_with(tzif.as_slice(), time, None, || {
                    Some(darwin_default_rules_fixture())
                })
                .unwrap()
                .unwrap();
                assert_eq!(merged.east, east);
                assert_eq!(merged.leap_correction, 0);
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_posix_fixed_and_explicit_rules_keep_default_leap_seconds() {
            let defaults = darwin_default_rules_fixture();
            let defaults = defaults.zone().unwrap();
            let noon = calendar_seconds(2024, 1, 15) + 12 * 3600;
            for rule in [&b"XST0"[..], b"XST0XDT,M3.2.0/2,M11.1.0/2"] {
                let zone = PosixZone::parse(rule).unwrap();
                let local = zone
                    .darwin_at(noon, Some(&defaults))
                    .unwrap()
                    .localtime(noon)
                    .unwrap();
                assert_eq!((local.hour, local.minute, local.second), (11, 59, 59));
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_posixrules_counts_consecutive_positive_leap_hits() {
            let noon = calendar_seconds(2024, 1, 15) + 12 * 3600;
            let mut bytes = tzif_header(0, [0, 0, 2, 0, 1, 4]);
            bytes.extend_from_slice(b"\0\0\0\0\0\0UTC\0");
            for (at, correction) in [(noon, 1i32), (noon + 1, 2)] {
                bytes.extend_from_slice(&(at as i32).to_be_bytes());
                bytes.extend_from_slice(&correction.to_be_bytes());
            }
            let defaults = TzifData::read(bytes.as_slice(), false).unwrap();
            let defaults = defaults.zone().unwrap();
            let zone = PosixZone::parse(b"XST0").unwrap();
            let localtime = |seconds| {
                zone.darwin_at(seconds, Some(&defaults))
                    .unwrap()
                    .localtime(seconds)
                    .unwrap()
            };
            for (seconds, hms) in [
                (noon, (11, 59, 60)),
                (noon + 1, (11, 59, 61)),
                (noon + 2, (12, 0, 0)),
            ] {
                let local = localtime(seconds);
                assert_eq!((local.hour, local.minute, local.second), hms);
            }
            let mut date = from_seconds(noon + 1).unwrap();
            super::super::to_localtime(&mut date, |seconds| Ok(localtime(seconds))).unwrap();
            date.compute_jd();
            assert_eq!(date.unixepoch(), 1_705_320_001);
        }

        #[test]
        fn tzif_ignores_unusable_footers_without_losing_explicit_transitions() {
            for (footer, future_east) in [
                (&b"\nUTC0UDT,M3.2.0,M11.1.0\n"[..], 0),
                (
                    &b"\nUTC0\n"[..],
                    if cfg!(target_os = "macos") { 3600 } else { 0 },
                ),
                (&b"\ninvalid rule\n"[..], 3600),
                (&b"\nUTC0"[..], 3600),
            ] {
                let bytes = tzif_v2(footer);
                let offset = |seconds| read_zone_offset(bytes.as_slice(), seconds, None).unwrap();
                assert_eq!(offset(100).east, 3600);
                assert_eq!(offset(calendar_seconds(2024, 1, 15)).east, future_east);
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_ignores_standard_only_tzif_extensions() {
            let bytes = tzif_v2(b"\nXST25\n");
            let seconds = calendar_seconds(2024, 1, 15) + 12 * 3600;
            assert_eq!(
                read_zone_offset(bytes.as_slice(), seconds, None)
                    .unwrap()
                    .east,
                3600
            );
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_does_not_extend_retargeted_default_rules() {
            let bytes = tzif_v2(b"\nUTC0UDT,M3.2.0,M11.1.0\n");
            let winter = calendar_seconds(2024, 1, 15);
            let retarget = Some((-7200, 7200));
            let offset = |retarget| read_zone_offset(bytes.as_slice(), winter, retarget).unwrap();
            assert_eq!(offset(None).east, 0);
            assert_eq!(offset(retarget).east, 7200);
        }

        #[test]
        fn tzif_rejects_oversized_required_data_before_reading_it() {
            let mut header = tzif_header(0, [0, 0, 0, u32::MAX, 1, 4]);
            header.extend_from_slice(b"unread");
            let mut input = header.as_slice();
            assert!(read_zone_offset(&mut input, 100, None).is_none());
            assert_eq!(input, b"unread");
        }

        #[test]
        fn oversized_tzif_footer_does_not_hide_explicit_transitions() {
            let mut bytes = tzif_v2(b"");
            bytes.resize(2 * MAX_TZIF_BYTES, b'x');
            let seconds = calendar_seconds(2024, 1, 15) + 12 * 3600;
            let mut input = bytes.as_slice();
            let stream_offset = read_zone_offset(&mut input, seconds, None);
            let lookahead = usize::from(!cfg!(target_os = "macos"));
            assert_eq!(bytes.len() - input.len(), MAX_TZIF_BYTES + lookahead);
            assert_eq!(stream_offset.unwrap().east, 3600);

            let file_offset =
                with_tzif_file("oversized", &bytes, |path| read_tzif(path, seconds, None));
            assert_eq!(file_offset.unwrap().unwrap().east, 3600);
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_accepts_a_footer_ending_at_its_read_boundary() {
            let extended = tzif_block(b'2', 8, false);
            let end = b"UDT,M3.2.0,M11.1.0\n";
            for (footer_end, reference_hour) in [(41_447, 13), (41_448, 12), (41_449, 13)] {
                let bytes = frozen_footer(&extended, end, footer_end);
                assert_eq!(
                    darwin_fixture_hour("footer", &bytes),
                    reference_hour,
                    "footer ends at byte {footer_end}"
                );
                let jan_1970 = calendar_seconds(1970, 1, 15) + 12 * 3600;
                assert_eq!(
                    read_zone_offset(bytes.as_slice(), jan_1970, None)
                        .unwrap()
                        .east,
                    3600
                );
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_footer_requires_room_for_both_types_and_nul_terminated_names() {
            let end = b"UDT,M3.2.0,M11.1.0\n";
            for (types, chars, reference_hour) in [(254, 42, 12), (254, 43, 13), (255, 42, 13)] {
                let extended = tzif_block_with_tables(b'2', 8, &[100], types, chars, false);
                let bytes = frozen_footer(&extended, end, MAX_TZIF_BYTES);
                assert_eq!(
                    darwin_fixture_hour("footer-tables", &bytes),
                    reference_hour,
                    "types={types}, abbreviation bytes={chars}"
                );
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_footer_uses_unsigned_wall_clock_rules() {
            let extended = tzif_block(b'2', 8, false);
            for (end, reference_hour) in [
                (&b"UDT,M3.2.0/2,M11.1.0\n"[..], 12),
                (&b"UDT,M3.2.0/2u,M11.1.0\n"[..], 13),
                (&b"UDT,M3.2.0/2w,M11.1.0\n"[..], 13),
                (&b"UDT,M3.2.0/-1,M11.1.0\n"[..], 13),
                (&b"UDT,M3.2.0/+1,M11.1.0\n"[..], 13),
            ] {
                let bytes = frozen_footer(&extended, end, MAX_TZIF_BYTES);
                assert_eq!(
                    darwin_fixture_hour("footer-grammar", &bytes),
                    reference_hour,
                    "{end:?}"
                );
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_footer_preserves_explicit_type_until_an_appended_transition() {
            let start = calendar_seconds(1970, 3, 8) + 2 * 3600;
            let end = calendar_seconds(1970, 11, 1) - 3600;
            let jan_noon = calendar_seconds(1970, 1, 15) + 12 * 3600;
            for (last_explicit, first_dst) in [(100, 10_800), (start, 3600)] {
                let extended = tzif_block_with_tables(b'2', 8, &[last_explicit], 2, 8, false);
                let bytes = frozen_footer(&extended, b"UDT-3,M3.2.0,M11.1.0\n", MAX_TZIF_BYTES);
                let east = |seconds| {
                    read_zone_offset(bytes.as_slice(), seconds, None)
                        .unwrap()
                        .east
                };
                if last_explicit == 100 {
                    assert_eq!(east(jan_noon), 3600);
                    assert_eq!(east(start - 1), 3600);
                }
                assert_eq!(east(start), first_dst);
                assert_eq!(east(start + 1), first_dst);
                assert_eq!(east(end - 1), first_dst);
                assert_eq!(east(end), 0);
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_footer_stops_at_the_transition_table_capacity() {
            let winter = calendar_seconds(2024, 1, 15);
            let summer = calendar_seconds(2024, 7, 15);
            for (count, expected_east) in [(1198, 0), (1199, 10_800), (1200, 3600)] {
                let times: Vec<i64> = (101 - count..=100).collect();
                let extended = tzif_block_with_tables(b'2', 8, &times, 2, 8, false);
                let bytes = frozen_footer(&extended, b"UDT-3,M3.2.0,M11.1.0\n", MAX_TZIF_BYTES);
                for seconds in [winter, summer] {
                    assert_eq!(
                        read_zone_offset(bytes.as_slice(), seconds, None)
                            .unwrap()
                            .east,
                        expected_east,
                        "{count} explicit transitions"
                    );
                }
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_discards_descending_explicit_tail_before_merging_footer() {
            let start = calendar_seconds(2024, 1, 1);
            let end = start + DAY_SECONDS;
            let mut times = vec![start - 1; DARWIN_MAX_TRANSITIONS];
            times[..2].copy_from_slice(&[start, end]);
            let mut extended = tzif_block_with_tables(b'2', 8, &times, 2, 8, false);
            let indices = TZIF_HEADER_LEN + times.len() * 8;
            extended[indices + 1..indices + times.len()].fill(0);
            let mut bytes = tzif_block(b'2', 4, false);
            bytes.extend(extended);
            bytes.extend_from_slice(b"\nUTC0UDT-3,M3.2.0,M11.1.0\n");

            for (seconds, expected_east) in [
                (start - 1, 0),
                (start + 3600, 3600),
                (end, 0),
                (calendar_seconds(2024, 7, 15), 10_800),
            ] {
                assert_eq!(
                    read_zone_offset(bytes.as_slice(), seconds, None)
                        .unwrap()
                        .east,
                    expected_east,
                    "UTC instant {seconds}"
                );
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_searches_cross_year_footer_transitions_in_generation_order() {
            let cutoff = calendar_seconds(2024, 1, 1);
            let times: Vec<_> = (cutoff - 1196..=cutoff).collect();
            let extended = tzif_block_with_tables(b'2', 8, &times, 2, 8, false);
            let bytes = frozen_footer(&extended, b"UDT-3,365/2,0/0\n", 41_448);
            // The first generated entry after the cutoff is followed by one before it.
            // These offsets are the results of Darwin's search, not a chronological sort.
            for (seconds, expected_east) in [
                (cutoff - 1, 3600),
                (cutoff, 0),
                (cutoff + 3600, 0),
                (cutoff + 7200, 0),
                (calendar_seconds(2025, 1, 1) + 3600, 10_800),
            ] {
                assert_eq!(
                    read_zone_offset(bytes.as_slice(), seconds, None)
                        .unwrap()
                        .east,
                    expected_east,
                    "UTC instant {seconds}"
                );
            }
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_tzif_repeat_failure_does_not_fall_back_to_utc() {
            let first = calendar_seconds(2024, 1, 1) + 2 * 3600;
            let cutoff = calendar_seconds(2424, 1, 1);
            let times: Vec<_> = (first..first + 1197).chain([cutoff]).collect();
            let mut extended = tzif_block_with_tables(b'2', 8, &times, 2, 8, false);
            let dst_type = TZIF_HEADER_LEN + times.len() * 9 + 6;
            extended[dst_type..dst_type + 4].copy_from_slice(&10_800i32.to_be_bytes());
            extended[dst_type + 10..dst_type + 13].copy_from_slice(b"UDT");
            let mut bytes = tzif_block(b'2', 4, false);
            bytes.extend(extended);
            bytes.extend_from_slice(b"\nUTC0UDT-3,365/2,0/0\n");
            let seconds = first - 3600;
            with_tzif_file("failed-repeat", &bytes, |path| {
                let mut name = std::ffi::OsString::from(":");
                name.push(path);
                assert_eq!(
                    localtime_with_env(seconds, Some(&name), None, |path, seconds| {
                        read_tzif(path, seconds, None)
                    })
                    .err(),
                    Some(localtime_unavailable())
                );
            });
        }

        #[cfg(target_os = "macos")]
        #[test]
        fn darwin_rejects_invalid_records_in_either_required_tzif_block() {
            let mut bytes = tzif_v2(b"");
            bytes.resize(128 * 1024, b'x');
            assert_eq!(darwin_fixture_hour("records", &bytes), 13);

            let first_len = tzif_block(b'2', 4, false).len();
            for (block, width) in [(0, 4), (first_len, 8)] {
                let index = block + TZIF_HEADER_LEN + width;
                let dst_flag = index + 1 + 6 + 4;
                for (field, value, reference_hour) in [
                    (index, 2, 12),
                    (dst_flag, 2, 12),
                    (dst_flag + 1, 8, 13),
                    (dst_flag + 1, 9, 12),
                ] {
                    let original = std::mem::replace(&mut bytes[field], value);
                    assert_eq!(
                        darwin_fixture_hour("records", &bytes),
                        reference_hour,
                        "record value {value} at byte {field} in the {width}-byte block"
                    );
                    bytes[field] = original;
                }
            }
        }
    }
}
