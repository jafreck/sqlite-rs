//! Native built-in SQL functions
#![forbid(unsafe_code)]

pub mod json;
pub use json::part_02::sqlite3_json_vtab_register;
pub use json::part_02::sqlite3_register_json_functions;
pub mod date;
pub use date::sqlite3_register_date_time_functions;
pub mod func;
pub use func::{
    sqlite3_is_like_function, sqlite3_quote_value, sqlite3_register_builtin_functions,
    sqlite3_register_like_functions, sqlite3_register_per_connection_builtin_functions,
    sqlite3_strglob, sqlite3_strlike, LikeOptimization,
};
pub use json::part_01::NativeJsonCodec;
