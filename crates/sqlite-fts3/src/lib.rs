//! FTS3 and FTS4 virtual tables and tokenizers

#![forbid(unsafe_code)]

pub mod fts3_aux;
pub mod fts3_expr;
pub mod fts3_hash;
pub mod fts3_porter;
pub mod fts3_tokenize_vtab;
pub mod fts3_tokenizer;
pub mod fts3_tokenizer1;
pub mod fts3_unicode;
pub mod fts3_unicode2;
pub mod fts3int;
pub use fts3_eval::{
    fts3_doclist_next, fts3_doclist_prev, fts3_eval_next, fts3_eval_phrase_cleanup,
    fts3_eval_phrase_poslist, fts3_eval_phrase_stats, fts3_eval_start, fts3_eval_test_deferred,
    fts3_init, fts3_msr_cancel,
};
pub use fts3_expr::fts3_expr_free;
pub use fts3_expr::fts3_expr_parse;
pub use fts3_expr::fts3_malloc_zero;
pub use fts3_expr::fts3_open_tokenizer;
pub use fts3_unicode::fts3_unicode_tokenizer;
pub use fts3_unicode2::{fts_unicode_fold, fts_unicode_is_alnum, fts_unicode_is_diacritic};
pub mod fts3_write;
crate::fts3int_peer_exports!(aux => crate::fts3_aux);
crate::fts3int_peer_exports!(write => crate::fts3_write);
pub mod fts3_snippet;
pub use fts3_snippet::{fts3_expr_iterate, fts3_mi_buffer_free};
pub mod fts3;
pub use fts3::part_01::fts3_create_hash_function;
pub use fts3::part_01::fts3_create_stat_table;
pub use fts3::part_01::fts3_dequote;
pub use fts3::part_01::fts3_err_msg;
pub use fts3::part_01::fts3_first_filter;
pub use fts3::part_01::fts3_get_varint;
pub use fts3::part_01::fts3_get_varint32 as fts3_decode_varint32;
pub use fts3::part_01::fts3_get_varint_bounded;
pub use fts3::part_01::fts3_get_varint_u;
pub use fts3::part_01::fts3_put_varint;
pub use fts3::part_01::fts3_read_int;
pub use fts3::part_01::fts3_seg_reader_cursor;
pub use fts3::part_01::fts3_varint_len;
pub use fts3::part_01::FTS3_MODULE;
pub use fts3::part_02 as fts3_eval;
