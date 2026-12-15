# Offline parser provenance check

The native SQL parser is pinned to SQLite 3.55.0 check-in
[`504dde79e1d56638d99b3970a0f91ce224ab8d1968f70729b62730e9bc273a1b`](https://sqlite.org/src/info/504dde79e1d56638d99b3970a0f91ce224ab8d1968f70729b62730e9bc273a1b).
Use an offline copy of that canonical source tree (for example, the AAMF
upstream source bundle), not a release amalgamation. The verifier pins the
exact bytes of `src/parse.y`, `tool/lemon.c`, and `tool/lempar.c` by SHA-256.

From the workspace root, with Python 3.9+ and a host C compiler installed:

```sh
python3 crates/sqlite-syntax/tests/verify_grammar.py /path/to/pinned/sqlite-source
```

The verifier builds only the standalone Lemon generator in a temporary
directory, then regenerates `parse.c` and `parse.h` from the pinned grammar
and template. It uses no `-D` grammar overrides: neither the UPDATE/DELETE LIMIT
variants nor ordered-set aggregates are enabled in these tables. It needs no
network or pre-generated files. The generated parser is read as data, never
compiled or linked into SQLite or the Rust workspace.

The check compares all token IDs, action bounds, shift/reduce tables, fallback
entries, and per-rule LHS and RHS widths (Lemon stores negative widths; Rust
stores unsigned lengths). It also checks the action-bearing rule boundary and
the `cmdx ::= cmd` dispatch ID. Add `--rules` to print the full numbered Lemon
production map for reviewing the native compiler's numeric reduction handlers.
This verifies grammar and dispatch numbering, not the equivalence of individual
semantic actions.
