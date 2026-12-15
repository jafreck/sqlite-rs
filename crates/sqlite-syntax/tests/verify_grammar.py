#!/usr/bin/env python3
"""Verify the native parser tables against SQLite's pinned Lemon grammar."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


INPUTS = {
    "src/parse.y": "d152eb2c4f7a8bdd4ca467aace34ceda15979059d7cae2378fa26c66793f5431",
    "tool/lemon.c": "b09630d14fcaf45034a689c89796b88868569640651d4559bb26425a52736a8a",
    "tool/lempar.c": "72e998c9c61753acd8d3ee8f6b2057269669dae8aa1bb833c01d793f1a341498",
}

TABLES = {
    "ACTION": "yy_action",
    "LOOKAHEAD": "yy_lookahead",
    "SHIFT_OFFSET": "yy_shift_ofst",
    "REDUCE_OFFSET": "yy_reduce_ofst",
    "DEFAULT_ACTION": "yy_default",
    "FALLBACK": "yyFallback",
    "RULE_LHS": "yyRuleInfoLhs",
    "RULE_RHS_LEN": "yyRuleInfoNRhs",
}

BOUNDS = {
    "LAST_SHIFT": "YY_MAX_SHIFT",
    "FIRST_SHIFT_REDUCE": "YY_MIN_SHIFTREDUCE",
    "LAST_SHIFT_REDUCE": "YY_MAX_SHIFTREDUCE",
    "ERROR": "YY_ERROR_ACTION",
    "ACCEPT": "YY_ACCEPT_ACTION",
    "FIRST_REDUCE": "YY_MIN_REDUCE",
    "TERMINALS": "YYNTOKEN",
    "RULES_WITH_ACTION": "YYNRULE_WITH_ACTION",
}


def extract(text, pattern, label):
    match = re.search(pattern, text, re.MULTILINE | re.DOTALL)
    if match is None:
        raise ValueError(f"could not locate {label}")
    return match[1]


def c_array(source, name):
    return extract(source, rf"^static const [^\n]+\b{name}\[\] = \{{(.*?)\n\}};", name)


def c_define(source, name):
    return int(extract(source, rf"^#define {name}[ \t]+(\d+)$", name))


def integers(array):
    array = re.sub(r"/\*.*?\*/", "", array, flags=re.DOTALL)
    return [int(value) for value in array.strip().removesuffix(",").split(",")]


def equal(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label}: Rust has {actual!r}, Lemon has {expected!r}")


def verify(generated, header, rust_parser, rust_tokens):
    rules = re.findall(r'"([^"\n]+)"', c_array(generated, "yyRuleName"))
    if len(rules) != c_define(generated, "YYNRULE"):
        raise ValueError("could not read all Lemon productions")

    c_tokens = sorted(re.findall(r"^#define (TK_\w+)[ \t]+(\d+)$", header, re.M))
    rust_token_entries = re.findall(r"^    (\w+) => (TK_\w+) = (\d+),$", rust_tokens, re.M)
    rust_ids = sorted((name, code) for _, name, code in rust_token_entries)
    equal("token count", len(rust_ids), len(c_tokens))
    for rust_token, c_token in zip(rust_ids, c_tokens):
        equal(f"token {c_token[0]}", rust_token, c_token)

    for rust_name, c_name in BOUNDS.items():
        actual = int(extract(rust_parser, rf"^const {rust_name}: \w+ = (\d+);$", rust_name))
        equal(rust_name, actual, c_define(generated, c_name))
    wildcard = extract(
        rust_parser, r"^const WILDCARD: Symbol = Symbol\(TokenKind::(\w+)\.code\(\) as u16\);$",
        "WILDCARD",
    )
    token_codes = {kind: int(code) for kind, _, code in rust_token_entries}
    if wildcard not in token_codes:
        raise ValueError(f"unknown Rust wildcard token {wildcard}")
    equal("WILDCARD", token_codes[wildcard], c_define(generated, "YYWILDCARD"))
    finish = int(extract(
        rust_parser, r"^    pub const FINISH_STATEMENT: Self = Self\((\d+)\);$", "FINISH_STATEMENT"
    ))
    equal("FINISH_STATEMENT", finish, rules.index("cmdx ::= cmd"))

    for rust_name, c_name in TABLES.items():
        actual = integers(extract(
            rust_parser, rf"^const {rust_name}: \[\w+; \d+\] = \[(.*?)\n\];$", rust_name
        ))
        expected = integers(c_array(generated, c_name))
        if rust_name == "RULE_RHS_LEN":
            expected = [-width for width in expected]
        equal(f"{rust_name} length", len(actual), len(expected))
        for index, (rust_value, c_value) in enumerate(zip(actual, expected)):
            if rust_value != c_value:
                rule = f" ({rules[index]})" if rust_name.startswith("RULE_") else ""
                equal(f"{rust_name}[{index}]{rule}", rust_value, c_value)

    return rules, c_define(generated, "YYNRULE_WITH_ACTION")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sqlite_source", type=Path, help="pinned upstream SQLite source directory")
    parser.add_argument("--rules", action="store_true", help="print the verified Lemon rule map")
    args = parser.parse_args()
    src = Path(__file__).resolve().parents[1] / "src"

    try:
        with tempfile.TemporaryDirectory(prefix="sqlite-grammar-") as directory:
            work = Path(directory)
            for name, digest in INPUTS.items():
                path = args.sqlite_source / name
                contents = path.read_bytes()
                actual = hashlib.sha256(contents).hexdigest()
                if actual != digest:
                    raise ValueError(f"{path}: SHA-256 {actual}, expected {digest}")
                (work / path.name).write_bytes(contents)

            subprocess.run(
                [os.environ.get("CC", "cc"), "-o", "lemon", "lemon.c"],
                cwd=work, check=True,
            )
            subprocess.run(
                ["./lemon", "-q", "-Tlempar.c", "parse.y"],
                cwd=work, check=True,
            )
            rules, action_count = verify(
                (work / "parse.c").read_text(encoding="utf-8"),
                (work / "parse.h").read_text(encoding="utf-8"),
                (src / "parse/part_01.rs").read_text(encoding="utf-8"),
                (src / "parse.rs").read_text(encoding="utf-8"),
            )
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"grammar provenance check failed: {error}\n")

    if args.rules:
        for index, rule in enumerate(rules):
            action = "action" if index < action_count else "no action"
            print(f"{index:3d}  {action:9s}  {rule}")
    print(f"Verified Rust parser tables and {len(rules)} Lemon reductions.")


if __name__ == "__main__":
    main()
