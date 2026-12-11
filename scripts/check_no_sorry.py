#!/usr/bin/env python3
"""Lexical CI gate for `sorry` and `axiom` tokens in selected Lean sources.

A bare  grep -rE '\\bsorry\\b' *.lean  false-fails on this repo: docstrings
legitimately contain the prose "no `sorry`" / "no sorry" (and English "admit",
which is why the guard never matched `admit` either). This check masks Lean
comments — `--` line comments and nested `/- ... -/` block comments
(including `/-- ... -/` docstrings) — before searching for `sorry` and
`axiom` tokens. Ordinary and raw string literals and character literals are
masked without treating comment markers inside them as comments. This is a
secondary source check; compile-time #guard_msgs pins are authoritative.

Usage: check_no_sorry.py [path ...]   (default: AttentionLean/ AttentionLean.lean)
Exit 0 = clean, 1 = forbidden token found (offenders printed as file:line).
"""

import re
import sys
from pathlib import Path

SORRY = re.compile(r"\bsorry\b")
# A Lean command may follow another command on the same line. Match the
# reserved keyword as a token, without relying on a list of modifiers.
AXIOM = re.compile(r"(?<![\w.'«])(?P<axiom>axiom)(?![\w'!?»])")
RAW_OPEN = re.compile(r'r(#{0,})"')
CHAR = re.compile(r"'(?:[^'\\\n]|\\(?:u\{[0-9a-fA-F]+\}|[^\n]))'")


def mask_literal(text: str, start: int, end: int) -> str:
    """Hide a literal while retaining its newlines for diagnostics."""
    return "".join("\n" if c == "\n" else " " for c in text[start:end])


def mask_comments_and_strings(text: str, interpolate: bool = True) -> str:
    """Mask comments and literals, preserving newlines and line numbers.

    Braces in any ordinary string are treated as possible interpolation. This
    deliberately errs toward reporting a token when the string syntax is
    uncertain. The opaque-string pass in main guards against a mistaken
    interpolation hiding later source behind a fake comment.
    """
    out = []
    i, n = 0, len(text)
    depth = 0  # block-comment nesting
    # Each string or interpolation retains its parent context, so a nested
    # string's closing quote cannot close the outer interpolation.
    contexts = []  # "string" or an interpolation brace depth (int)
    while i < n:
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        c = text[i]
        if contexts and contexts[-1] == "string":
            out.append("\n" if c == "\n" else " ")
            if c == "\\" and i + 1 < n:
                out.append("\n" if text[i + 1] == "\n" else " ")
                i += 2
                continue
            if c == '"':
                contexts.pop()
            elif c == "{" and interpolate:
                contexts.append(1)
            i += 1
            continue
        # A quote inside a character or raw string is not an ordinary string
        # delimiter. Handle these before looking for a plain double quote.
        if c == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'»")):
            match = CHAR.match(text, i)
            if match:
                out.append(mask_literal(text, i, match.end()))
                i = match.end()
                continue
        if c == "r" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'»")):
            match = RAW_OPEN.match(text, i)
            if match:
                closing = '"' + match.group(1)
                end = text.find(closing, match.end())
                end = n if end < 0 else end + len(closing)
                out.append(mask_literal(text, i, end))
                i = end
                continue
        if c == '"':
            contexts.append("string")
            out.append(" ")
            i += 1
            continue
        if contexts:
            if c == "{":
                contexts[-1] += 1
            elif c == "}":
                contexts[-1] -= 1
                if contexts[-1] == 0:
                    contexts.pop()
            if c in "{}":
                out.append(c)
                i += 1
                continue
        if text.startswith("/-", i):
            depth = 1
            # A comment separates Lean tokens: axiom/-c-/ax is not axiomax.
            out.append(" ")
            i += 2
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(c)
        i += 1
    return "".join(out)


def lean_files(roots):
    for root in roots:
        p = Path(root)
        if p.is_dir():
            yield from sorted(p.rglob("*.lean"))
        elif p.suffix == ".lean":
            yield p


def main() -> int:
    roots = sys.argv[1:] or ["AttentionLean", "AttentionLean.lean"]
    bad = []
    for f in lean_files(roots):
        source = f.read_text(encoding="utf-8")
        views = (mask_comments_and_strings(source), mask_comments_and_strings(source, False))
        offenders = {}
        for stripped in views:
            lines = stripped.splitlines()
            axiom_lines = {
                stripped.count("\n", 0, match.start("axiom")) + 1
                for match in AXIOM.finditer(stripped)
            }
            for lineno, line in enumerate(lines, 1):
                if SORRY.search(line) or lineno in axiom_lines:
                    offenders.setdefault(lineno, line.strip())
        for lineno, line in sorted(offenders.items()):
            bad.append(f"{f}:{lineno}: {line}")
    if bad:
        print("::error::sorry or axiom found outside comments and strings:")
        print("\n".join(bad))
        return 1
    print(f"no sorry or axiom outside comments and strings ({len(list(lean_files(roots)))} files checked)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
