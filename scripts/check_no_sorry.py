#!/usr/bin/env python3
"""CI gate: fail if `sorry` or a new `axiom` survives outside comments.

A bare  grep -rE '\\bsorry\\b' *.lean  false-fails on this repo: docstrings
legitimately contain the prose "no `sorry`" / "no sorry" (and English "admit",
which is why the guard never matched `admit` either). So this check strips
Lean comments first — `--` line comments and nested `/- ... -/` block comments
(including `/-- ... -/` docstrings) — and only then searches for `sorry` and
`axiom` declarations. String literals are preserved verbatim so comment markers inside them
don't desynchronise the scanner.

Usage: check_no_sorry.py [path ...]   (default: AttentionLean/ AttentionLean.lean)
Exit 0 = clean, 1 = forbidden token found (offenders printed as file:line).
"""

import re
import sys
from pathlib import Path

SORRY = re.compile(r"\bsorry\b")
# Attributes and declaration modifiers can precede `axiom`, including on
# separate lines. Match the declaration position after comments are stripped.
AXIOM = re.compile(
    r"^[ \t]*(?:(?:@\[[^\]\n]*\]|private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?P<axiom>axiom)\b",
    re.MULTILINE,
)


def strip_comments(text: str) -> str:
    """Remove Lean comments, preserving newlines (line numbers survive)."""
    out = []
    i, n = 0, len(text)
    depth = 0  # block-comment nesting
    in_string = False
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
        if in_string:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if c == '"':
                in_string = False
            i += 1
            continue
        if c == '"':
            in_string = True
            out.append(c)
            i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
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
        stripped = strip_comments(f.read_text(encoding="utf-8"))
        lines = stripped.splitlines()
        axiom_lines = {
            stripped.count("\n", 0, match.start("axiom")) + 1
            for match in AXIOM.finditer(stripped)
        }
        for lineno, line in enumerate(lines, 1):
            if SORRY.search(line) or lineno in axiom_lines:
                bad.append(f"{f}:{lineno}: {line.strip()}")
    if bad:
        print("::error::sorry or axiom found outside comments:")
        print("\n".join(bad))
        return 1
    print(f"no sorry or axiom outside comments ({len(list(lean_files(roots)))} files checked)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
