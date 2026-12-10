#!/usr/bin/env python3
"""Require a fresh hosted build of every AttentionLean source module."""

import re
import sys
from pathlib import Path


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check-proof-build.py PROOF_BUILD_LOG", file=sys.stderr)
        return 2

    sources = {
        ".".join(path.with_suffix("").parts)
        for path in Path("AttentionLean").rglob("*.lean")
    }
    if not sources:
        print("No AttentionLean source modules found", file=sys.stderr)
        return 1

    log = Path(sys.argv[1]).read_text(errors="replace")
    log = re.sub(r"\x1b\[[0-9;]*m", "", log)
    events = re.findall(
        r"\b(Built|Replayed) (AttentionLean(?:\.[A-Za-z0-9_']+)+)(?![:\w.])",
        log,
    )
    built = {module for action, module in events if action == "Built"}
    replayed = {module for action, module in events if action == "Replayed"}
    missing = sources - built

    print(f"AttentionLean modules Built: {len(sources & built)}/{len(sources)}")
    if replayed:
        print("Replayed: " + ", ".join(sorted(replayed)), file=sys.stderr)
    if missing:
        print("Not Built: " + ", ".join(sorted(missing)), file=sys.stderr)
    if replayed or missing:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
