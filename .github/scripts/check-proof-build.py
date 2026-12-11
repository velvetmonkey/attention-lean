#!/usr/bin/env python3
"""Require a fresh hosted build of every AttentionLean source module."""

import re
import sys
import json
from pathlib import Path


def main() -> int:
    if len(sys.argv) not in (2, 4) or (len(sys.argv) == 4 and sys.argv[2] != '--trusted-replayed'):
        print("usage: check-proof-build.py PROOF_BUILD_LOG [--trusted-replayed VERIFIED_MODULES_JSON]", file=sys.stderr)
        return 2

    # The optional list is written only after check-split-proof has verified
    # same-run artifacts, build logs, and hashes. The original one-log check
    # still rejects every Replayed project module by default.
    trusted = set(json.loads(Path(sys.argv[3]).read_text())) if len(sys.argv) == 4 else set()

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
    untrusted_replayed = replayed - trusted
    if untrusted_replayed:
        print("Untrusted Replayed: " + ", ".join(sorted(untrusted_replayed)), file=sys.stderr)
    if missing:
        print("Not Built: " + ", ".join(sorted(missing)), file=sys.stderr)
    if untrusted_replayed or missing:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
