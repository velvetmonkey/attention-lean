#!/usr/bin/env python3
"""Ask Lean to resolve every backticked Lean identifier in the majority draft."""

import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

paper = Path(sys.argv[1] if len(sys.argv) > 1 else "docs/majority-n-minus-3/paper.md")
text = paper.read_text()
names = sorted(
    {
        value
        for value in re.findall(r"`([^`]+)`", text)
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", value)
        and value not in {"sorry", "native_decide"}
        and not re.fullmatch(r"[0-9a-f]{64}", value)
    }
)
source = (
    "import AttentionLean.MajN3Heads\n"
    "import AttentionLean.MajN3Upper\n"
    "open MajN3\n"
    + "".join(f"#check {name}\n" for name in names)
)
with tempfile.NamedTemporaryFile(
    mode="w", suffix=".lean", prefix="majn3-paper-names-", dir=os.environ.get("TMPDIR", "/tmp"),
    delete=False,
) as scratch:
    scratch.write(source)
    path = Path(scratch.name)
try:
    env = os.environ.copy()
    env["TMPDIR"] = "/mnt/scratch/tmp"
    result = subprocess.run(
        ["/home/monkey/bin/leanbuild", "env", "lean", str(path)],
        text=True, capture_output=True, env=env,
    )
finally:
    path.unlink()
if result.returncode:
    print(result.stdout)
    print(result.stderr, file=sys.stderr)
    print(f"FAIL: Lean could not resolve every identifier in {paper}", file=sys.stderr)
    sys.exit(1)
print(f"PASS: Lean resolved {len(names)} identifiers in {paper}")
