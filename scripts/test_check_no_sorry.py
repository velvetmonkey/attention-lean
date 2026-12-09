#!/usr/bin/env python3
"""Focused regression tests for the Lean source gate."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


GATE = Path(__file__).with_name("check_no_sorry.py")


class SourceGateTests(unittest.TestCase):
    def check_source(self, source: str, expected_line: int | None = None) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Probe.lean"
            path.write_text(source, encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(GATE), str(path)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(result.returncode, 1 if expected_line else 0, result.stdout)
            if expected_line:
                self.assertIn(f"{path}:{expected_line}:", result.stdout)

    def test_attributed_axiom(self) -> None:
        self.check_source("@[simp] axiom bad : False\n", 1)

    def test_unsafe_axiom(self) -> None:
        self.check_source("unsafe axiom bad : False\n", 1)

    def test_noncomputable_axiom(self) -> None:
        self.check_source("noncomputable axiom bad : False\n", 1)

    def test_combined_multiline_prefix(self) -> None:
        self.check_source("@[simp]\nprivate noncomputable axiom bad : False\n", 2)

    def test_comments_remain_ignored(self) -> None:
        self.check_source("/- @[simp] axiom hidden : False -/\n-- unsafe axiom hidden : False\n")


if __name__ == "__main__":
    unittest.main()
