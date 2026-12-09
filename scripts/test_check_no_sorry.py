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

    def test_attributed_axiom_without_space(self) -> None:
        self.check_source("@[simp]axiom bad : False\n", 1)

    def test_nonrec_axiom(self) -> None:
        self.check_source("nonrec axiom bad : False\n", 1)

    def test_multiline_attribute_axiom(self) -> None:
        self.check_source("@[\n  simp] axiom bad : True\n", 2)

    def test_bare_axiom(self) -> None:
        self.check_source("axiom bad : False\n", 1)

    def test_sorry(self) -> None:
        self.check_source("theorem bad : True := by sorry\n", 1)

    def test_unsafe_axiom(self) -> None:
        self.check_source("unsafe axiom bad : False\n", 1)

    def test_noncomputable_axiom(self) -> None:
        self.check_source("noncomputable axiom bad : False\n", 1)

    def test_combined_multiline_prefix(self) -> None:
        self.check_source("@[simp]\nprivate noncomputable axiom bad : False\n", 2)

    def test_comments_remain_ignored(self) -> None:
        self.check_source("/- @[simp] axiom hidden : False -/\n-- unsafe axiom hidden : False\n")

    def test_strings_remain_ignored(self) -> None:
        self.check_source('def message := "sorry -- /-\naxiom hidden : False"\n')

    def test_axiom_after_string_with_comment_markers(self) -> None:
        self.check_source('def message := "sorry \\" -- /-"\naxiom bad : False\n', 2)


if __name__ == "__main__":
    unittest.main()
