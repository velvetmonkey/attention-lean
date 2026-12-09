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

    def test_axiom_after_same_line_commands(self) -> None:
        for source in (
            "def x := 1 axiom bad : False\n",
            "open Nat in axiom bad : False\n",
            "set_option autoImplicit false in axiom bad : False\n",
            "namespace Foo axiom bad : False end Foo\n",
            "theorem t : True := trivial axiom bad : False\n",
            "example : True := trivial axiom bad : False\n",
        ):
            with self.subTest(source=source):
                self.check_source(source, 1)

    def test_comment_keeps_token_separator(self) -> None:
        for source in (
            "private/-c-/axiom bad : False\n",
            "axiom/-c-/bad : False\n",
            "theorem bad : True := by/-c-/sorry\n",
        ):
            with self.subTest(source=source):
                self.check_source(source, 1)

    def test_public_and_meta_axioms(self) -> None:
        self.check_source("public axiom bad : False\n", 1)
        self.check_source("meta axiom bad : False\n", 1)

    def test_axiom_after_character_literal(self) -> None:
        self.check_source("def q : Char := '\"'\naxiom bad : False\ndef r := \"x\"\n", 2)

    def test_axiom_after_raw_string_with_backslash(self) -> None:
        self.check_source('def s := r"\\"\naxiom bad : False\ndef t := "x"\n', 2)

    def test_axiom_after_hash_delimited_raw_string(self) -> None:
        self.check_source('def s := r#"say "hi"#\naxiom bad : False\ndef t := "x"\n', 2)

    def test_sorry_after_character_literal(self) -> None:
        self.check_source("def q : Char := '\"'\ntheorem bad : False := by sorry\ndef r := \"x\"\n", 2)

    def test_clean_character_literal_then_string(self) -> None:
        self.check_source("def q : Char := '\"'\ndef msg := \"sorry\"\n")

    def test_literals_and_comments_keep_line_numbers(self) -> None:
        self.check_source('def s := r#"first\naxiom hidden : False"#\n/- comment\n-/\naxiom bad : False\n', 5)
        self.check_source("private\r\naxiom bad : False\r\n", 2)

    def test_interpolation_with_nested_string(self) -> None:
        self.check_source('def s := s!"{"/-"}"\naxiom bad : False\n', 2)

    def test_format_interpolation_sorry(self) -> None:
        self.check_source('def s : Std.Format := f!"{(sorry : Nat)}"\n', 1)

    def test_spaced_string_interpolation_sorry(self) -> None:
        self.check_source('def s := s! "{(sorry : Nat)}"\n', 1)

    def test_nested_interpolation_before_axiom(self) -> None:
        self.check_source('def s := s!"{s!"{"/-"}"}"\naxiom ax : False\n', 2)


if __name__ == "__main__":
    unittest.main()
