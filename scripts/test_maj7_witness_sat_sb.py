"""Regression tests for the symmetry-broken majority SAT encoding."""

import unittest

try:
    from scripts.maj7_witness_sat_sb import build
except ModuleNotFoundError as exc:
    if exc.name != "pysat":
        raise
    build = None


@unittest.skipIf(build is None, "python-sat is required")
class EssentialWitnessTests(unittest.TestCase):
    def test_essential_requires_separation(self):
        with self.assertRaisesRegex(ValueError, "require separation"):
            build(7, 5, essential=True, separation=False)


if __name__ == "__main__":
    unittest.main()
