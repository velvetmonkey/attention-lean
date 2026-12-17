#!/usr/bin/env python3
"""Exhaustive finite control for the Section 3 majority construction."""

from itertools import product


def check_width(n: int) -> None:
    m = (n - 1) // 2
    for bits in product((False, True), repeat=n):
        y, *xs = bits
        outputs = [
            xs[i] or (y and all(xs[:i]))
            for i in range(2 * m)
        ]
        readout = sum(outputs) >= m + 1
        majority = sum(bits) >= m + 1
        if readout != majority:
            raise AssertionError(f"n={n}, bits={bits}, outputs={outputs}")
    print(f"PASS: n={n}, {2**n} inputs")


if __name__ == "__main__":
    for width in (5, 7, 9):
        check_width(width)
