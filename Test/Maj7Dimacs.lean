/- SPDX-License-Identifier: MIT -/
import AttentionLean.Maj7SAT.Formula

/-- Print the actual numbered formula used by the encoding theorem. -/
def main : IO Unit := IO.print Maj7SAT.frozenCNF.dimacs
