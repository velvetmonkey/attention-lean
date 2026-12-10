# maj7 five-witness SAT attempt (2026-12-08)

**Result: open.** Seven single-core solver runs were stopped without SAT or
UNSAT. The face and essential-witness runs lasted 42 to 59 CPU-minutes; the
base runs lasted up to about two hours. The six-hour ceiling was not exhausted; all
solvers were still exploring when interrupted. No maj7 certificate was
completed, and the Lean bracket `[5, 6]` is unchanged.

The encoding in `scripts/maj7_witness_sat.py` uses at most seven distinct
decision-list rules per witness and requires a differing witness on every
opposite-majority pair. Its added restrictions are consequences of
`maj7_five_witness_sign_purity`, `maj7_no_shared_face_pair`, and, for the
essential-witness variant, `maj7_no_four_fixable_witnesses`. No coordinate,
sign, witness-order, or output-polarity representative is fixed.

| Formula | Variables | Clauses | SHA-256 |
| --- | ---: | ---: | --- |
| Base | 31,040 | 170,834 | `264123175e97f450ba1e6c5fba9dacf24d8231f20233a23a6493c72fe708b69c` |
| Full face constraints | 31,180 | 180,634 | `706b4dc33ef2bb9e6ba73a2d10465e7d912477b07c3d90a5eb436af361f8aa20` |
| Faces and essential witnesses | 51,660 | 283,039 | `3981e3c8aa99bf238411154ef25285c0e418ab44323de5a3d856becc384b20f1` |

All hard controls passed: decision-list counts `2, 4, 14, 96, 1050` for
`n = 0..4` matched the prior script. For `n = 1..4`, the projected outputs of
the SAT encoding also equal the direct subcube truth-table sets. Maj7/6 and
maj5/4 returned SAT and passed the independent
subcube and aggregator checker; maj5/3 returned UNSAT in 201,441 conflicts.
The checker rejected a five-tuple containing three-bit parity as non-Fixable.
It also rejected a changed maj7/6 SAT tuple with exactly one opposite-majority
collision, at `(14, 15)`. A separate
15,444,941-byte binary DRAT certificate for maj5/3 was verified by
`drat-trim` in 9.129 seconds. Regenerate its exact 2,028-variable,
10,762-clause CNF with:

```sh
python3 scripts/maj7_witness_sat.py --mode maj5-control --cnf maj5-control.cnf
sha256sum maj5-control.cnf
```

The CNF SHA-256 is `0f65f55bef0cad6bb6d917fb9cbbf92a8376d33bb064ccb3441e9be49a177d18`.
The maj7/5-only strong face and essential-witness clauses have a positive
control: five witnesses computing `x_i OR (x_5 AND x_6)` for `i = 0..4`
satisfy both families with global separation omitted. Three negative tuples
are SAT under the base formula and UNSAT when, respectively, sign purity,
no-shared-face, or essential-witness constraints are enabled. Removing either
constraint family or its tested subclauses makes `--mode strong-control` fail;
the full `--mode controls` runs it.

| Run | Wall/CPU time | Conflicts | Decisions | Propagations |
| --- | ---: | ---: | ---: | ---: |
| Base CaDiCaL 195 | 2h wall; last checkpoint 7,041s | 16,000,023 | 37,216,712 | 5,401,955,143 |
| Base Kissat 4.0.4 | 6,829s CPU | 32,024,914 | 80,354,243 | 8,162,417,440 |
| Base Kissat `--sat` | 5,431s CPU | 36,276,540 | 54,980,854 | 9,442,193,442 |
| Face CaDiCaL 195 | last checkpoint 3,523s | 10,000,006 | 21,902,162 | 3,347,092,577 |
| Face Kissat `--unsat` | 3,501s CPU | 13,361,964 | 53,749,367 | 3,188,969,188 |
| Face Kissat `--sat` | 3,364s CPU | 24,404,112 | 37,600,823 | 6,186,174,823 |
| Essential Kissat `--unsat` | 2,505s CPU | 5,371,315 | 28,984,870 | 15,647,740,470 |

CaDiCaL's counters are its last completed million-conflict checkpoints;
Kissat printed final counters when interrupted. The partial maj7 DRAT
streams are **not certificates** and were not checked. No Lean source or
README claim changed.

Next attack: prove the relevant coordinate, witness-order, and output-polarity
symmetries in Lean before adding any canonical representative to the SAT
encoding; then rerun the six-hour bound. An independent exact-head review from
a different model family is the next PR gate.
