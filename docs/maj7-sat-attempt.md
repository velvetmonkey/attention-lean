# maj7 five-witness SAT attempt (2026-12-08)

**Original run: open; see the follow-up below.** Seven single-core solver runs were stopped without SAT or
UNSAT. The face and essential-witness runs lasted 42 to 59 CPU-minutes; the
base runs lasted up to about two hours. The six-hour ceiling was not exhausted; all
solvers were still exploring when interrupted. No maj7 certificate was
completed, and the Lean bracket `[5, 6]` is unchanged.

The encoding in `scripts/maj7_witness_sat.py` uses at most seven distinct
decision-list rules per witness and requires a differing witness on every
opposite-majority pair. Every maj7/5 row below, including "Base", already
includes a common first-literal sign and distinct first variables; "Base"
means no additional full-face or essential-witness clauses. Those two
restrictions are consequences of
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
.venv/bin/python scripts/maj7_witness_sat.py --mode maj5-control --cnf maj5-control.cnf
sha256sum maj5-control.cnf
```

Create `.venv` and install the pinned `python-sat` version using the follow-up
recipe below before running this control.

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

## Follow-up (2026-12-09)

Decision: improve the encoding instead of extending the original solver runs.
A separate frozen run has now used that approach. Its
maj7/5 CNF (31,552 variables, 173,901 clauses; SHA-256
`48363701e52db30b75c51af6a7937182c6b6c5b39cf7b2a5b5d601a95949765d`)
adds witness-order, input-coordinate, and global-complement symmetry clauses.
The proof run used `scripts/maj7_witness_sat_sb.py` from commit `24b7ca5` at SHA-256
`e15c9e80ec99af6906ed2d52c3ae3813215ba8a768102542ee925b367551b8fa`.
The current script has SHA-256
`b9207b5cc99f392f6a770c6c5707658f5aa6975c919ce7ff11a183a0b47c5a71`:
it adds a guard against requesting essential-witness clauses without
separation. The default `build(7, 5)` path is unchanged and produces the same
CNF hash.
From the repository root, regenerate the DIMACS without starting a solver:

```sh
python3 -m venv .venv
.venv/bin/python -m pip install 'python-sat==1.9.dev26'
PYTHONPATH=scripts .venv/bin/python -c 'from maj7_witness_sat_sb import build; build(7, 5)[0].to_file("maj7-nightfix.cnf")'
sha256sum scripts/maj7_witness_sat_sb.py maj7-nightfix.cnf
```

The frozen run used `python-sat 1.9.dev26`. The recipe produces the current
source hash and the frozen CNF hash above.

The full controls passed before launch, including the projected Fixable counts,
both planted rejections, maj7/6 and maj5/4 SAT, and maj5/3 UNSAT. The frozen
source and CNF hashes now have an in-repo recipe.

CaDiCaL 195 and Kissat 4.0.4 both returned **UNSAT** on that same CNF. Their
binary DRAT certificates are 1,333,005,473 and 2,036,516,760 bytes, with
SHA-256 hashes `b43432fd850296f62f6d36d8a0dc6d83d72548d14566e8e4b8080668780e1490`
and `452bae324ecd807f516c132b5ee3a08c31a3174ce76c80d8b86b8b2e69170470`.
Independent `drat-trim` checks exited 0 and printed `s VERIFIED`. Their
normalized log excerpts, proof sizes and hashes, exit codes, and the
contradictory run markers are recorded in
[`maj7-nightfix-proofcheck.txt`](maj7-nightfix-proofcheck.txt).

That dated transcript describes archive access at the time of the run. Its
"not public yet" and private-archive statements are obsolete: the CNF and
both compressed certificates are now public at
[DOI 10.5281/zenodo.25203366](https://doi.org/10.5281/zenodo.25203366).

The run's own verification markers say failure because its parser expected
`s VERIFIED` at the start of a line, but `drat-trim` preceded it with a
carriage return. The exit codes and raw logs were checked in the original run.
The two certificates are available from the public DOI record below.

### Replay the public DRAT certificates

The [public Zenodo record](https://doi.org/10.5281/zenodo.25203366) contains
the frozen CNF, both compressed certificates, SHA-256 manifests, and the
recorded proofcheck logs. The download is 1,318,886,282 bytes (about 1.32 GB).
Allow at least 6 GB of free disk space for the downloads, decompressed proofs,
tools, and logs. The recorded checks took about 63 and 30 minutes, so allow
roughly 90 minutes for both, plus download and decompression time.

Run this block from the repository root with `curl`, `sha256sum`, `zstd`,
`git`, a C compiler, and `make` installed. It keeps downloads under
`.solver-tools/maj7-drat-public`. The fixed hash first authenticates the
downloaded bundle manifest. That manifest checks every published file,
including `SHA256SUMS.raw`; the raw manifest then checks the decompressed
certificates. The CNF hash is the existing repository pin above.

```sh
set -e
mkdir -p .solver-tools/maj7-drat-public
cd .solver-tools/maj7-drat-public
for file in SHA256SUMS.bundle SHA256SUMS.raw README.md zenodo-metadata.json \
  maj7nightfix1209.cnf maj7nightfix1209-cadical.drat.zst \
  maj7nightfix1209-kissat.drat.zst \
  maj7nightfix1209-cadical-proofcheck.log \
  maj7nightfix1209-kissat-proofcheck.log; do
  curl -fL --retry 5 -o "$file" \
    "https://zenodo.org/api/records/25203366/files/$file/content"
done
printf '%s\n' '753b902db5fdada7a593a26cd99295f8d92bd1aff00bb6223199d7679f8a5612  SHA256SUMS.bundle' \
  | nice -n 19 sha256sum -c -
nice -n 19 sha256sum -c SHA256SUMS.bundle
nice -n 19 zstd -d maj7nightfix1209-cadical.drat.zst
nice -n 19 zstd -d maj7nightfix1209-kissat.drat.zst
nice -n 19 sha256sum -c SHA256SUMS.raw
git clone https://github.com/marijnheule/drat-trim.git drat-trim
git -C drat-trim checkout 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
nice -n 19 make -C drat-trim drat-trim
nice -n 19 drat-trim/drat-trim maj7nightfix1209.cnf maj7nightfix1209-cadical.drat > cadical-proofcheck.log 2>&1
nice -n 19 drat-trim/drat-trim maj7nightfix1209.cnf maj7nightfix1209-kissat.drat > kissat-proofcheck.log 2>&1
tr '\r' '\n' < cadical-proofcheck.log | grep -Fx 's VERIFIED'
tr '\r' '\n' < kissat-proofcheck.log | grep -Fx 's VERIFIED'
```

Both `drat-trim` commands must exit 0 and print `s VERIFIED` in their
normalized logs. The recorded verification times were 3784.683 seconds
(about 63 minutes) for CaDiCaL and 1827.732 seconds (about 30 minutes) for
Kissat. Lean does not check these external certificates; the unconditional
kernel bracket remains `[5, 6]`.

## Lean encoding proof (2026-12-13)

`Maj7SAT.encoding_iff` in
[`Correctness.lean`](../AttentionLean/Maj7SAT/Correctness.lean) equates
satisfiability of the numbered `Std.Sat.CNF Nat` with the existence of five
fixable witnesses and a Boolean aggregator for strict majority on seven bits.
It needs no UNSAT hypothesis.

* From witnesses to SAT, [the normal form](../AttentionLean/Maj7SAT/NormalForm.lean)
  gives each witness seven distinct tests, choosing an unused coordinate
  when the remaining function is constant. Sign purity and no shared face
  give five distinct first coordinates with one tested bit. A permutation
  moves them into 0 through 4. Complementing the inputs if needed makes
  the common bit false and preserves opposite labels. Sorting the resulting
  tables preserves separation. The assignment includes all suffix values,
  differences and prefix equality flags.
* From SAT to witnesses, the selected tests and default determine the output
  by backward induction. Decision lists are fixable. Separation makes the
  target constant on each witness signature, which gives the aggregator.

[`Result.lean`](../AttentionLean/Maj7SAT/Result.lean) proves that the least
witness count and the least head count are both six **conditional on**
`Maj7SAT.ExternalDRATUnsat`. This explicit theorem argument says that
`Maj7SAT.frozenCNF` is unsatisfiable. The certificate digests identify the
external evidence. Lean has not checked either certificate. The unconditional
kernel bracket remains `[5, 6]`.

To compare the formula in the theorem with the frozen Python output, first
generate `maj7-nightfix.cnf` as above, then run

```sh
lake build AttentionLean.Maj7SAT.Result
lake env lean --run Test/Maj7Dimacs.lean > .lake/maj7-lean.cnf
cmp .lake/maj7-lean.cnf maj7-nightfix.cnf
sha256sum .lake/maj7-lean.cnf
```

[The generator](../AttentionLean/Maj7SAT/Formula.lean) uses zero-based
variable numbers and proves their injectivity. Lean's DIMACS printer adds
one. The byte comparison checks the external file boundary, including the
order and polarity of all literals.
