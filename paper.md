# Witness Separation for Hard and Soft Attention over Boolean Cubes: A Machine-Checked Expressivity Theory in Lean 4

Ben Cassie  
Independent Researcher  
bencassie@outlook.com  
ORCID: 0009-0004-1899-7627

Published on Zenodo. DOI: 10.5281/zenodo.21188380.

**Version note.** This paper describes the archived Lean/Mathlib v4.28.0 snapshot at version DOI 10.5281/zenodo.21298767 (commit `f8dc423`). Its toolchain, build, module-count, and axiom-name statements refer to that snapshot. For the current v4.36.0 checkout and its generated `native_decide` axiom names, see `REPRODUCING.md` and `AttentionLean/AxiomsDirty.lean`.

## Abstract

We present `attention-lean`, a Lean 4 / Mathlib library for a fixed-query, position-local Boolean hard-attention model over finite Boolean cubes. A head uses smallest-index tie-breaking and a Boolean thresholded value. In this model, single-head output functions are exactly literal decision lists (`head_output_iff_fixable`, `fixable_iff_dl`). The lower-bound engine is *witness separation*: every hard-head output is a `Fixable` witness, and a collision on inputs with different target values rules out every aggregator. Define $k_{\mathrm{DL}}(f)$ as the least number of literal decision-list features whose outputs determine $f$ under an arbitrary Boolean aggregator. We prove $k_{\mathrm{DL}}(\mathrm{maj}_5)=4$, above certificate complexity 3, and $k_{\mathrm{DL}}(\mathrm{maj}_n)\ge(n+3)/2$ for every odd $n\ge5$. Lean proves $k_{\mathrm{DL}}(\mathrm{maj}_7)\in[5,6]$; exactly six is conditional on an external five-witness UNSAT result. For parity, $k_{\mathrm{DL}}(\mathrm{parity}_n)=n$, while affine hard-attention readouts need at least $n$ heads and admit a $2^{n-1}$-head construction; the exact affine count at $n=3$ is four. A separate theorem (`softmax_margin_realizes_dl`) realizes each decision-list output with finite-temperature softmax on its score tables when $(\lvert\mathrm{card}\rvert-1)e^{-\beta}<1$. It transfers positive constructions under this margin, not hard-model lower bounds or class equality. The headline results are kernel-checked with pinned axiom footprints.

## 1. Introduction

Attention-based architectures dominate applied machine learning, and a growing theory literature asks what individual attention layers can and cannot compute. This paper contributes a small, fully machine-checked corner of that programme: exact head-count bounds for a *specific, deliberately narrow* model — single-layer, unique-argmax ("hard") attention over fixed-length Boolean inputs, with per-head Boolean outputs combined by a thresholded affine readout.

The scope caveat comes first, because the temptation to over-read such results is real. Nothing in this paper is a statement about transformers as deployed. We do reach soft (finite-temperature softmax) attention, but only at the level of Boolean outputs in a positive-margin regime (Section 6); exact soft-attention values, multiple layers, positional encodings beyond the token embedding, numerical precision, and learned behaviour are all out of scope. When we write "majority on five bits requires four heads," the claim is a theorem about the model of Section 2 and nothing larger. What the narrowness buys is completeness: within the model, the bounds are exact, the expressivity class of a single head is characterised exactly, and every claim is checked by the Lean kernel down to a fixed three-axiom footprint.

The library's contributions:

1. **Two bridge theorems** (Section 6). A head in the position-local Boolean hard-attention model computes exactly a literal decision list (`head_output_iff_fixable`, `fixable_iff_dl`). Softmax over a decision list's score tables reproduces its Boolean output above a positive margin (`softmax_margin_realizes_dl`). This is a positive construction only.
2. **A witness separation engine** (Section 3). Head outputs are `Fixable` witnesses; targets that separate inputs on which all witnesses collide are not computable by *any* aggregator, thresholded-affine or otherwise. Computability by $k$ witnesses is characterised as refinement of the target by the joint witness map.
3. **Parity bounds** (Section 4). The decision-list feature number for parity on $n$ bits is $n$. An affine hard-attention readout needs at least $n$ heads and admits a $2^{n-1}$-head construction. At $n=3$ its exact count is four.
4. **Majority and the odd ladder** (Section 5). The decision-list feature number for five-bit majority is four, above certificate complexity three; the lower bound extends to $k_{\mathrm{DL}}(\mathrm{maj}_n) \ge (n+3)/2$ for every odd $n \ge 5$ (`maj_odd_ladder`). Lean proves the `kw` and `kh_any` bracket $[5,6]$ for $\mathrm{maj}_7$. Exactly six is conditional on external five-witness UNSAT.
5. **A verified artifact** (Sections 7–8) with a compile-time axiom gate and an explicit clean/dirty tier separation.

Because $k$-head computability under arbitrary aggregators coincides with $k$-witness computability (Section 6), the majority separations transfer from witnesses to heads: $k_{\mathrm{heads}}(\mathrm{maj}_5) = 4$.

## 2. The model

The model lives in `AttentionLean/Defs.lean`. A head over $n$ Boolean positions with internal dimension $d$ is a structure of real score matrices, a query vector, a token embedding, a value-projection vector, and an affine readout:

```lean
structure HardAttentionHead (n d : ℕ) where
  W_Q : Matrix (Fin d) (Fin d) ℝ
  W_K : Matrix (Fin d) (Fin d) ℝ
  query : Fin d → ℝ
  tok : Fin n → Bool → (Fin d → ℝ)
  W_V : Fin d → ℝ
  readout_w : ℝ
  readout_b : ℝ
```

On input $x : \mathrm{Fin}\ n \to \mathrm{Bool}$, the attention score at position $i$ is $\langle W_Q q,\ W_K\,\mathrm{tok}(i, x_i)\rangle$. The score is *position-local*: it depends only on the pair $(i, x_i)$, a fact recorded once as `attentionScore_eq_scoreVal` and used everywhere. The head attends to the argmax position, with ties broken to the smallest index (`argmaxScore`); it reads the value $\langle W_V, \mathrm{tok}\rangle$ at the winner and thresholds an affine function of it, giving a Boolean output `headOutput`. A family of $k$ heads computes a target $T$ through a thresholded affine readout when

$$\left[\textstyle\sum_i w_i \cdot [\mathrm{headOutput}(h_i, x)] + b > 0\right] = T(x) \quad \text{for all } x.$$

The combinatorial abstraction that drives all lower bounds is the following property of Boolean functions (`Fixable`, in `ParityN.lean`). A *subcube* is a partial assignment $\rho : \mathrm{Fin}\ n \to \mathrm{Option\ Bool}$; membership `memCube ρ x` says $x$ matches every pinned coordinate. A function $f$ is *fixable* when on every subcube some non-excluded literal forces it:

```lean
def Fixable (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ ρ, ∃ i b, ρ i ≠ some (!b) ∧
    ∃ c, ∀ x, memCube ρ x → x i = b → f x = c
```

The connection to the model is `headOutput_fixable`: **every head output is fixable**. On any subcube, among the literals not excluded by the pins, the one with maximal score (ties to the smallest index) pins the argmax; fixing that literal makes the head constant on the restricted subcube. This is where the model's structure — position-local scores plus deterministic argmax — enters, and it is the only place it needs to enter: everything downstream is combinatorics of fixable functions.

We write $k_{\mathrm{DL}}(T)$, also called `kw` in the library, for the least number of literal decision-list features $w_i$ such that $T=g(w_1,\dots,w_k)$ for an arbitrary Boolean aggregator $g$. The Lean normal form identifies these features with `Fixable` witnesses. Rivest's 1987 $k$-DL measures conjunction width within one decision list; it does not count lists. We make no priority claim for the majority values here and do not claim equivalence with nested canalization. For hard heads, `kh_any` equals `kw`; `kh_aff` counts heads under a thresholded affine readout and can be larger.

## 3. Witness separation: the spine

The reusable core of every lower bound is one observation (`witness_separation_fails`, in `WitnessSeparation.lean`): if two inputs $x, y$ receive the same value from *every* witness but different values from the target, then no aggregator computes the target — the aggregator sees identical arguments and must answer identically. The statement is fully generic (arbitrary state, value and output types) and its axiom footprint is `Quot.sound` alone.

The companion characterisation (`witness_computable_iff_refines`, in `WitnessTheory.lean`) says the collision obstruction is the *only* obstruction: a target is computable from witnesses $w_1,\dots,w_k$ by some aggregator if and only if the joint witness map $x \mapsto (w_1(x),\dots,w_k(x))$ *refines* $T$, i.e. equal joint labels force equal target values. Non-computability is thus always witnessed by a concrete collision pair (`witness_separation_fails_of_char`). All the ladder's lower bounds are instances of one recipe: use fixability to build a subcube on which every witness is constant while the target is not, then exhibit the collision.

The instrument for building such subcubes is a pinning induction (`fixable_pin_list`): processing $k$ fixable witnesses costs at most $k$ pinned coordinates — each witness's forcing literal is pinned in turn, and literals already pinned cost nothing. A quantitative companion, the counting bound `witness_counting_bound`, bounds the image cardinality of a $k$-witness map, but plays no role in the head bounds; we state it for completeness of the theory and to record honestly that counting alone does not recover any of the bounds below.

## 4. Parity

Parity on $n$ bits (`parityN`) is *everywhere sensitive*: flipping any coordinate anywhere flips the value. The general lower bound (`fixable_witnesses_lower_bound`) says an everywhere-sensitive target needs at least $n$ fixable witnesses: with $k < n$ witnesses, the pinning induction leaves a free coordinate, whose flip toggles parity inside a subcube on which every witness is constant — a collision. Composed with `headOutput_fixable` and the readout-as-aggregator observation, this yields the head bound `parityN_requires_N_heads`:

**Theorem (parity lower bound).** For every $n$ and $k < n$, no $k$ hard-attention heads with a thresholded affine readout compute parity on $n$ bits.

`parityN_requires_N_heads_of_witness_theory` records the same statement factored through the witness theory, so that the head bound is literally an instance of the fixable-witness bound.

The bound depends on fixability. On the upper side, `parityN_achievable_with_exp_heads` constructs $2^{n-1}$ indicator heads (one per odd point; `indicatorHead`) computing parity through a linear-threshold readout, and `parity2_achievable_with_two_heads` closes $n = 2$ exactly. At $n = 3$ the library proves the exact affine head count is four: `parity3_not_achievable_with_three_heads` is a structural proof on the clean tier, paired with an explicit four-head construction in `parity3_head_complexity_four`. The decision-list feature number is exactly $n$ (`parityN_witness_number_exact`, using dictator witnesses and a parity aggregator). Thus `kw(parity_n) = kh_any(parity_n) = n`, while `kh_aff(parity₃) = 4`.

## 5. Majority and certificate complexity

Majority is not everywhere sensitive, so the parity engine does not apply — deliberately so; the interest of majority is that it probes which measure actually governs the witness number. The certificate-style bound (`fixable_witnesses_lower_bound_of_nonconstant` instantiated as `maj_needs_half_fixable_witnesses`) shows that if a target is non-constant on every subcube with at most $k$ pins, it needs more than $k$ fixable witnesses; majority on $n$ bits is non-constant on every subcube with $2k < n$ pins (`maj_nonconstant_on_small_subcubes`), giving $k(\mathrm{maj}_n) > n/2$. A restriction-embedding rung (`restriction_embedding_lower_bound`, with crux `fixable_restrict`: fixability survives restriction) extends the ladder past everywhere-sensitivity: inner product modulo two on $2m$ bits needs $m$ witnesses (`ip2_needs_m_fixable_witnesses`) although it is not everywhere sensitive, and the bound is exact (`ip2_witness_number_exact`).

For three-bit majority, $k_{\mathrm{DL}}(\mathrm{maj}_3)=2$ (`maj3_witness_number_exact`), matching the size of a smallest certificate. For $\mathrm{maj}_5$, three agreeing votes certify the value, so the certificate measure gives only $k_{\mathrm{DL}}\ge3$.

**Theorem (majority gap).** `maj5_witness_number_exact`: four fixable witnesses and an aggregator compute strict majority on five bits (`maj5_computable_by_four_fixable`, with the explicit witnesses $w_1 = x_0 \wedge (x_1 \vee x_3 \vee (x_2 \wedge x_4))$ and its three mates, and aggregator $(v_0 \wedge v_1) \vee v_2 \vee v_3$; the equality is a kernel `decide` over the 32 cube points, `maj5_eq_four_witness_combination`), and no three fixable witnesses compute it under any aggregator (`maj5_no_three_fixable_witnesses`). Hence $k_{\mathrm{DL}}(\mathrm{maj}_5)=4>3$: the decision-list feature number differs from certificate complexity here.

The lower half is the deepest proof in the library, and its architecture is worth recording. A structural reduction (`maj5_reduction`) first shows any three fixable witnesses computing $\mathrm{maj}_5$ carry constancy half-cubes whose signed directions are pairwise distinct, with unanimous signs whenever the directions are pairwise distinct — killing outright the configurations where two witnesses share a signed direction (`maj5_shared_face_kill`) or three distinct directions carry mixed signs (`maj5_mixed_signs_kill`). Two configurations survive. Both are dispatched through a classification theorem for the faces they force: any fixable pair of functions refining the four-bit threshold $T_2^4$ (at least two of four) is one of exactly 24 catalog pairs (`T2_refining_pair_classified`), and dually for $T_3^4$ (`T3_refining_pair_classified`); the catalog cardinalities are themselves kernel facts (`catalog_card`, `catalog3_card`). With the catalogs available, the surviving witnesses become piecewise-catalog functions of finitely many parameters, and kernel `decide`s over those parameter spaces finish both cases: in the shared-direction configuration the doubly-classified third witness is unfixable for *all* 2,880 parameter choices, and in the distinct-direction configuration each witness is either unfixable or lands on an explicit sixteen-entry exceptional list per sign — and the three exceptional lists are mutually incompatible on the face subsets a genuine triple must share.

Methodologically, the case analysis was *designed* against an exhaustive search, `maj5_witness_search.py` under `scripts/`, whose positive controls reproduce $|\mathrm{Fixable}(3)| = 96$ — also a kernel fact, `card_fixable3` — and the known $\mathrm{maj}_3$ constructions) and then *re-verified in the kernel*: every count the search produced is re-established by a `decide` inside the Lean proof, so the search is corroboration, not evidence. One count remains script-only and we flag it as such: the total $|\mathrm{Fixable}(4)| = 1050$ is beyond kernel-`decide` range (it quantifies a $2^{16}$-function space against an 81-subcube test) and is *not* used by any theorem.

Underlying the catalog classification is a normal form of independent interest (`fixable_iff_dl`, in `FixableNormalForm.lean`): a function is fixable if and only if it is computed by a decision list — a chain of single-literal tests with constant outputs and a constant default. The forward direction extracts the forcing literal at the empty restriction and recurses through `fixable_update_restrict` (pinning one coordinate of a fixable function is fixable); the reverse pins the head literal or transfers the tail's.

**The gap extends to an infinite family.** The $\mathrm{maj}_5$ result is the base case of `maj_odd_ladder` in `WitnessMaj7Lower.lean`: for every odd $n\ge5$, strict majority needs at least $(n+3)/2$ fixable witnesses, one more than the certificate bound $\lceil n/2\rceil$. A balanced double pin (`maj_witness_descent`) makes one witness constant and reduces majority by two bits while keeping the other witnesses fixable (`fixable_restrict`). Lean proves no four hard heads under any aggregator compute $\mathrm{maj}_7$ (`maj7_requires_five_heads`), while an explicit six-head construction gives `kw(maj₇) = kh_any(maj₇)` in $[5,6]$ (`maj7_head_bracket_tight`). Exactly six is conditional on the external five-witness UNSAT result; Lean alone proves the bracket.

## 6. The bridge theorems: combinatorial, and hard-to-soft

The final theory drop closes the loop between the combinatorial witness theory and the attention model, in both directions (`DecisionListHeads.lean`).

**Theorem (bridge).** `head_output_iff_fixable`: a Boolean function on $n$ bits is the output function of some hard-attention head if and only if it is fixable — equivalently, by `fixable_iff_dl`, if and only if it is a decision list. Moreover internal dimension two always suffices for the forward direction.

The construction (`dl_realizable_by_head`, via `priorityDL_realizable`) realises any decision list as a *table head*: identity score matrices, coordinate-projection query and value vectors, and a token embedding carrying a (score, read) pair per literal (`tableHeadN`, generalising the concrete heads of `WitnessMaj5HeadsExact.lean`). The list's literals receive strictly decreasing positive scores in list order; unlisted and complementary literals fall through to score zero and read the default. On any input the argmax lands on the first live listed literal, or — when the whole list misses — on the score-zero tie broken to position zero, whose read is the default. The fall-through tables make well-formedness side conditions unnecessary: duplicated or dead literals resolve identically in the evaluator and in the argmax, both taking the first occurrence.

Two consequences. First, for *arbitrary* aggregators the head and witness pictures coincide exactly (`heads_computability_iff_fixable_witnesses`): a target is computable by $k$ heads and an aggregator iff it is computable by $k$ fixable witnesses and an aggregator. Every witness upper bound transfers to heads at dimension two, and every head lower bound may be proved purely in witness space. Second — the caveat, stated here exactly as in the theorem documentation — with a thresholded *affine* readout on the head side, upper bounds transfer only when the witness-side aggregator is itself threshold-affine: arbitrary aggregators are strictly more general than affine readouts, as the parity case already shows ($n$ dictator witnesses compute parity through the XOR aggregator, which no affine readout simulates at that head count).

For majority the aggregator $(v_0 \wedge v_1) \vee v_2 \vee v_3$ *is* threshold-affine ($v_0 + v_1 + 2v_2 + 2v_3 > 3/2$), so exactness transfers all the way to the model:

**Theorem (head-level exactness).** `maj5_head_number_exact`: four hard-attention heads with a thresholded affine readout compute strict majority on five bits (`maj5_computable_by_four_heads`, the four decision-list heads `headW1_computes` … `headW4_computes`), and three cannot (`maj5_requires_four_heads`, an instantiation of `maj5_no_three_fixable_witnesses` through `headOutput_fixable`). Witnessed non-vacuity accompanies the negative half: a concrete family of three indicator heads fails against every aggregator (`maj5_three_indicator_heads_fail`), and even the shipped construction's own first three witnesses cannot be completed by any aggregator (`maj5_first_three_witnesses_fail`).

So within the model, $k_{\mathrm{heads}}(\mathrm{maj}_5) = k(\mathrm{maj}_5) = 4$, strictly above the certificate complexity 3. As a piece of context we record without kernel backing: exhaustive (unformalised) computation of classical measures on the ladder's functions finds decision-tree rank, certificate complexity, sensitivity and block sensitivity all equal to 3 at $\mathrm{maj}_5$; the witness number's separation from all of them at a single five-bit function, with the sandwich $\mathrm{rank} = 3 < k = 4 < \mathrm{junta} = 5$, is what motivates the measure-theoretic reading of the result. Those comparison values are exhaustively computed but not formalised.

### From hard to soft: the softmax margin bridge

Everything above is stated for *hard* attention: the head attends to the argmax position. `SoftmaxMargin.lean` proves a positive construction: over a decision list's own score tables, finite-temperature softmax computes the same Boolean function under a positive margin.

**Theorem (hard-to-soft bridge).** `softmax_margin_realizes_dl`: for any priority decision list $P$ and any inverse temperature $\beta$ with $(\lvert\mathrm{card}\rvert - 1)\cdot e^{-\beta} < 1$, the thresholded soft read over $P$'s own score and read tables (`pscore`, `pread`) equals $P.\mathrm{eval}$ on every input, the soft-attention counterpart of the hard-attention realiser `priorityDL_realizable`. It rests on an abstract sign-agreement lemma (`softmax_margin_realizes_argmax_sign`): under a strictly positive score margin $\gamma$ around a winner, once $(\mathrm{card} - 1)\cdot e^{-\beta\gamma} < 1$ the thresholded soft read agrees with the winner's sign; finite decision lists supply the margin ($\gamma = 1$, from the integer priority scores).

The theorem proves Boolean-output threshold agreement at finite $\beta$ under a positive margin. It gives a softmax realization of each decision-list construction. It does not show that every softmax-head output is a decision list, transfer a hard-model lower bound, or equate `kw`, `kh_any`, or `kh_aff` with a softmax head count. The internal soft read is a convex mixture and need not equal the hard selected read. Rajaraman et al. (2026, [arXiv:2609.04046](https://arxiv.org/abs/2609.04046)) study head complexity in a different softmax model, so their counts cannot be substituted for these hard-model quantities.

## 7. The verified artifact

The library is 43 Lean modules, roughly 9,200 lines, developed against the pinned toolchain `leanprover/lean4:v4.28.0` with the matching Mathlib release.

**The clean tier and the gate.** Every headline theorem carries the axiom footprint `{propext, Classical.choice, Quot.sound}` or a subset (several tools are `propext`-only or axiom-free, e.g. the reindexing transport `fixable_reindex`). There is no `sorry` anywhere in the library, and no `native_decide` on the clean tier: all finite checks are kernel `decide`, including the heavy catalog and case-analysis decides of Sections 5–6. The guarantee is enforced at compile time rather than by inspection: `AttentionLean/Axioms.lean` pins 115 declarations with `#guard_msgs in #print axioms` assertions, and the `axiom_check` executable is in the Lake default targets, so a bare `lake build` fails if any pinned footprint drifts — including the appearance of `sorryAx` or `Lean.ofReduceBool` anywhere in a pinned theorem's dependency cone.

**The dirty tier, isolated by design.** Two early fixed-width results — `parity3_requires_three_heads` and `parity4_requires_four_heads` — were proved by `native_decide` enumeration over achievable head behaviours and therefore carry `Lean.ofReduceBool` and `Lean.trustCompiler`. They are deliberately quarantined: pinned with their full expected (dirty) footprints in the companion `AttentionLean/AxiomsDirty.lean`, which is built (and hence gated against `sorry` creep) by a bare `lake build`, but excluded from the clean gate and from every clean-tier proof path. The clean-tier parity-3 result of Section 4 supersedes the enumerated one at $n=3$ without touching it.

**Evidence artifacts.** The computational searches that guided the majority proof are committed under `scripts/` with their expected outputs documented, so the oracle-then-kernel workflow is reproducible: `maj5_witness_search.py` (the original exhaustive search) and `maj5_case_kill_oracle.py` (the case-kill design oracle whose every count is re-verified by kernel decides).

## 8. Methodology

The library was developed AI-assisted, and two disciplines from that workflow seem worth recording, in the spirit of the `kuramoto-lean` report.

**Check before cite.** Every API name — Mathlib lemma, project declaration — is verified by `#check` or `grep` against the sources before any proof or prose depends on it, and every new theorem's axiom footprint is probed with `#print axioms` *before* its expected footprint is pinned in the gate. Pinned footprints are never guessed; the pin records an observed fact. The same rule governed this paper: every theorem name cited above was grepped against the frozen sources at commit time.

**Freeze before prove.** Each module's headline statements were frozen in its docstring before proof work began, with explicit honest-stop clauses: when a target was refuted (an early conjecture that three heads compute three-bit parity died against the achievability search) or out of reach in a work window, the frozen text records the negative or the open boundary rather than a weakened substitute. Oracle-guided finite case analyses were validated against positive controls (known constructions, known cardinalities) before any Lean was written, then re-verified in the kernel so that no theorem depends on a script.

## 9. Related work

On the theory side, Hahn (2020) studies limitations of self-attention for formal languages and counting. Merrill, Sabharwal and collaborators (2021 to 2023) give circuit-complexity bounds for broader attention models. Angluin, Chiang and colleagues (2022 to 2023) study unique hard attention in formal-language terms. Our results concern finite Boolean functions in the position-local hard model defined in Section 2. Rajaraman, Sundaram and Tesfaye (2026, [arXiv:2609.04046](https://arxiv.org/abs/2609.04046)) study softmax head complexity in a different model. Viswanathan et al. (2026, [arXiv:2610.25341](https://arxiv.org/abs/2610.25341)) already formalise one-layer attention expressivity in Lean, also for a different model. Rivest's [1987 decision-list paper](https://people.csail.mit.edu/rivest/pubs/Riv87b.pdf) uses $k$-DL for conjunction width in one list. Our $k_{\mathrm{DL}}$ counts literal decision-list features under an arbitrary Boolean aggregator. We make no priority claim for its values at $\mathrm{maj}_5$ or $\mathrm{maj}_7$ and do not identify the feature class with nested canalization.

## 10. Limitations and future work

The model has one layer, position-local scores, smallest-index tie-breaking, Boolean per-head outputs, and either an arbitrary Boolean aggregator or a thresholded affine readout as stated for each result. Soft attention enters only through the positive margin construction in Section 6. The tie-breaking convention is needed for the hard-head normal form. Lean proves only `kw(maj₇) = kh_any(maj₇) ∈ [5,6]`; exactly six is conditional on external five-witness UNSAT. The odd ladder has lower bounds, while exact values past five bits remain open in Lean. No `kh_aff(maj₇)` upper bound is proved here. Other open questions concern the gap between decision-list feature number and decision-tree rank, and the head counts in broader attention models.

## 11. Conclusion

Within the position-local Boolean hard-attention model, the library proves that one head computes exactly a literal decision list. It gives a witness-separation method and proves `kw(parity_n) = kh_any(parity_n) = n`, `kh_aff(parity₃) = 4`, and `kw(maj₅) = kh_any(maj₅) = kh_aff(maj₅) = 4`. Lean proves `kw(maj₇) = kh_any(maj₇)` lies in $[5,6]$; exactly six needs the external five-witness UNSAT result. A separate softmax margin theorem realizes positive decision-list constructions. It does not extend the hard lower bounds or class equality to softmax.

## Artifact availability

Source: `github.com/velvetmonkey/attention-lean` (Zenodo deposit DOI: 10.5281/zenodo.21188380). Build: `lake build` with `elan`-pinned `leanprover/lean4:v4.28.0`; the axiom gate runs as part of the default targets and via `lake exe axiom_check`. This paper: `bash build-pdf.sh` (pandoc + tectonic + JuliaMono).
