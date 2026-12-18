# Majority needs nearly one Boolean hard-attention head per input bit

Ben Cassie  
Independent Researcher  
bencassie@outlook.com  
ORCID: 0009-0004-1899-7627

Manuscript version: 17 December 2026. Pinned source: [commit ac56ac6ee1f01cb474d4072dd30da3c3079b1405](https://github.com/velvetmonkey/attention-lean/tree/ac56ac6ee1f01cb474d4072dd30da3c3079b1405). Manuscript licence: CC BY 4.0. Repository code licence: MIT.

## Abstract

We study exact computation of strict majority on an odd number $n$ of Boolean positions by one layer of unique hard attention. The query is fixed; a position's score and value depend only on its index and input bit; each head returns one Boolean value; and the final readout may be any Boolean function. In this model, a head output is exactly a literal decision list. We prove that, for every odd $n\ge5$, at least $n-3$ heads are necessary and give a construction with $n-1$ heads. Both bounds, including the $31$-bit consequence of at least $28$ heads, have Lean 4 proofs. The bounds leave the exact head count open. They apply to the stated finite Boolean model, not to deployed or trained transformers.

## 1. Problem and scope

How many one-bit observations from independent hard-attention heads suffice to decide a majority vote? This is a finite-width resource question. A uniform complexity-class result about languages of all lengths does not give the head count at a particular width. Conversely, an $n$-dependent family of $n-1$ heads does not recognize majority with one fixed number of heads across every length.

We fix $n$ and write $x=(x_0,\ldots,x_{n-1})\in\lbrace 0,1\rbrace^n$. Strict majority is

$$\mathrm{Maj}_n(x)=1\quad\Longleftrightarrow\quad |x|>n/2.$$

For odd $n=2m+1$, this means $|x|\ge m+1$. Let $H(n)$ be the minimum number of heads in the model below whose Boolean outputs determine $\mathrm{Maj}_n$ through some Boolean readout. Our result is

> **Theorem.** For every odd $n\ge5$, $n-3\le H(n)\le n-1$. The lower bound and all-width upper construction are checked in Lean; Section 3 also gives the written upper proof. In particular, $H(31)\ge28$.

The lower bound excludes every family of at most $n-4$ heads, for any fixed internal dimension shared by the heads and every Boolean readout. It does not assert that $n-3$ heads suffice. The repository's earlier theorem `maj_odd_ladder` gives the lower bound $(n+3)/2$. The new $n-3$ bound is larger only from $n=11$: at $n=5,7,9,11,31$ the two values are respectively $(4,2)$, $(5,4)$, $(6,6)$, $(7,8)$, and $(17,28)$. At five bits the repository separately proves that four heads are necessary and sufficient. At seven bits Lean gives a $[5,6]$ bracket; a reported external five-witness UNSAT result suggests exactly six, but is not a Lean theorem and its certificate is absent from the pinned source tree. These small-width results are consistent with the new general bound but are stronger where indicated.

### The attention model

A head has a fixed query. For each position $i$ and Boolean value $b$, its score and read value are real numbers $s(i,b)$ and $v(i,b)$ obtained from fixed matrices and a position-and-bit token embedding. On input $x$, the head selects a position with maximal $s(i,x_i)$, breaking ties by the least index. It applies an affine threshold to $v(i,x_i)$ at the selected position and emits **one Boolean bit**. The $k$ head bits are passed to an **arbitrary Boolean readout** $A:\lbrace 0,1\rbrace^k\to\lbrace 0,1\rbrace$. This is the model of `HardAttentionHead`, `headOutput`, and `maj` in the library. It is one layer, with a fixed query and position-local score and value tables. It does not let a head return the winning position, the unthresholded value, or a vector of values.

The fixed query and locality are substantive restrictions. If a score could depend on the whole input, it could simply encode majority. The arbitrary final readout strengthens the lower bound: any restricted readout, including a threshold gate, is also ruled out below $n-3$ heads. For the upper construction our final readout is itself a threshold gate.

### Decision-list form

A literal decision list tests statements such as $x_i=1$ in a fixed order. The first true test returns its assigned Boolean output; a fixed default is returned if every test misses. A function of this form is called *fixable* in the library: after any partial assignment, an allowed literal can be pinned so that the function becomes constant on that halfcube. The equivalence `fixable_iff_dl` identifies the two descriptions. The bridge `head_output_iff_fixable` shows that precisely these functions occur as individual head outputs; its constructive direction realizes a decision list with internal dimension two. Thus it suffices to prove a lower bound for $k$ decision-list features under an arbitrary Boolean readout. Nothing in that reduction assumes that the lists are short: each may test every input coordinate.

## 2. Lower bound: two lemmas and an induction

The key obstruction is a *collision*. If two inputs have different majority values but every list gives the same bit on both, no readout can compute majority. The proof constructs such a pair after controlling the first tests of the lists.

### 2.1 Balanced restriction and first-test purity

Pin one coordinate to zero and a different coordinate to one. The two fixed bits contribute one vote and remove two positions, so strict majority on the remaining odd number $n-2$ of bits is unchanged. Every restricted decision list is still a decision list. If the restriction makes two lists constant, their constant outputs can be absorbed into the readout, leaving two fewer lists to compute majority on $n-2$ bits.

Suppose inductively that $n-4$ lists cannot compute $\mathrm{Maj}_n$. To rule out $(n+2)-4=n-2$ lists at width $n+2$, the balanced restriction cannot make two lists constant: otherwise $n-4$ lists would compute $\mathrm{Maj}_n$. We use this prohibition on pairs of first tests.

First normalize each list so that it tests no coordinate twice. A repeated test of the same sign can never be reached after the first one misses. A repeated test of the opposite sign is certain to fire when reached and can replace the rest of the list by a default. A constant function may be given an arbitrary first test whose two branches return that constant. Thus every feature has a first literal, and matching it makes the feature constant.

Two lists cannot have the same first coordinate and sign: pinning that literal makes both constant, and a different coordinate can be pinned oppositely to balance the restriction. Two lists cannot have opposite first signs on different coordinates: pin the positive literal to one and the negative literal to zero. If they have opposite signs on the *same* coordinate, consider a third list, which exists from the seven-bit inductive step onward. Its first literal either agrees with one of those halfcubes, or is on another coordinate and can be paired with the opposite-signed first literal under a balanced pin. Both cases again make two lists constant. Consequently all first tests have one common sign and occur at distinct coordinates. This is the first-test purity step checked by `MajN3.headed_list_purity`.

Complementing every input bit exchanges the positive and negative common signs. Because $n$ is odd, $\mathrm{Maj}_n(\bar x)=1-\mathrm{Maj}_n(x)$. An arbitrary readout can also be complemented. It is therefore enough to analyze lists whose distinct first tests fire on one.

### 2.2 Four free coordinates and the 32-case count

Write $n=2m+1$ and suppose $k=n-4=2m-3$ lists compute majority, where $m\ge3$. Their first coordinates are distinct. Exactly four input coordinates are not used first. Call them $a,b,c,d$.

A *flip case* selects one of these four coordinates $p$, sets it initially to zero, and assigns the other three arbitrary bits. There are $4\cdot2^3=32$ cases. A list *possibly notices* the flip at $p$ if, after deleting tests outside $\lbrace a,b,c,d\rbrace$, it reaches a test of $p$ before an earlier retained test fires. Deleting other tests can only enlarge the set of possible notices, since an omitted test might stop the original list earlier. If a list does not possibly notice a case, flipping $p$ leaves its output unchanged, regardless of its later return values.

Here is the complete count for a list whose retained tests visit all four coordinates in the order $a,b,c,d$. The tested signs can be arbitrary. The table counts assignments for which the earlier retained tests miss; it deliberately counts a visit to the flipped coordinate even if that test's own sign would make it harmless.

| Flipped coordinate | Earlier misses required | Assignments among the other three bits | Maximum possible notices |
| --- | --- | ---: | ---: |
| $a$ | none | $2^3$ | 8 |
| $b$ | test at $a$ | $2^2$ | 4 |
| $c$ | tests at $a,b$ | $2^1$ | 2 |
| $d$ | tests at $a,b,c$ | $2^0$ | 1 |

The total is $8+4+2+1=15$ of the 32 cases. If fewer than four coordinates are tested, the total is smaller. Normalizing away repeated tests gives the four-slot argument used here; distinctness is needed for this proof route. The finite four-coordinate inequality is `MajN3.four_tests_notice_count`; `MajN3.eval_eq_of_not_possibleNotice` connects its overcount to unchanged list outputs.

The three assigned bits contain $z$ ones. For each choice of flipped coordinate, the eight assignments have $z$ values $0,1,1,1,2,2,2,3$, whose sum is $12$. Across all four choices, $\sum z=48$. Let $r$ be the number of lists that possibly notice a case. By double counting, the total of $r$ over all cases is at most $15(2m-3)$. Therefore

$$\frac{1}{32}\sum_{\text{cases}}(r+z)
  \le\frac{15(2m-3)+48}{32}\lt m,$$

because the last inequality is $30m+3<32m$, or $3<2m$. Some case has $r+z<m$. At $n=31$, $m=15$ and there are $27$ lists: the numerator is at most $27\cdot15+48=453$, so the mean is $453/32=14.15625<15$. This example uses all 32 cases and does not depend on the particular list tails. Lean's `MajN3.exists_case_below_threshold` proves the averaging step.

### 2.3 Completing the collision

Fix a case with $r+z<m$. Among the $2m-3$ first-test coordinates, set to one the first coordinate of each possibly noticing list. Those $r$ lists now stop at their first test on either input and cannot see the flip. Add ones at other first-test coordinates until exactly $m-z$ of them are one. This is possible: the lower requirement is $r\le m-z$, and the upper requirement is $m-z\le2m-3$, using $m\ge3$ and $0\le z\le3$. Set all remaining first-test coordinates to zero. The four selected coordinates retain the case assignment, including the chosen zero at $p$.

The resulting input has $(m-z)+z=m$ ones, so its strict majority is zero. Flip only $p$ from zero to one. The new input has $m+1$ ones, so its majority is one. A possibly noticing list is already stopped at its first positive test on both inputs. A list that was not possibly noticing cannot reach $p$ before an earlier test stops it; its output is unchanged. All $k$ feature bits therefore agree across the two inputs. No Boolean readout can separate them. Complementing the pair handles the common negative first sign. This proves that $n-4$ lists fail whenever the purity step applies.

### 2.4 Base and conclusion

The repository proves `maj5_no_three_fixable_witnesses`, so in particular one list cannot compute five-bit majority. This is the induction base at $n=5$ for the claim that $n-4$ lists fail. The purity and collision argument advances from $n$ to $n+2$. Smaller families can be padded with unused constant lists; the readout ignores those added bits. Hence no $k\le n-4$ fixable features compute strict majority for odd $n\ge5$. The Lean statement is `MajN3.maj_odd_requires_n_minus_three_witnesses`. Since every head output is fixable, `MajN3.maj_odd_requires_n_minus_three_heads` gives the head bound. Its width-31 instance is `MajN3.maj31_requires_28_heads`.

## 3. An $n-1$-head construction

Let $n=2m+1$, with $m\ge2$. Reserve one bit $y$ and order the other $2m$ bits as $x_1,\ldots,x_{2m}$. For each $i$ define

$$L_i(y,x)=x_i\ \lor\ \Bigl(y\land\bigwedge_{j\lt i}x_j\Bigr).$$

The empty conjunction at $i=1$ is true. Each $L_i$ is a literal decision list: test $x_i=1$ and return one; test $y=0$ and return zero; test each earlier $x_j=0$ and return zero; otherwise return one. The decision-list-to-head construction `dl_realizable_by_head` supplies a hard head for each $L_i$. The readout returns one exactly when at least $m+1$ of the $2m$ outputs are one.

For clarity, let $s=\sum_i x_i$. If $y=0$, all outputs equal their corresponding $x_i$, so the readout accepts exactly when $s\ge m+1$, the majority condition. If $y=1$ and some $x_i=0$, let $t$ be the first zero. Before $t$, the outputs remain one; $L_t$ changes that zero to one; after $t$, the earlier-zero conjunction is false, so all later outputs equal their inputs. Their sum is $s+1$. The readout accepts exactly when $s\ge m$, again the majority condition with $y=1$. If all $x_i=1$, all outputs are one and both majority and readout accept. Thus $H(n)\le2m=n-1$.

The recursive operation that carries $y$ until the first zero has been checked in Lean: `MajN3.boost_count` proves that the output count plus the final carry equals $s+y$, and `MajN3.boost_threshold` proves the threshold equivalence for a list of length $2m$. The all-width head realization is `MajN3.maj_odd_computable_by_n_minus_one_heads` in Lean. The argument in this section also gives its paper proof. The pinned source's [finite-check program](https://github.com/velvetmonkey/attention-lean/blob/ac56ac6ee1f01cb474d4072dd30da3c3079b1405/scripts/check_majn3_upper_finite.py) exhaustively checks the displayed construction at $n=5,7,9$; these finite controls are not a proof for all odd widths.

## 4. Softmax comparison and related work

The hard selection rule is the source of the lower bound. In a softmax head with equal scores at all $n$ positions, scalar value $x_i$ at position $i$, and exact real arithmetic, the head returns the average $|x|/n$. An affine threshold that returns one exactly when the average exceeds $1/2$ computes strict majority with one head: for odd $n$, $|x|/n>1/2$ exactly when $|x|\ge(n+1)/2$. This is a written construction in that softmax averaging model, and it agrees with [Viswanathan, Dimitrov, Rocca and Sirikonda, Theorem 5](https://arxiv.org/html/2610.25341), which characterizes symmetric Boolean functions in their one-layer softmax model by changes in the Hamming-weight profile. Majority changes once. Their result does not transfer a one-head upper bound to unique hard selection, nor does our hard lower bound apply to their softmax model. The same paper's Corollary 1 characterizes one-head functions as linear threshold functions in its own model.

[Rajaraman, Sundaram and Tesfaye](https://arxiv.org/html/2609.04046) prove an exact parity head hierarchy for a one-layer softmax model with linear readout, together with universal bounds for Boolean functions. Their Theorem 1 rules out $k$ heads for $(k+1)$-bit parity. It does not state a finite-width $n-3$ majority lower bound for Boolean unique-hard heads under arbitrary readout.

[Hao, Angluin and Frank](https://aclanthology.org/2022.tacl-1.46/) show in Theorem 1 that languages recognized by their generalized unique-hard-attention transformers lie in $\mathrm{AC}^0$; their Corollary 2 excludes the majority language. This is a uniform language result with a fixed architecture across lengths. It does not quantify the minimum number of heads at a chosen finite $n$, where our head count grows with $n$. They contrast unique hard attention with averaging hard attention, which can recognize majority.

[Lecomte, Ramakrishnan and Tan, Theorem 2 in the LIPIcs version](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2022.19) prove an asymptotically tight $\Omega((n/k)\log k)$ lower bound for expressing majority as an arbitrary function of Boolean features that each query at most $k\le n^{1-\varepsilon}$ coordinates. Our decision-list features may inspect all $n$ coordinates, so their locality hypothesis does not yield this bound. Their work and ours both allow an arbitrary outer Boolean function but restrict the inner features in different ways.

The repository's earlier [paper](https://github.com/velvetmonkey/attention-lean/blob/ac56ac6ee1f01cb474d4072dd30da3c3079b1405/paper.md) gives the hard-head/decision-list bridge and the $(n+3)/2$ odd-majority ladder. Rivest's [original decision-list paper](https://people.csail.mit.edu/rivest/pubs/Riv87b.pdf) uses $k$-DL for the width of tests within a list; here $k$ counts the number of one-literal decision-list *features*. Related work on [linear decision lists](https://arxiv.org/abs/1901.05911) and [threshold decision lists](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.148) addresses the power or length of a *single* list with stronger tests, rather than the number of literal lists feeding an arbitrary readout.

We searched the phrases “hard attention heads majority lower bound,” “majority decision lists composition complexity lower bound,” “functions of k decision lists majority,” “threshold of decision lists majority lower bound,” and “1-decision-list majority lower bound,” and read the papers by Hao et al., Lecomte et al., Rajaraman et al., and Viswanathan et al., including their theorem statements and model definitions. We found no earlier result giving $n-3$ or a stronger finite-width bound in this exact model. This is a bounded literature search, not an exhaustive priority claim.

## 5. Verification status

| Claim | Evidence | Limit |
| --- | --- | --- |
| One head output is a fixable function and every fixable function is a literal decision list | Lean: `head_output_iff_fixable`, `fixable_iff_dl` | Applies to the model in Section 1. |
| No $k\le n-4$ features or heads compute odd majority for $n\ge5$; $31$ bits need at least $28$ heads | Lean: `MajN3.maj_odd_requires_n_minus_three_witnesses`, `MajN3.maj_odd_requires_n_minus_three_heads`, `MajN3.maj31_requires_28_heads` | Lower bounds only. |
| A list has at most $15$ possible notices in $32$ flip cases; some case admits the collision | Lean: `MajN3.four_tests_notice_count`, `MajN3.exists_case_below_threshold` | Uses the decision-list normalization and induction. |
| The recursive upper construction has the stated count and threshold behavior | Lean: `MajN3.boost_count`, `MajN3.boost_threshold` | These are list lemmas. |
| Reported width-seven exclusion of five witnesses | The numbered encoding is in `AttentionLean/Maj7SAT/Formula.lean`; Lean proves its meaning in `Maj7SAT.encoding_iff`. The external five-witness UNSAT result is described in [the SAT attempt](https://github.com/velvetmonkey/attention-lean/blob/ac56ac6ee1f01cb474d4072dd30da3c3079b1405/docs/maj7-sat-attempt.md). `Maj7SAT.maj7_head_number_exact` derives exact six from that UNSAT hypothesis. | The UNSAT certificates are absent from the pinned source tree. Lean alone proves the $[5,6]$ bracket; exactly six is conditional on the external result. |
| Reported width-nine SAT exclusions of five and six heads | External CaDiCaL UNSAT runs with DRAT checks were reported for a decision-list encoding. | The exact width-nine CNF, generation record, symmetry reductions and proof files are absent from the pinned source tree. Readers cannot inspect the certificates there, so this is external evidence only, not a checked $[7,8]$ bracket. |
| $n-1$ heads compute majority for every odd $n\ge5$ | Lean: `MajN3.maj_odd_computable_by_n_minus_one_heads`; proof in Section 3 | Finite computer controls cover $n=5,7,9$. |

The lower-bound proof uses no `sorry`, new axioms, or `native_decide`. The upper proof also uses none. The named Lean results are at source commit `ac56ac6ee1f01cb474d4072dd30da3c3079b1405`; their axiom dependencies are limited to `propext`, `Classical.choice`, and `Quot.sound` (some use fewer). Machine checking verifies the statements in the formal model, while the written proof exposes the mathematical route and the model assumptions for human review.

## 6. Open problems and research process

The first question is the exact value of $H(n)$, which lies between $n-3$ and $n-1$ by this paper and may have stronger small-width bounds. At seven bits, an external five-witness UNSAT result suggests exactly six, while Lean proves $[5,6]$. At nine bits, external SAT results suggest a $[7,8]$ bracket, while the general Lean theorem gives $[6,8]$. The external certificates are unavailable in the pinned source tree. A second question changes the output type: if a head returns its winning position and bit, or a richer value vector, the readout may gain information hidden by the one-bit threshold. The present collision proof does not establish a lower bound for that model. Importing the finite SAT certificates into a proof assistant is a further concrete task.

AI systems helped propose the four-free-coordinate argument, audit its steps, search for counterexamples and prior art, write Lean code, inspect the proof, and draft this manuscript. Computer SAT searches tested finite cases, and an independent AI review inspected the lower-bound proof on PR 14 head f0ab5200a771fec35aec35c12f38cc0c0b442d1b. That review did not inspect the PR 15 additions. Ben Cassie set the research direction, approved this write-up, and takes responsibility for the statements, citations, and any decision to submit or publish it. The Lean kernel checks the formal claims in the stated model; the paper proof and its connection to the stated model require ordinary mathematical review.

## References

1. Yiding Hao, Dana Angluin, and Robert Frank. “Formal Language Recognition by Hard Attention Transformers: Perspectives from Circuit Complexity.” *Transactions of the Association for Computational Linguistics* **10** (2022), 800–810. [doi:10.1162/tacl_a_00490](https://doi.org/10.1162/tacl_a_00490).
2. Victor Lecomte, Prasanna Ramakrishnan, and Li-Yang Tan. “The Composition Complexity of Majority.” In *37th Computational Complexity Conference (CCC 2022)*, LIPIcs **234** (2022), 19:1–19:26. [doi:10.4230/LIPIcs.CCC.2022.19](https://doi.org/10.4230/LIPIcs.CCC.2022.19). The result cited above is Theorem 2 in this LIPIcs version; the arXiv version numbers it Theorem 1.
3. Rajmohan Rajaraman, Ravi Sundaram, and Amanuel Tesfaye. “The Head Complexity of Boolean Functions in Single-Layer Attention.” *arXiv:2609.04046* (2026), version 1. [arXiv record](https://arxiv.org/abs/2609.04046).
4. Karthik Viswanathan, Plamen Dimitrov, Stefano Rocca, and Sarayu Sirikonda. “Formally Verified Autoresearch for Analyzing the Expressivity of Multi-Head Attention.” *arXiv:2610.25341* (2026), version 1; oral presentation at the AutoMLR Workshop at NeurIPS 2026. [arXiv record](https://arxiv.org/abs/2610.25341).
5. Ronald L. Rivest. “Learning Decision Lists.” *Machine Learning* **2** (1987), 229–246. [Author's copy](https://people.csail.mit.edu/rivest/pubs/Riv87b.pdf).
6. Arkadev Chattopadhyay, Meena Mahajan, Nikhil Mande, and Nitin Saurabh. “Lower Bounds for Linear Decision Lists.” *arXiv:1901.05911* (2019). [arXiv record](https://arxiv.org/abs/1901.05911).
7. Vladimir Podolskii and Morgan Prior. “Alternation Depth of Threshold Decision Lists.” In *53rd International Colloquium on Automata, Languages, and Programming (ICALP 2026)*, LIPIcs **374** (2026), 148:1–148:23. [Dagstuhl record](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.148).
