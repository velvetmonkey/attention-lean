import AttentionLean.MajN3NegativeFirst
import AttentionLean.MajN3FourComplement

open Classical

noncomputable section

namespace MajN3

/-- Distinct first coordinates with one common tested sign cannot
    compute strict majority, regardless of the list tails or readout. -/
theorem no_majority_of_uniform_first_tests
    (m : ℕ) (hm : 3 ≤ m)
    (first : Fin (2 * m - 3) → Fin (2 * m + 1))
    (hf : Function.Injective first)
    (sign : Bool)
    (out : Fin (2 * m - 3) → Bool)
    (tail : Fin (2 * m - 3) → DL (2 * m + 1))
    (hnodup : ∀ i, ((DL.node (first i) sign (out i) (tail i)).coords).Nodup)
    (agg : (Fin (2 * m - 3) → Bool) → Bool) :
    (fun x => agg (fun i => (DL.node (first i) sign (out i) (tail i)).eval x))
      ≠ (maj : (Fin (2 * m + 1) → Bool) → Bool) := by
  obtain ⟨sel, hs, hdis⟩ := exists_four_complement m hm first hf
  cases sign
  · exact no_majority_of_distinct_negative_first_tests m hm first hf sel hs
      hdis out tail hnodup agg
  · exact no_majority_of_distinct_positive_first_tests m hm first hf sel hs
      hdis out tail hnodup agg

#print axioms no_majority_of_uniform_first_tests

end MajN3
