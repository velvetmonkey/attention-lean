import Mathlib

open Finset

namespace MajN3

/-- A set of first coordinates forced to one can be enlarged to the
    required number of ones. The remaining three fixed bits contribute
    `z` ones. -/
theorem extend_first_ones {α : Type*} [DecidableEq α]
    (m z : ℕ) (hm : 3 ≤ m) (hz : z ≤ 3)
    (first forced : Finset α) (hsub : forced ⊆ first)
    (hfirst : first.card = 2 * m - 3)
    (hsmall : forced.card + z < m) :
    ∃ chosen : Finset α,
      forced ⊆ chosen ∧ chosen ⊆ first ∧ chosen.card = m - z := by
  have hlo : forced.card ≤ m - z := by omega
  have hhi : m - z ≤ first.card := by rw [hfirst]; omega
  exact Finset.exists_subsuperset_card_eq hsub hlo hhi

/-- The 15 notices per list and 48 ones across the 32 cases have
    combined total strictly below 32 times the majority threshold. -/
theorem notice_mean_strict (m : ℕ) (hm : 3 ≤ m) :
    15 * (2 * m - 3) + 48 < 32 * m := by omega

#print axioms extend_first_ones
#print axioms notice_mean_strict

end MajN3
