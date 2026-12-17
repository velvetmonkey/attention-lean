import AttentionLean.MajN3Padding
import AttentionLean.WitnessMaj5Exact

namespace MajN3

/-- On `2j+5` bits, `2j+1 = n-4` fixable witnesses cannot compute majority. -/
theorem maj_n_minus_four_witnesses_ladder :
    ∀ j : ℕ,
      ∀ w : Fin (2 * j + 1) → (Fin (2 * j + 5) → Bool) → Bool,
      (∀ i, Fixable (w i)) →
      ∀ agg : (Fin (2 * j + 1) → Bool) → Bool,
        (fun x => agg (fun i => w i x)) ≠
          (maj : (Fin (2 * j + 5) → Bool) → Bool) := by
  intro j
  induction j with
  | zero =>
      exact no_smaller_of_no_k (n := 5) (k := 1) (K := 3)
        (by omega) maj5_no_three_fixable_witnesses
  | succ j ih =>
      have hk : 2 * (j + 2) - 3 = 2 * j + 1 := by omega
      have hn : 2 * (j + 2) + 1 = 2 * j + 5 := by omega
      have hlow : ∀ w : Fin (2 * (j + 2) - 3) →
          (Fin (2 * (j + 2) + 1) → Bool) → Bool,
          (∀ i, Fixable (w i)) →
          ∀ agg : (Fin (2 * (j + 2) - 3) → Bool) → Bool,
            (fun x => agg (fun i => w i x)) ≠
              (maj : (Fin (2 * (j + 2) + 1) → Bool) → Bool) := by
        rw [hk, hn]
        exact ih
      have hup := odd_step (j + 2) (by omega) hlow
      have hk' : (2 * (j + 2) - 3) + 2 = 2 * (j + 1) + 1 := by omega
      have hn' : (2 * (j + 2) + 1) + 2 = 2 * (j + 1) + 5 := by omega
      rw [hk', hn'] at hup
      exact hup

#print axioms maj_n_minus_four_witnesses_ladder

end MajN3
