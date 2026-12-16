import AttentionLean.MajN3Induction

namespace MajN3

/-- Every odd majority on at least five bits needs at least `n-3`
    fixable Boolean witnesses, even with an arbitrary Boolean readout. -/
theorem maj_odd_requires_n_minus_three_witnesses
    (n k : ℕ) (hodd : Odd n) (hn : 5 ≤ n) (hk : k ≤ n - 4)
    (w : Fin k → (Fin n → Bool) → Bool)
    (hfix : ∀ i, Fixable (w i))
    (agg : (Fin k → Bool) → Bool) :
    (fun x => agg (fun i => w i x)) ≠
      (maj : (Fin n → Bool) → Bool) := by
  obtain ⟨m, hm⟩ := hodd
  have hm2 : 2 ≤ m := by omega
  have heq : n = 2 * (m - 2) + 5 := by omega
  clear hm
  subst n
  have hk' : k ≤ 2 * (m - 2) + 1 := by omega
  exact no_smaller_of_no_k hk'
    (maj_n_minus_four_witnesses_ladder (m - 2)) w hfix agg

#print axioms maj_odd_requires_n_minus_three_witnesses

end MajN3
