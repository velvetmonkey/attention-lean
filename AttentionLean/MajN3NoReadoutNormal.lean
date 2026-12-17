import AttentionLean.MajN3Collision

open Classical Finset

noncomputable section

namespace MajN3

/-- No Boolean readout can separate the adjacent-weight collision. -/
theorem no_majority_of_distinct_positive_first_tests
    (m : ℕ) (hm : 3 ≤ m)
    (first : Fin (2 * m - 3) → Fin (2 * m + 1))
    (hf : Function.Injective first)
    (sel : Fin 4 → Fin (2 * m + 1))
    (hs : Function.Injective sel)
    (hdis : ∀ i j, first i ≠ sel j)
    (out : Fin (2 * m - 3) → Bool)
    (tail : Fin (2 * m - 3) → DL (2 * m + 1))
    (hnodup : ∀ i, ((DL.node (first i) true (out i) (tail i)).coords).Nodup)
    (agg : (Fin (2 * m - 3) → Bool) → Bool) :
    (fun x => agg (fun i => (DL.node (first i) true (out i) (tail i)).eval x))
      ≠ (maj : (Fin (2 * m + 1) → Bool) → Bool) := by
  intro heq
  obtain ⟨x, y, hx, hy, hsame⟩ :=
    collision_of_distinct_positive_first_tests m hm first hf sel hs hdis
      out tail hnodup
  have hagg :
      agg (fun i => (DL.node (first i) true (out i) (tail i)).eval x) =
      agg (fun i => (DL.node (first i) true (out i) (tail i)).eval y) := by
    congr 1
    funext i
    exact hsame i
  have hmx : maj x = false := by
    simp only [maj, hx]
    have h : ¬ 2 * m + 1 < 2 * m := by omega
    simp [h]
  have hmy : maj y = true := by
    simp only [maj, hy]
    have h : 2 * m + 1 < 2 * (m + 1) := by omega
    simp [h]
  rw [← congrFun heq x] at hmx
  rw [← congrFun heq y] at hmy
  rw [hagg] at hmx
  exact Bool.false_ne_true (hmx.symm.trans hmy)

#print axioms no_majority_of_distinct_positive_first_tests

end MajN3
