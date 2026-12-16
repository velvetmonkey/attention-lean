import AttentionLean.MajN3NoReadoutNormal

open Classical Finset

noncomputable section

namespace MajN3

/-- Complement every tested bit of a decision list. -/
def negateTests {n : ℕ} : DL n → DL n
  | .const c => .const c
  | .node i b o r => .node i (!b) o (negateTests r)

theorem eval_negateTests {n : ℕ} (r : DL n) (x : Fin n → Bool) :
    (negateTests r).eval x = r.eval (fun i => !x i) := by
  induction r with
  | const c => rfl
  | node i b o r ih =>
      cases b <;> cases hxi : x i <;>
        simp [negateTests, DL.eval, hxi, ih]

theorem coords_negateTests {n : ℕ} (r : DL n) :
    (negateTests r).coords = r.coords := by
  induction r with
  | const c => rfl
  | node i b o r ih => simp [negateTests, DL.coords, ih]

theorem card_complement_bits {n : ℕ} (x : Fin n → Bool) :
    (univ.filter fun i => (!x i) = true).card +
      (univ.filter fun i => x i = true).card = n := by
  have hnot : (univ.filter fun i : Fin n => (!x i) = true) =
      (univ.filter fun i : Fin n => ¬ x i = true) := by
    ext i
    cases x i <;> simp
  rw [hnot, add_comm]
  simpa using (Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (p := fun i => x i = true))

/-- The collision also rules out lists whose distinct first tests all
    use the negative literal, by complementing every input bit. -/
theorem no_majority_of_distinct_negative_first_tests
    (m : ℕ) (hm : 3 ≤ m)
    (first : Fin (2 * m - 3) → Fin (2 * m + 1))
    (hf : Function.Injective first)
    (sel : Fin 4 → Fin (2 * m + 1))
    (hs : Function.Injective sel)
    (hdis : ∀ i j, first i ≠ sel j)
    (out : Fin (2 * m - 3) → Bool)
    (tail : Fin (2 * m - 3) → DL (2 * m + 1))
    (hnodup : ∀ i, ((DL.node (first i) false (out i) (tail i)).coords).Nodup)
    (agg : (Fin (2 * m - 3) → Bool) → Bool) :
    (fun x => agg (fun i => (DL.node (first i) false (out i) (tail i)).eval x))
      ≠ (maj : (Fin (2 * m + 1) → Bool) → Bool) := by
  intro heq
  have hnodup' : ∀ i,
      ((DL.node (first i) true (out i) (negateTests (tail i))).coords).Nodup := by
    intro i
    simpa [DL.coords, coords_negateTests] using hnodup i
  obtain ⟨x, y, hx, hy, hsame⟩ :=
    collision_of_distinct_positive_first_tests m hm first hf sel hs hdis
      out (fun i => negateTests (tail i)) hnodup'
  let x' : Fin (2 * m + 1) → Bool := fun i => !x i
  let y' : Fin (2 * m + 1) → Bool := fun i => !y i
  have hx' : (univ.filter fun i => x' i = true).card = m + 1 := by
    have h := card_complement_bits x
    change (univ.filter fun i => x' i = true).card +
      (univ.filter fun i => x i = true).card = 2 * m + 1 at h
    omega
  have hy' : (univ.filter fun i => y' i = true).card = m := by
    have h := card_complement_bits y
    change (univ.filter fun i => y' i = true).card +
      (univ.filter fun i => y i = true).card = 2 * m + 1 at h
    omega
  have hsame' : ∀ i,
      (DL.node (first i) false (out i) (tail i)).eval x' =
      (DL.node (first i) false (out i) (tail i)).eval y' := by
    intro i
    have h := hsame i
    change (negateTests (DL.node (first i) false (out i) (tail i))).eval x =
      (negateTests (DL.node (first i) false (out i) (tail i))).eval y at h
    rw [eval_negateTests, eval_negateTests] at h
    exact h
  have hagg :
      agg (fun i => (DL.node (first i) false (out i) (tail i)).eval x') =
      agg (fun i => (DL.node (first i) false (out i) (tail i)).eval y') := by
    congr 1
    funext i
    exact hsame' i
  have hmx : maj x' = true := by
    simp only [maj, hx']
    have h : 2 * m + 1 < 2 * (m + 1) := by omega
    simp [h]
  have hmy : maj y' = false := by
    simp only [maj, hy']
    have h : ¬ 2 * m + 1 < 2 * m := by omega
    simp [h]
  rw [← congrFun heq x'] at hmx
  rw [← congrFun heq y'] at hmy
  rw [hagg] at hmx
  cases (hmx.symm.trans hmy)

#print axioms no_majority_of_distinct_negative_first_tests

end MajN3
