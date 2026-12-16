import AttentionLean.MajN3CollisionGeometry

open Classical Finset

noncomputable section

namespace MajN3

def bitsOf {n : ℕ} (s : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ s)

theorem bitsOf_card {n : ℕ} (s : Finset (Fin n)) :
    (univ.filter fun i => bitsOf s i = true).card = s.card := by
  have h : (univ.filter fun i => bitsOf s i = true) = s := by
    ext i
    simp [bitsOf]
  rw [h]

/-- Distinct positive first tests on all lists, with four disjoint
    remaining coordinates, admit adjacent-weight inputs on which every
    list has the same output. -/
theorem collision_of_distinct_positive_first_tests
    (m : ℕ) (hm : 3 ≤ m)
    (first : Fin (2 * m - 3) → Fin (2 * m + 1))
    (hf : Function.Injective first)
    (sel : Fin 4 → Fin (2 * m + 1))
    (hs : Function.Injective sel)
    (hdis : ∀ i j, first i ≠ sel j)
    (out : Fin (2 * m - 3) → Bool)
    (tail : Fin (2 * m - 3) → DL (2 * m + 1))
    (hnodup : ∀ i, ((DL.node (first i) true (out i) (tail i)).coords).Nodup) :
    ∃ x y : Fin (2 * m + 1) → Bool,
      (univ.filter fun j => x j = true).card = m ∧
      (univ.filter fun j => y j = true).card = m + 1 ∧
      ∀ i : Fin (2 * m - 3),
        (DL.node (first i) true (out i) (tail i)).eval x =
          (DL.node (first i) true (out i) (tail i)).eval y := by
  let r (i : Fin (2 * m - 3)) := DL.node (first i) true (out i) (tail i)
  let notice (i : Fin (2 * m - 3)) (v : FlipCase) : Bool :=
    possibleNoticeB (listToTable (selectedTests sel (r i))) v
  have hper : ∀ i, (univ.filter fun v => notice i v = true).card ≤ 15 := by
    intro i
    have hset : (univ.filter fun v => notice i v = true) =
        (univ.filter (possibleNotice
          (listToTable (selectedTests sel (r i))))) := by
      ext v
      simp [notice, possibleNotice]
    rw [hset]
    exact dl_notice_count sel (r i) (hnodup i)
  obtain ⟨v, hsmall⟩ := exists_case_below_threshold m hm notice hper
  let forced : Finset (Fin (2 * m - 3)) :=
    univ.filter fun i => notice i v = true
  have hsmall' : forced.card + fixedOnes v < m := by
    simpa only [forced] using hsmall
  obtain ⟨chosen, hforced, -, hcard⟩ :=
    extend_first_ones m (fixedOnes v) hm (fixedOnes_le_three v)
      univ forced (Finset.subset_univ _) (by simp) hsmall'
  let ones := caseOnes first sel chosen v
  let x := bitsOf ones
  let y := bitsOf (insert (sel v.1.1) ones)
  have hflip : sel v.1.1 ∉ ones :=
    caseOnes_flip_not_mem first sel hs hdis chosen v
  have hcount : ones.card = m := by
    rw [caseOnes_card first sel hf hs hdis chosen v, hcard]
    have hz : fixedOnes v ≤ m := (fixedOnes_le_three v).trans hm
    omega
  have hxcount : (univ.filter fun j => x j = true).card = m := by
    rw [bitsOf_card, hcount]
  have hycount : (univ.filter fun j => y j = true).card = m + 1 := by
    rw [bitsOf_card, Finset.card_insert_of_notMem hflip, hcount]
  have hother : ∀ j, j ≠ sel v.1.1 → x j = y j := by
    intro j hj
    simp [x, y, bitsOf, Finset.mem_insert, hj]
  have hassign : ∀ j : Fin 4, j ≠ v.1.1 → x (sel j) = v.1.2 j := by
    intro j _
    have hmem : (sel j ∈ ones) ↔ v.1.2 j = true :=
      caseOnes_selected_mem first sel hs hdis chosen v j
    change decide (sel j ∈ ones) = v.1.2 j
    cases hb : v.1.2 j
    · have hnot : sel j ∉ ones := by
        intro hin
        have := hmem.mp hin
        simp [hb] at this
      simp [hnot, hb]
    · have hin : sel j ∈ ones := hmem.mpr hb
      simp [hin, hb]
  refine ⟨x, y, hxcount, hycount, fun i => ?_⟩
  by_cases hi : i ∈ forced
  · have hchosen : i ∈ chosen := hforced hi
    have hxi : x (first i) = true := by
      have hmem : first i ∈ ones :=
        (caseOnes_first_mem first sel hf hdis chosen v i).mpr hchosen
      simp [x, bitsOf, hmem]
    have hyi : y (first i) = true := by
      rw [← hother (first i) (hdis i v.1.1)]
      exact hxi
    simp [DL.eval, hxi, hyi]
  · have hnot : ¬ possibleNotice
        (listToTable (selectedTests sel (r i))) v := by
      intro hn
      apply hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    exact eval_eq_of_not_possibleNotice sel hs (r i) (hnodup i)
      v x y hassign hother hnot

#print axioms collision_of_distinct_positive_first_tests

end MajN3
