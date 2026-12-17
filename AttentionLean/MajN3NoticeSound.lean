import AttentionLean.MajN3DLCount

open Classical

noncomputable section

namespace MajN3

/-- A decision list may inspect a changed bit only if all earlier tests
    miss. -/
def mayNotice {n : ℕ} : DL n → Fin n → (Fin n → Bool) → Bool
  | .const _, _, _ => false
  | .node i b _ r, flip, x =>
      if i = flip then true
      else if x i = b then false
      else mayNotice r flip x

/-- If the flipped coordinate cannot be reached, the list output is
    unchanged. -/
theorem eval_eq_of_not_mayNotice {n : ℕ} (r : DL n)
    (flip : Fin n) (x y : Fin n → Bool)
    (hother : ∀ i, i ≠ flip → x i = y i)
    (hnot : mayNotice r flip x = false) :
    r.eval x = r.eval y := by
  induction r with
  | const c => rfl
  | node i b o r ih =>
      by_cases hiflip : i = flip
      · simp [mayNotice, hiflip] at hnot
      · have hxy : x i = y i := hother i hiflip
        by_cases htest : x i = b
        · simp [DL.eval, htest, ← hxy]
        · have htesty : y i ≠ b := by rwa [← hxy]
          have htail : mayNotice r flip x = false := by
            simpa [mayNotice, hiflip, htest] using hnot
          simpa [DL.eval, htest, htesty] using ih htail

/-- A reachable flipped coordinate is visible in the list of selected
    tests. Tests outside the selected four may only stop evaluation
    earlier, so this implication is enough for the collision. -/
theorem mayNotice_implies_selectedNotice {n : ℕ}
    (sel : Fin 4 → Fin n) (hinj : Function.Injective sel)
    (r : DL n) (v : FlipCase) (x : Fin n → Bool)
    (hassign : ∀ j : Fin 4, j ≠ v.1.1 → x (sel j) = v.1.2 j)
    (hmay : mayNotice r (sel v.1.1) x = true) :
    noticeListB (selectedTests sel r) v = true := by
  revert hmay
  induction r with
  | const c =>
      intro hmay
      simp [mayNotice] at hmay
  | node i b o r ih =>
      intro hmay
      by_cases hiflip : i = sel v.1.1
      · have h : ∃ j, sel j = i := ⟨v.1.1, hiflip.symm⟩
        have hchoose : Classical.choose h = v.1.1 :=
          hinj (by rw [Classical.choose_spec h, hiflip])
        simp [selectedTests, h, hchoose, noticeListB]
      · by_cases htest : x i = b
        · simp [mayNotice, hiflip, htest] at hmay
        · have htail : mayNotice r (sel v.1.1) x = true := by
            simpa [mayNotice, hiflip, htest] using hmay
          by_cases h : ∃ j, sel j = i
          · let j := Classical.choose h
            have hj : sel j = i := Classical.choose_spec h
            have hjne : j ≠ v.1.1 := by
              intro heq
              apply hiflip
              rw [← hj, heq]
            have hmiss : v.1.2 j ≠ b := by
              rw [← hassign j hjne, hj]
              exact htest
            simpa [selectedTests, h, noticeListB, j, hjne, hmiss]
              using ih htail
          · simpa [selectedTests, h] using ih htail

/-- A non-notice on the four-bit table guarantees equal list outputs
    across the flip, provided the other three selected bits have the
    advertised assignment. -/
theorem eval_eq_of_not_possibleNotice {n : ℕ}
    (sel : Fin 4 → Fin n) (hinj : Function.Injective sel)
    (r : DL n) (hr : r.coords.Nodup)
    (v : FlipCase) (x y : Fin n → Bool)
    (hassign : ∀ j : Fin 4, j ≠ v.1.1 → x (sel j) = v.1.2 j)
    (hother : ∀ i, i ≠ sel v.1.1 → x i = y i)
    (hnot : ¬ possibleNotice (listToTable (selectedTests sel r)) v) :
    r.eval x = r.eval y := by
  have hlen := selected_length_le_four sel r hr
  have hnot' : noticeListB (selectedTests sel r) v = false := by
    cases hval : noticeListB (selectedTests sel r) v
    · rfl
    · exact False.elim (hnot ((possibleNotice_listToTable _ hlen v).2 hval))
  have hmay : mayNotice r (sel v.1.1) x = false := by
    cases hval : mayNotice r (sel v.1.1) x
    · rfl
    · exact False.elim ((Bool.false_ne_true)
        ((hnot'.symm.trans
          (mayNotice_implies_selectedNotice sel hinj r v x hassign hval))))
  exact eval_eq_of_not_mayNotice r _ x y hother hmay

#print axioms eval_eq_of_not_possibleNotice

end MajN3
