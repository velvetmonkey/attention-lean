import AttentionLean.FixableNormalForm

open Classical

noncomputable section

namespace DL

/-- The tested coordinates of a decision list, in priority order. -/
def coords {n : ℕ} : DL n → List (Fin n)
  | .const _ => []
  | .node i _ _ r => i :: coords r

/-- Substitute a fixed bit into a decision list. -/
def pin {n : ℕ} (i : Fin n) (b : Bool) : DL n → DL n
  | .const c => .const c
  | .node j t o r =>
      if j = i then if b = t then .const o else pin i b r
      else .node j t o (pin i b r)

theorem eval_pin {n : ℕ} (r : DL n) (i : Fin n) (b : Bool)
    (x : Fin n → Bool) (hx : x i = b) :
    (pin i b r).eval x = r.eval x := by
  induction r with
  | const c => rfl
  | node j t o r ih =>
      by_cases hji : j = i
      · subst j
        by_cases hbt : b = t
        · simp [pin, DL.eval, hbt, hx]
        · simp [pin, DL.eval, hbt, hx, ih]
      · simp [pin, DL.eval, hji, ih]

theorem mem_coords_pin {n : ℕ} (r : DL n) (i : Fin n) (b : Bool)
    (j : Fin n) (hj : j ∈ (pin i b r).coords) : j ∈ r.coords := by
  induction r with
  | const c => simp [pin, coords] at hj
  | node k t o r ih =>
      by_cases hki : k = i
      · by_cases hbt : b = t
        · simp [pin, coords, hki, hbt] at hj
        · exact List.mem_cons_of_mem _ (ih (by simpa [pin, hki, hbt] using hj))
      · rcases (by simpa [pin, coords, hki] using hj : j = k ∨
          j ∈ (pin i b r).coords) with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons_of_mem _ (ih h)

theorem not_mem_coords_pin {n : ℕ} (r : DL n) (i : Fin n) (b : Bool) :
    i ∉ (pin i b r).coords := by
  induction r with
  | const c => simp [pin, coords]
  | node j t o r ih =>
      by_cases hji : j = i
      · by_cases hbt : b = t
        · simp [pin, coords, hji, hbt]
        · simpa [pin, hji, hbt] using ih
      · simp [pin, coords, hji, ih, Ne.symm hji]

theorem nodup_coords_pin {n : ℕ} (r : DL n) (i : Fin n) (b : Bool)
    (hr : r.coords.Nodup) : (pin i b r).coords.Nodup := by
  induction r with
  | const c => simp [pin, coords]
  | node j t o r ih =>
      have htail : r.coords.Nodup := (List.nodup_cons.mp hr).2
      by_cases hji : j = i
      · by_cases hbt : b = t
        · simp [pin, coords, hji, hbt]
        · simpa [pin, hji, hbt] using ih htail
      · simp only [pin, hji, ite_false, coords]
        apply List.nodup_cons.mpr
        constructor
        · intro hj
          exact (List.nodup_cons.mp hr).1 (mem_coords_pin r i b j hj)
        · exact ih htail

/-- Remove repeated coordinate tests without changing the function. -/
def normalize {n : ℕ} : DL n → DL n
  | .const c => .const c
  | .node i b o r => .node i b o (pin i (!b) (normalize r))

theorem eval_normalize {n : ℕ} (r : DL n) (x : Fin n → Bool) :
    (normalize r).eval x = r.eval x := by
  induction r with
  | const c => rfl
  | node i b o r ih =>
      by_cases h : x i = b
      · simp [normalize, DL.eval, h]
      · have hx : x i = !b := by
          cases b <;> cases hxi : x i <;> simp_all [hxi]
        simp [normalize, DL.eval, h, eval_pin _ i (!b) x hx, ih]

theorem coords_normalize_nodup {n : ℕ} (r : DL n) :
    (normalize r).coords.Nodup := by
  induction r with
  | const c => simp [normalize, coords]
  | node i b o r ih =>
      simp only [normalize, coords]
      apply List.nodup_cons.mpr
      exact ⟨not_mem_coords_pin _ _ _, nodup_coords_pin _ _ _ ih⟩

end DL

/-- Every fixable Boolean function has an equivalent decision list with
    no repeated tested coordinate. -/
theorem fixable_exists_nodup_dl {n : ℕ} [NeZero n]
    (f : (Fin n → Bool) → Bool) (hf : Fixable f) :
    ∃ r : DL n, r.coords.Nodup ∧ r.eval = f := by
  obtain ⟨r, hr⟩ := fixable_exists_dl hf
  refine ⟨r.normalize, DL.coords_normalize_nodup r, ?_⟩
  funext x
  rw [DL.eval_normalize, hr]

#print axioms fixable_exists_nodup_dl
