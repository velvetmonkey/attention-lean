import AttentionLean.MajN3NormalForm
import AttentionLean.MajN3ListCount

open Classical Finset

noncomputable section

namespace MajN3

/-- Retain only tests on the four selected coordinates, keeping their
    original priority order. -/
def selectedTests {n : ℕ} (sel : Fin 4 → Fin n) : DL n → List (Fin 4 × Bool)
  | .const _ => []
  | .node i b _ r =>
      if h : ∃ j, sel j = i then
        (Classical.choose h, b) :: selectedTests sel r
      else selectedTests sel r

theorem selected_mem_coords {n : ℕ} (sel : Fin 4 → Fin n)
    (r : DL n) (j : Fin 4)
    (hj : j ∈ (selectedTests sel r).map Prod.fst) :
    sel j ∈ r.coords := by
  induction r with
  | const c => simp [selectedTests] at hj
  | node i b o r ih =>
      by_cases h : ∃ j, sel j = i
      · simp only [selectedTests, dif_pos h, List.map_cons,
          List.mem_cons] at hj
        rcases hj with hj | hj
        · subst j
          simp [DL.coords, Classical.choose_spec h]
        · exact List.mem_cons_of_mem _ (ih hj)
      · exact List.mem_cons_of_mem _ (ih (by
          simpa only [selectedTests, dif_neg h] using hj))

theorem selected_nodup {n : ℕ} (sel : Fin 4 → Fin n)
    (r : DL n) (hr : r.coords.Nodup) :
    ((selectedTests sel r).map Prod.fst).Nodup := by
  induction r with
  | const c => simp [selectedTests]
  | node i b o r ih =>
      have htail : r.coords.Nodup := (List.nodup_cons.mp hr).2
      by_cases h : ∃ j, sel j = i
      · simp only [selectedTests, dif_pos h, List.map_cons]
        apply List.nodup_cons.mpr
        constructor
        · intro hj
          have hmem := selected_mem_coords sel r (Classical.choose h) hj
          rw [Classical.choose_spec h] at hmem
          exact (List.nodup_cons.mp hr).1 hmem
        · exact ih htail
      · simpa only [selectedTests, dif_neg h] using ih htail

theorem selected_length_le_four {n : ℕ} (sel : Fin 4 → Fin n)
    (r : DL n) (hr : r.coords.Nodup) :
    (selectedTests sel r).length ≤ 4 := by
  have h := List.Nodup.length_le_card (selected_nodup sel r hr)
  simpa only [List.length_map, Fintype.card_fin] using h

/-- A normalized decision list has at most 15 possible notices among
    the 32 flip choices on four selected coordinates. -/
theorem dl_notice_count {n : ℕ} (sel : Fin 4 → Fin n)
    (r : DL n) (hr : r.coords.Nodup) :
    (univ.filter (possibleNotice (listToTable (selectedTests sel r)))).card
      ≤ 15 := by
  exact list_notice_count _ (selected_length_le_four sel r hr)
    (selected_nodup sel r hr)

#print axioms dl_notice_count

end MajN3
