import AttentionLean.MajN3Count

open Finset

namespace MajN3

/-- Put at most four retained tests into the four priority slots. -/
def listToTable (l : List (Fin 4 × Bool)) : FourTests :=
  fun i => l[i.val]?

theorem tests_listToTable (l : List (Fin 4 × Bool))
    (hl : l.length ≤ 4) :
    (List.ofFn (listToTable l)).filterMap id = l := by
  match l with
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | [a, b, c] => rfl
  | [a, b, c, d] => rfl
  | a :: b :: c :: d :: e :: tail =>
      simp only [List.length_cons] at hl
      omega

theorem possibleNotice_listToTable (l : List (Fin 4 × Bool))
    (hl : l.length ≤ 4) (v : FlipCase) :
    possibleNotice (listToTable l) v ↔ noticeListB l v = true := by
  change noticeListB ((List.ofFn (listToTable l)).filterMap id) v = true ↔ _
  rw [tests_listToTable l hl]

theorem usedCoords_listToTable (l : List (Fin 4 × Bool))
    (hl : l.length ≤ 4) :
    usedCoords (listToTable l) = l.map Prod.fst := by
  match l with
  | [] => rfl
  | [a] => rfl
  | [a, b] => rfl
  | [a, b, c] => rfl
  | [a, b, c, d] => rfl
  | a :: b :: c :: d :: e :: tail =>
      simp only [List.length_cons] at hl
      omega

/-- The retained tests in one list can possibly notice at most 15
    of the 32 flip choices. -/
theorem list_notice_count (l : List (Fin 4 × Bool))
    (hl : l.length ≤ 4) (hdup : (l.map Prod.fst).Nodup) :
    (univ.filter (possibleNotice (listToTable l))).card ≤ 15 := by
  apply four_tests_notice_count
  simpa [usedCoords_listToTable l hl] using hdup

#print axioms list_notice_count

end MajN3
