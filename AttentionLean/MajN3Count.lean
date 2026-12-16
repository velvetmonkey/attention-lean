import Mathlib

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open Finset

namespace MajN3

/-- A flip choice consists of one of four coordinates and an assignment
    where that coordinate is initially zero. There are 32 choices. -/
abbrev FlipCase := { p : Fin 4 × (Fin 4 → Bool) // p.2 p.1 = false }

/-- A four-slot table records the priority order of tests on the four
    coordinates. Empty slots are permitted. -/
abbrev FourTests := Fin 4 → Option (Fin 4 × Bool)

def usedCoords (t : FourTests) : List (Fin 4) :=
  ((List.ofFn t).filterMap id).map Prod.fst

/-- The flipped coordinate can matter only when it is tested and every
    earlier retained test misses on the assignment. -/
def possibleNoticeB (t : FourTests) (v : FlipCase) : Bool :=
  (List.finRange 4).any fun rank =>
    ((t rank).map Prod.fst == some v.1.1) &&
      (List.finRange 4).all (fun earlier =>
        if earlier < rank then
          match t earlier with
          | none => true
          | some e => v.1.2 e.1 != e.2
        else true)

def possibleNotice (t : FourTests) (v : FlipCase) : Prop :=
  possibleNoticeB t v = true

instance (t : FourTests) (v : FlipCase) : Decidable (possibleNotice t v) :=
  inferInstanceAs (Decidable (possibleNoticeB t v = true))

theorem flip_case_card : (univ : Finset FlipCase).card = 32 := by decide

/-- One priority list with distinct tested coordinates can possibly notice
    the flip in at most 15 of the 32 cases. -/
theorem four_tests_notice_count (t : FourTests)
    (h : (usedCoords t).Nodup) :
    (univ.filter (possibleNotice t)).card ≤ 15 := by
  have hfinite : ∀ a b c d : Option (Fin 4 × Bool),
      (usedCoords ![a, b, c, d]).Nodup →
      (univ.filter (possibleNotice ![a, b, c, d])).card ≤ 15 := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have ht : t = ![t 0, t 1, t 2, t 3] := by
    funext i
    fin_cases i <;> rfl
  rw [ht] at h ⊢
  exact hfinite _ _ _ _ h

#print axioms four_tests_notice_count

end MajN3
