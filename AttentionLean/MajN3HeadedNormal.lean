import AttentionLean.MajN3HeadedPurity

open Classical

noncomputable section

namespace MajN3

structure HeadedDL (n : ℕ) where
  coord : Fin n
  tested : Bool
  output : Bool
  tail : DL n

def HeadedDL.toDL {n : ℕ} (h : HeadedDL n) : DL n :=
  .node h.coord h.tested h.output h.tail

/-- A constant list is represented by a harmless first rule. Thus
    every fixable witness has a headed, coordinate-unique list. -/
theorem fixable_exists_headed_nodup {n : ℕ} [NeZero n]
    (f : (Fin n → Bool) → Bool) (hf : Fixable f) :
    ∃ h : HeadedDL n, h.toDL.coords.Nodup ∧ h.toDL.eval = f := by
  obtain ⟨r, hrdup, hreq⟩ := fixable_exists_nodup_dl f hf
  cases r with
  | const c =>
      refine ⟨⟨0, true, c, .const c⟩, ?_, ?_⟩
      · simp [HeadedDL.toDL, DL.coords]
      · funext x
        simpa [HeadedDL.toDL, DL.eval] using congrFun hreq x
  | node i b o tail =>
      refine ⟨⟨i, b, o, tail⟩, ?_, ?_⟩
      · exact hrdup
      · exact hreq

#print axioms fixable_exists_headed_nodup

end MajN3
