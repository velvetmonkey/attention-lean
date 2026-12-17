import AttentionLean.MajN3PairKill

open Classical

noncomputable section

namespace MajN3

/-- Under the inductive lower bound, a majority-computing family of
    headed lists must have one tested sign and distinct first coordinates. -/
theorem headed_list_purity {n k : ℕ} [NeZero n] (hk : 1 ≤ k)
    (lower : ∀ w : Fin k → (Fin n → Bool) → Bool,
      (∀ i, Fixable (w i)) → ∀ agg : (Fin k → Bool) → Bool,
        (fun x => agg (fun i => w i x)) ≠ (maj : (Fin n → Bool) → Bool))
    (d : Fin (k + 2) → Fin (n + 2))
    (b c : Fin (k + 2) → Bool)
    (tail : Fin (k + 2) → DL (n + 2))
    (agg : (Fin (k + 2) → Bool) → Bool)
    (heq : (fun x => agg (fun i =>
        (DL.node (d i) (b i) (c i) (tail i)).eval x)) =
      (maj : (Fin (n + 2) → Bool) → Bool)) :
    (∃ sign : Bool, ∀ i, b i = sign) ∧ Function.Injective d := by
  let w (i : Fin (k + 2)) (x : Fin (n + 2) → Bool) : Bool :=
    (DL.node (d i) (b i) (c i) (tail i)).eval x
  haveI : NeZero (n + 2) := ⟨by omega⟩
  have hfix : ∀ i, Fixable (w i) := by
    intro i
    exact dl_fixable (DL.node (d i) (b i) (c i) (tail i))
  have hface (i : Fin (k + 2)) (x : Fin (n + 2) → Bool)
      (hx : x (d i) = b i) : w i x = c i := by
    simp [w, DL.eval, hx]
  have hpair : ∀ a a' : Fin (k + 2), a' ≠ a → b a = b a' := by
    intro a a' haa'
    by_cases hbb : b a = b a'
    · exact hbb
    · have hba' : b a' = !(b a) := by
        cases h1 : b a <;> cases h2 : b a' <;> simp_all
      by_cases hdd : d a' = d a
      · cases hb : b a
        · have hb' : b a' = true := by simpa [hb] using hba'
          exact False.elim (opposite_same_pair_kill hk lower w hfix agg
            heq a' a (d a) (c a') (c a)
            (fun x hx => hface a' x (by simpa [hdd, hb'] using hx))
            (fun x hx => hface a x (by simpa [hb] using hx)))
        · have hb' : b a' = false := by simpa [hb] using hba'
          exact False.elim (opposite_same_pair_kill hk lower w hfix agg
            heq a a' (d a) (c a) (c a')
            (fun x hx => hface a x (by simpa [hb] using hx))
            (fun x hx => hface a' x (by simpa [hdd, hb'] using hx)))
      · exact False.elim (mixed_pair_kill lower w hfix agg heq
          a a' haa' (d a) (d a') hdd (b a) (c a) (c a')
          (fun x hx => hface a x hx)
          (fun x hx => hface a' x (by simpa [hba'] using hx)))
  have hsign : ∀ i, b i = b 0 := by
    intro i
    by_cases hi : i = 0
    · subst i
      rfl
    · exact hpair i 0 (Ne.symm hi)
  refine ⟨⟨b 0, hsign⟩, ?_⟩
  intro a a' hdd
  by_contra hneq
  have hbb : b a = b a' := hpair a a' (Ne.symm hneq)
  exact shared_pair_kill lower w hfix agg heq a a' (Ne.symm hneq)
    (d a) (b a) (c a) (c a')
    (fun x hx => hface a x hx)
    (fun x hx => hface a' x (by simpa [← hdd, ← hbb] using hx))

#print axioms headed_list_purity

end MajN3
