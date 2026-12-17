import AttentionLean.MajN3Step

namespace MajN3

/-- A lower bound for `K` witnesses also excludes any smaller family. -/
theorem no_smaller_of_no_k {n k K : ℕ} [NeZero n] (hk : k ≤ K)
    (hK : ∀ w : Fin K → (Fin n → Bool) → Bool,
      (∀ i, Fixable (w i)) →
      ∀ agg : (Fin K → Bool) → Bool,
        (fun x => agg (fun i => w i x)) ≠
          (maj : (Fin n → Bool) → Bool)) :
    ∀ w : Fin k → (Fin n → Bool) → Bool,
      (∀ i, Fixable (w i)) →
      ∀ agg : (Fin k → Bool) → Bool,
        (fun x => agg (fun i => w i x)) ≠
          (maj : (Fin n → Bool) → Bool) := by
  intro w hfix agg heq
  let w' : Fin K → (Fin n → Bool) → Bool := fun i =>
    if h : i.val < k then w ⟨i.val, h⟩ else fun _ => false
  let agg' : (Fin K → Bool) → Bool := fun v =>
    agg (fun i => v (Fin.castLE hk i))
  have hfix' : ∀ i, Fixable (w' i) := by
    intro i
    dsimp [w']
    split
    · exact hfix _
    · exact dl_fixable (DL.const false)
  have heq' : (fun x => agg' (fun i => w' i x)) =
      (maj : (Fin n → Bool) → Bool) := by
    funext x
    have hv : (fun i : Fin k => w' (Fin.castLE hk i) x) =
        (fun i => w i x) := by
      funext i
      simp [w', Fin.castLE, i.isLt]
    simpa only [agg', hv] using congrFun heq x
  exact hK w' hfix' agg' heq'

#print axioms no_smaller_of_no_k

end MajN3
