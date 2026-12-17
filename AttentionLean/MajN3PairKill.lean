import AttentionLean.MajN3UniformFirst
import AttentionLean.WitnessMaj7SignPurity

open Classical

noncomputable section

namespace MajN3

variable {n k : ℕ} [NeZero n]

/-- A balanced two-coordinate pin cannot make two witnesses constant if
    `k` witnesses cannot compute majority on the smaller cube. -/
theorem mixed_pair_kill
    (lower : ∀ w : Fin k → (Fin n → Bool) → Bool,
      (∀ i, Fixable (w i)) → ∀ agg : (Fin k → Bool) → Bool,
        (fun x => agg (fun i => w i x)) ≠ (maj : (Fin n → Bool) → Bool))
    (w : Fin (k + 2) → (Fin (n + 2) → Bool) → Bool)
    (hfix : ∀ i, Fixable (w i))
    (agg : (Fin (k + 2) → Bool) → Bool)
    (heq : (fun x => agg (fun i => w i x)) =
      (maj : (Fin (n + 2) → Bool) → Bool))
    (a a' : Fin (k + 2)) (haa' : a' ≠ a)
    (d e : Fin (n + 2)) (hde : e ≠ d)
    (b c c' : Bool)
    (hca : ∀ x, x d = b → w a x = c)
    (hca' : ∀ x, x e = !b → w a' x = c') : False := by
  obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq haa'
  obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hde
  obtain ⟨w', hfix', agg', heq'⟩ :=
    maj_witness_descent_pair (n := n) (k := k) w hfix agg heq
      a p d q b c c'
      (fun x hd _ => hca x hd)
      (fun x _ he => hca' x he)
  exact lower w' hfix' agg' heq'

/-- Two witnesses cannot be constant on the same halfcube. -/
theorem shared_pair_kill
    (lower : ∀ w : Fin k → (Fin n → Bool) → Bool,
      (∀ i, Fixable (w i)) → ∀ agg : (Fin k → Bool) → Bool,
        (fun x => agg (fun i => w i x)) ≠ (maj : (Fin n → Bool) → Bool))
    (w : Fin (k + 2) → (Fin (n + 2) → Bool) → Bool)
    (hfix : ∀ i, Fixable (w i))
    (agg : (Fin (k + 2) → Bool) → Bool)
    (heq : (fun x => agg (fun i => w i x)) =
      (maj : (Fin (n + 2) → Bool) → Bool))
    (a a' : Fin (k + 2)) (haa' : a' ≠ a)
    (d : Fin (n + 2)) (b c c' : Bool)
    (hca : ∀ x, x d = b → w a x = c)
    (hca' : ∀ x, x d = b → w a' x = c') : False := by
  obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq haa'
  obtain ⟨w', hfix', agg', heq'⟩ :=
    maj_witness_descent_pair (n := n) (k := k) w hfix agg heq
      a p d 0 b c c'
      (fun x hd _ => hca x hd)
      (fun x hd _ => hca' x hd)
  exact lower w' hfix' agg' heq'

/-- Opposite halfcubes of one coordinate cannot both occur, even for
    the same witness: a third witness pairs with one side. -/
theorem opposite_same_pair_kill (hk : 1 ≤ k)
    (lower : ∀ w : Fin k → (Fin n → Bool) → Bool,
      (∀ i, Fixable (w i)) → ∀ agg : (Fin k → Bool) → Bool,
        (fun x => agg (fun i => w i x)) ≠ (maj : (Fin n → Bool) → Bool))
    (w : Fin (k + 2) → (Fin (n + 2) → Bool) → Bool)
    (hfix : ∀ i, Fixable (w i))
    (agg : (Fin (k + 2) → Bool) → Bool)
    (heq : (fun x => agg (fun i => w i x)) =
      (maj : (Fin (n + 2) → Bool) → Bool))
    (a a' : Fin (k + 2)) (d : Fin (n + 2)) (c c' : Bool)
    (hpos : ∀ x, x d = true → w a x = c)
    (hneg : ∀ x, x d = false → w a' x = c') : False := by
  obtain ⟨l, hla, hla'⟩ :=
    Fin.exists_ne_and_ne_of_two_lt a a' (by omega : 2 < k + 2)
  obtain ⟨f, β, cl, hlface⟩ := fixable_halfcube_const (hfix l)
  by_cases hfd : f = d
  · rw [hfd] at hlface
    cases β
    · exact shared_pair_kill lower w hfix agg heq a' l hla' d false
        c' cl hneg hlface
    · exact shared_pair_kill lower w hfix agg heq a l hla d true
        c cl hpos hlface
  · cases β
    · exact mixed_pair_kill lower w hfix agg heq a l hla d f hfd
        true c cl hpos (by simpa using hlface)
    · exact mixed_pair_kill lower w hfix agg heq l a' (Ne.symm hla')
        f d (fun h => hfd h.symm) true cl c' hlface (by simpa using hneg)

#print axioms opposite_same_pair_kill

end MajN3
