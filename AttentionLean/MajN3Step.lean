import AttentionLean.MajN3HeadedNormal
import AttentionLean.MajN3UniformFirst

open Classical

noncomputable section

namespace MajN3

/-- The two-witness descent and the four-coordinate collision advance
    the lower bound by two input bits and two witnesses. -/
theorem odd_step (m : ℕ) (hm : 2 ≤ m)
    (lower : ∀ w : Fin (2 * m - 3) →
        (Fin (2 * m + 1) → Bool) → Bool,
      (∀ i, Fixable (w i)) →
      ∀ agg : (Fin (2 * m - 3) → Bool) → Bool,
        (fun x => agg (fun i => w i x)) ≠
          (maj : (Fin (2 * m + 1) → Bool) → Bool)) :
    ∀ w : Fin ((2 * m - 3) + 2) →
        (Fin ((2 * m + 1) + 2) → Bool) → Bool,
      (∀ i, Fixable (w i)) →
      ∀ agg : (Fin ((2 * m - 3) + 2) → Bool) → Bool,
        (fun x => agg (fun i => w i x)) ≠
          (maj : (Fin ((2 * m + 1) + 2) → Bool) → Bool) := by
  intro w hfix agg heq
  let k := 2 * m - 3
  let n := 2 * m + 1
  haveI : NeZero n := ⟨by dsimp [n]; omega⟩
  haveI : NeZero (n + 2) := ⟨by dsimp [n]; omega⟩
  let h (i : Fin (k + 2)) : HeadedDL (n + 2) :=
    Classical.choose (fixable_exists_headed_nodup (w i) (hfix i))
  have hspec (i : Fin (k + 2)) :
      (h i).toDL.coords.Nodup ∧ (h i).toDL.eval = w i :=
    Classical.choose_spec (fixable_exists_headed_nodup (w i) (hfix i))
  let d (i : Fin (k + 2)) := (h i).coord
  let b (i : Fin (k + 2)) := (h i).tested
  let c (i : Fin (k + 2)) := (h i).output
  let tail (i : Fin (k + 2)) := (h i).tail
  have hnodup : ∀ i,
      ((DL.node (d i) (b i) (c i) (tail i)).coords).Nodup := by
    intro i
    exact (hspec i).1
  have heval : ∀ i x,
      (DL.node (d i) (b i) (c i) (tail i)).eval x = w i x := by
    intro i x
    exact congrFun (hspec i).2 x
  have heq' : (fun x => agg (fun i =>
      (DL.node (d i) (b i) (c i) (tail i)).eval x)) =
      (maj : (Fin (n + 2) → Bool) → Bool) := by
    funext x
    have hv : (fun i => (DL.node (d i) (b i) (c i) (tail i)).eval x) =
        (fun i => w i x) := by
      funext i
      exact heval i x
    rw [hv]
    exact congrFun heq x
  obtain ⟨⟨sign, hsign⟩, hd⟩ :=
    headed_list_purity (n := n) (k := k) (by dsimp [k]; omega)
      lower d b c tail agg heq'
  have hnodup' : ∀ i,
      ((DL.node (d i) sign (c i) (tail i)).coords).Nodup := by
    intro i
    simpa only [← hsign i] using hnodup i
  have heq'' : (fun x => agg (fun i =>
      (DL.node (d i) sign (c i) (tail i)).eval x)) =
      (maj : (Fin (n + 2) → Bool) → Bool) := by
    funext x
    have hv : (fun i => (DL.node (d i) sign (c i) (tail i)).eval x) =
        (fun i => (DL.node (d i) (b i) (c i) (tail i)).eval x) := by
      funext i
      rw [hsign i]
    rw [hv]
    exact congrFun heq' x
  have hk : 2 * (m + 1) - 3 = k + 2 := by dsimp [k]; omega
  have hn : 2 * (m + 1) + 1 = n + 2 := by dsimp [n]; omega
  have hbad := no_majority_of_uniform_first_tests (m + 1) (by omega)
  rw [hk, hn] at hbad
  exact hbad d hd sign c tail hnodup' agg heq''

#print axioms odd_step

end MajN3
