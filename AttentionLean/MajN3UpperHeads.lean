import AttentionLean.MajN3Heads
import AttentionLean.MajN3Upper
import AttentionLean.WitnessMaj7Lower
open Classical

namespace MajN3

/-- tests of earlier coords = false -> output false, else true -/
def earlier {n} : List (Fin n) → DL n
  | [] => .const true
  | i :: t => .node i false false (earlier t)

theorem earlier_eval {n} (l : List (Fin n)) (x) : (earlier l).eval x = l.all (fun i => x i) := by
  induction l with
  | nil => rfl
  | cons i t ih => cases h : x i <;> simp [earlier, DL.eval, h, ih]

/-- list for position `i+1`; reserved bit is position 0 -/
def Ldl (m : ℕ) (i : Fin (2*m)) : DL (2*m+1) :=
  .node i.succ true true (.node 0 false false
    (earlier ((List.finRange (2*m)).filter (· < i) |>.map Fin.succ)))

theorem Ldl_eval (m) (i : Fin (2*m)) (x) :
    (Ldl m i).eval x = (x i.succ || (x 0 && decide (∀ j < i, x j.succ = true))) := by
  cases h : x i.succ <;> cases h0 : x 0 <;>
    simp [Ldl, DL.eval, h, h0, earlier_eval, List.all_eq]

theorem boost_ofFn (k : ℕ) (f : Fin k → Bool) (y : Bool) :
    boost y (List.ofFn f) = List.ofFn (fun i => (f i || (y && decide (∀ j < i, f j = true)))) := by
  induction k generalizing y with
  | zero => simp [boost]
  | succ k ih =>
    rw [List.ofFn_succ, boost, ih, List.ofFn_succ]
    congr 1
    · simp
    · congr 1; funext i
      congr 1
      rw [Bool.and_assoc]
      congr 1
      rw [Bool.eq_iff_iff]
      simp [Fin.forall_fin_succ, Fin.succ_lt_succ_iff]

theorem bitCount_ofFn (k) (f : Fin k → Bool) :
    bitCount (List.ofFn f) = (Finset.univ.filter fun i => f i = true).card := by
  rw [Finset.card_filter, bitCount, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : f i <;> simp [h]

theorem maj_odd_computable_by_n_minus_one_heads (m : ℕ) (hm : 1 ≤ m) : ∃ (d : ℕ) (h : Fin (2*m) → HardAttentionHead (2*m+1) d)
    (agg : (Fin (2*m) → Bool) → Bool),
    (fun x => agg (fun i => headOutput (h i) x)) = (maj : (Fin (2*m+1) → Bool) → Bool) := by
  choose h hh using fun i : Fin (2*m) => fixable_realizable_by_head₂ (dl_fixable (Ldl m i))
  refine ⟨2, h, fun v => decide (m + 1 ≤ (Finset.univ.filter fun i => v i = true).card), ?_⟩
  funext x
  simp only [hh, Ldl_eval]
  have t := boost_threshold m hm (List.ofFn fun i : Fin (2*m) => x i.succ) (by simp) (x 0)
  rw [boost_ofFn, bitCount_ofFn, bitCount_ofFn] at t
  have c : (Finset.univ.filter fun i : Fin (2*m+1) => x i = true).card =
     (Finset.univ.filter fun i : Fin (2*m) => x i.succ = true).card + (x 0).toNat := by
    rw [Fin.card_filter_univ_succ]
    cases x 0 <;> simp
  unfold maj
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, c]
  refine Iff.trans ?_ (t.trans ?_)
  · rfl
  · omega

end MajN3
