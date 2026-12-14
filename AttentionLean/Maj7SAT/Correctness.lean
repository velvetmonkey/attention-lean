/- SPDX-License-Identifier: MIT -/
import AttentionLean.Maj7SAT.Gates

/-!
Populate every variable from a canonical tuple, and recover decision lists
from any satisfying assignment. The decoding direction only needs the rows
of selectors, the evaluation clauses and the separation clauses.
-/

namespace Maj7SAT
open Var

/-- Prefix equality excludes the current input. -/
def Agree (p : Fin 5 → Program 7) (w : Fin 4) (x : Fin 128) : Prop :=
  ∀ y < x, table (p w.castSucc) y = table (p w.succ) y

open scoped Classical in
noncomputable def assignment (p : Fin 5 → Program 7) : Assignment
  | .wire w (.sel s i) => decide ((p w).coord s = i)
  | .wire w (.out x) => table (p w) x
  | .wire w (.val s x) => ((p w).suffix s.val).eval (point x)
  | .wire w .fallback => (p w).fallback
  | .wire w (.hit s x) => decide (point x ((p w).coord s) = (p w).bit s)
  | .wire w (.bit s) => (p w).bit s
  | .wire w (.ret s) => (p w).ret s
  | .diff w x y => decide (table (p w) (input true x) ≠ table (p w) (input false y))
  | .equal w x => decide (Agree p w x)

namespace Canonical
variable {p : Fin 5 → Program 7}

theorem witness_holds (h : Canonical p) (w : Fin 5) : Holds (assignment p) (witness w) := by
  simp only [witness, step, Holds.append, Holds.all, Holds.one_iff,
    Holds.equiv_iff, Holds.hit_iff, Holds.ite_iff, assignment, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s
    exact ⟨_, rfl, fun _ e => e.symm⟩
  · intro i
    obtain ⟨s, hs⟩ := (Finite.injective_iff_surjective.mp (h.perm w)) i
    exact ⟨s, hs, fun _ e => h.perm w (e.trans hs.symm)⟩
  · intro x
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · change ((p w).suffix 7).eval _ = _
      rw [Program.suffix_last]
      rfl
    · intro s
      refine ⟨fun i e => by subst i; rfl, ?_⟩
      simp only [Fin.val_castSucc, Fin.val_succ, Program.suffix_step, DL.eval]

theorem first_holds (h : Canonical p) : Holds (assignment p) firstTests := by
  simp only [firstTests, Holds.append, Holds.all, Holds.equiv_iff, Holds.atMostOne_iff,
    neg, Holds.unit, assignment, decide_eq_true_eq]
  refine ⟨⟨⟨fun i => (h.first i.succ).trans (h.first 0).symm, ?_⟩, ?_⟩, h.first 0⟩
  · exact fun _ i j hi hj => h.distinct (hi.trans hj.symm)
  · intro w
    have hw := h.bound w
    have h5 : (p w).coord 0 ≠ 5 := by omega
    have h6 : (p w).coord 0 ≠ 6 := by omega
    simp [Holds, assignment, h5, h6]

theorem separate_holds (h : Canonical p) (x y : Fin 64) :
    Holds (assignment p) (separate x y) := by
  simp only [separate, Holds.append, Holds.all, Holds.xor_iff,
    Holds.someTrue_iff, assignment, decide_eq_true_eq]
  refine ⟨fun _ => trivial, h.separates _ _ ?_⟩
  rw [input_label, input_label]
  decide

private theorem agree_next (w : Fin 4) (x : Fin 128) (hx : x.val + 1 < 128) :
    Agree p w ⟨x.val + 1, hx⟩ ↔
      Agree p w x ∧ table (p w.castSucc) x = table (p w.succ) x := by
  constructor
  · exact fun g => ⟨fun i hi => g i (Nat.lt_succ_of_lt hi), g x (Nat.lt_succ_self _)⟩
  · rintro ⟨g, e⟩ i hi
    rcases lt_or_eq_of_le (show i ≤ x from Nat.le_of_lt_succ hi) with lt | rfl
    · exact g i lt
    · exact e

theorem ordered_holds (h : Canonical p) (w : Fin 4) : Holds (assignment p) (ordered w) := by
  simp only [ordered, pos, Holds.append, Holds.unit, Holds.all, assignment, decide_eq_true_eq]
  refine ⟨fun i hi => False.elim (by omega), fun x => ?_⟩
  simp only [orderRow, Holds.append, Holds.order_iff, assignment, decide_eq_true_eq]
  constructor
  · intro g
    exact Pi.apply_le_of_toLex (h.sorted (Fin.castSucc_le_succ w)) g
  · split
    · simp only [Holds.prefix_iff, assignment, decide_eq_true_eq]
      exact agree_next _ _ _
    · exact Holds.nil

theorem encode (h : Canonical p) : Holds (assignment p) clauses := by
  simp only [clauses, Holds.append, Holds.all]
  exact ⟨⟨⟨h.witness_holds, h.first_holds⟩, h.separate_holds⟩, h.ordered_holds⟩

end Canonical

/-- Read the selected coordinate at every stage, then follow the value wires
    backwards from the default to recover the whole output table. -/
theorem decode_witness {a : Assignment} {w : Fin 5} (h : Holds a (witness w)) :
    ∃ p : Program 7, ∀ x, a (wire w (.out x)) = table p x := by
  simp only [witness, step, Holds.append, Holds.all, Holds.one_iff,
    Holds.equiv_iff, Holds.hit_iff, Holds.ite_iff] at h
  choose i hi using fun s => (h.1.1 s).exists
  let p : Program 7 :=
    ⟨i, fun s => a (wire w (.bit s)), fun s => a (wire w (.ret s)), a (wire w .fallback)⟩
  refine ⟨p, fun x => ?_⟩
  obtain ⟨⟨out, last⟩, steps⟩ := h.2 x
  have values (s : Fin 8) :
      a (wire w (.val s x)) = (p.suffix s.val).eval (point x) := by
    induction s using Fin.reverseInduction with
    | last =>
      rw [Fin.val_last, Program.suffix_last]
      exact last
    | cast s ih =>
      rw [(steps s).2, (steps s).1 _ (hi s), ih, Fin.val_castSucc,
        Program.suffix_step, DL.eval, Fin.val_succ]
      simp only [p, decide_eq_true_eq]
  exact out.trans (values 0)

theorem decode {a : Assignment} (h : Holds a clauses) : Computes 5 := by
  simp only [clauses, Holds.append, Holds.all] at h
  choose p hp using fun w => decode_witness (h.1.1.1 w)
  have different (x y : Cube) (hx : maj x = true) (hy : maj y = false) :
      ∃ w, (p w).run x ≠ (p w).run y := by
    obtain ⟨i, rfl⟩ := input_covers hx
    obtain ⟨j, rfl⟩ := input_covers hy
    have hs := h.1.2 i j
    simp only [separate, Holds.append, Holds.all, Holds.xor_iff, Holds.someTrue_iff] at hs
    obtain ⟨w, hw⟩ := hs.2
    have ne := (hs.1 w).mp hw
    rw [hp, hp] at ne
    exact ⟨w, ne⟩
  refine ⟨fun w => (p w).run, fun w => dl_fixable ((p w).suffix 0),
    (witness_computable_iff_refines _ _).mpr ?_⟩
  intro x y he
  cases hx : maj x <;> cases hy : maj y
  · rfl
  · obtain ⟨w, ne⟩ := different y x hy hx
    exact (ne (he w).symm).elim
  · obtain ⟨w, ne⟩ := different x y hx hy
    exact (ne (he w)).elim
  · rfl

/-- The frozen, numbered CNF is satisfiable exactly when five fixable
    witnesses and some Boolean aggregator compute majority on seven bits. -/
theorem encoding_iff :
    (∃ a : ℕ → Bool, Std.Sat.CNF.Sat a frozenCNF) ↔ Computes 5 := by
  rw [numbered_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact decode ha
  · intro h
    obtain ⟨p, hp⟩ := canonical_of_computes h
    exact ⟨assignment p, hp.encode⟩

end Maj7SAT
