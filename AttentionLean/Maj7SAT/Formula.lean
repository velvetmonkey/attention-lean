/- SPDX-License-Identifier: MIT -/
import AttentionLean.Maj7SAT.NormalForm
import Std.Sat.CNF.Dimacs

/-!
The default build(7, 5) in scripts/maj7_witness_sat_sb.py. Keep the clauses,
literals and variable numbers in file order so that Std.Sat.CNF.dimacs can
be compared byte for byte with the input to both DRAT checks.
-/

namespace Maj7SAT
open Std.Sat

/-- Variables local to one decision list. -/
inductive Wire
  | sel (s i : Fin 7)
  | out (x : Fin 128)
  | val (s : Fin 8) (x : Fin 128)
  | fallback
  | hit (s : Fin 7) (x : Fin 128)
  | bit (s : Fin 7)
  | ret (s : Fin 7)

inductive Var
  | wire (w : Fin 5) (v : Wire)
  | diff (w : Fin 5) (x y : Fin 64)
  | equal (w : Fin 4) (x : Fin 128)

-- PySAT allocates by first use. Row zero creates the default and all
-- test/return bits. Each subsequent row creates exactly 16 variables.
private def rowStart (x : Fin 128) : ℕ := if x.val = 0 then 49 else 64 + 16 * x.val

def Wire.index : Wire → ℕ
  | .sel s i => 7 * s.val + i.val
  | .out x => rowStart x
  | .val s x =>
    if s.val = 0 then rowStart x + 1
    else if s.val = 7 then rowStart x + 2
    else if x.val = 0 then 52 + 4 * s.val else rowStart x + 2 + 2 * s.val
  | .fallback => 52
  | .hit s x => if x.val = 0 then 53 + 4 * s.val else rowStart x + 3 + 2 * s.val
  | .bit s => 54 + 4 * s.val
  | .ret s => 55 + 4 * s.val

/-- Zero-based for Std.Sat. The DIMACS printer adds one. -/
def Var.index : Var → ℕ
  | .wire w v => 2112 * w.val + v.index
  | .diff w x y => 10560 + 320 * x.val + 5 * y.val + w.val
  | .equal w x => 31040 + 128 * w.val + x.val

private theorem wire_lt (v : Wire) : v.index < 2112 := by
  cases v <;> simp only [Wire.index, rowStart] <;> (try split_ifs) <;> omega

set_option maxHeartbeats 2000000 in
private theorem wire_injective : Function.Injective Wire.index := by
  intro u v
  cases u <;> cases v <;> simp only [Wire.index, rowStart] <;>
    intro h <;> (try split_ifs at h) <;> first | trivial | omega | (congr 1 <;> omega)

theorem index_injective : Function.Injective Var.index := by
  intro u v h
  cases u <;> cases v <;> simp only [Var.index] at h
  all_goals try have hu := wire_lt (by assumption)
  case wire.wire w a w' a' =>
    have ha := wire_lt a
    have ha' := wire_lt a'
    have hw : w = w' := by omega
    subst w'
    exact congrArg (Var.wire w) (wire_injective (by omega))
  all_goals first | omega | (congr 1 <;> omega)

/-- Positive and negative rows in increasing input index order. -/
def rows (b : Bool) : List (Fin 128) :=
  (List.finRange 128).filter fun x => maj (point x) == b

set_option maxRecDepth 8192 in
theorem rows_length (b : Bool) : (rows b).length = 64 := by
  cases b <;> decide

def input (b : Bool) (x : Fin 64) : Fin 128 :=
  (rows b)[x.val]'(by rw [rows_length]; exact x.isLt)

theorem input_label (b : Bool) (x : Fin 64) : maj (point (input b x)) = b := by
  have h : input b x ∈ rows b := List.getElem_mem ..
  exact beq_iff_eq.mp (List.mem_filter.mp h).2

theorem input_covers {x : Cube} {b : Bool} (h : maj x = b) :
    ∃ i, point (input b i) = x := by
  obtain ⟨j, rfl⟩ := point_surjective x
  have hj : j ∈ rows b := List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr h⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hj
  exact ⟨⟨i, by rwa [rows_length] at hi⟩, congrArg point he⟩

abbrev Formula := List (List (Literal Var))
abbrev Assignment := Var → Bool

open Var

def pos (v : Var) : Literal Var := (v, true)
def neg (v : Var) : Literal Var := (v, false)

def each {n : ℕ} (f : Fin n → Formula) : Formula :=
  (List.finRange n).flatMap f

def pairs {n : ℕ} (f : Fin n → Fin n → Formula) : Formula :=
  each fun i => each fun j => if i < j then f i j else []

def someTrue {n : ℕ} (f : Fin n → Var) : Formula :=
  [(List.finRange n).map fun i => pos (f i)]

def atMostOne {n : ℕ} (f : Fin n → Var) : Formula :=
  pairs fun i j => [[neg (f i), neg (f j)]]

def one (f : Fin 7 → Var) : Formula := someTrue f ++ atMostOne f

def equivGate (a b : Var) : Formula :=
  [[neg a, pos b], [pos a, neg b]]

def iteGate (out cond yes no : Var) : Formula :=
  [[neg cond, neg yes, pos out], [neg cond, pos yes, neg out],
   [pos cond, neg no, pos out], [pos cond, pos no, neg out]]

def hitGate (sel hit bit : Var) (value : Bool) : Formula :=
  [[neg sel, neg hit, (bit, value)], [neg sel, pos hit, (bit, !value)]]

def xorGate (a b d : Var) : Formula :=
  [[neg a, neg b, neg d], [pos a, pos b, neg d],
   [pos a, neg b, pos d], [neg a, pos b, pos d]]

def step (w : Fin 5) (x : Fin 128) (s : Fin 7) : Formula :=
  (each fun i => hitGate (wire w (.sel s i)) (wire w (.hit s x))
    (wire w (.bit s)) (point x i)) ++
  iteGate (wire w (.val s.castSucc x)) (wire w (.hit s x)) (wire w (.ret s))
    (wire w (.val s.succ x))

def witness (w : Fin 5) : Formula :=
  (each fun s => one fun i => wire w (.sel s i)) ++
  (each fun i => one fun s => wire w (.sel s i)) ++
  (each fun x =>
    equivGate (wire w (.out x)) (wire w (.val 0 x)) ++
    equivGate (wire w (.val 7 x)) (wire w .fallback) ++
    each (step w x))

def firstTests : Formula :=
  (each fun w : Fin 4 => equivGate (wire w.succ (.bit 0)) (wire 0 (.bit 0))) ++
  (each fun i => atMostOne fun w => wire w (.sel 0 i)) ++
  (each fun w => [[neg (wire w (.sel 0 5))], [neg (wire w (.sel 0 6))]]) ++
  [[neg (wire 0 (.bit 0))]]

def separate (x y : Fin 64) : Formula :=
  (each fun w => xorGate (wire w (.out (input true x)))
    (wire w (.out (input false y))) (diff w x y)) ++
  someTrue fun w => diff w x y

def orderGate (prev a b : Var) : Formula :=
  [[neg prev, neg a, pos b]]

def prefixGate (prev a b next : Var) : Formula :=
  [[neg next, pos prev], [neg next, neg a, pos b], [neg next, pos a, neg b],
   [neg prev, pos a, pos b, pos next], [neg prev, neg a, neg b, pos next]]

def orderRow (w : Fin 4) (x : Fin 128) : Formula :=
  let a := wire w.castSucc (.out x)
  let b := wire w.succ (.out x)
  orderGate (equal w x) a b ++
    if h : x.val + 1 < 128 then prefixGate (equal w x) a b (equal w ⟨x.val + 1, h⟩)
    else []

def ordered (w : Fin 4) : Formula :=
  [[pos (equal w 0)]] ++ each (orderRow w)

def clauses : Formula :=
  each witness ++ firstTests ++ (each fun x => each (separate x)) ++ each ordered

def toCNF (cs : Formula) : CNF Var :=
  ⟨(cs.map CNF.Clause.ofLiterals).toArray⟩

def frozenCNF : CNF ℕ := (toCNF clauses).relabel Var.index

end Maj7SAT
