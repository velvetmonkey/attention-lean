/- SPDX-License-Identifier: MIT -/
import AttentionLean.Maj7SAT.Formula

/-! Clause semantics, from the numbered Std.Sat formula down to the local gates. -/

namespace Maj7SAT
open Std.Sat Var

def Holds (a : Assignment) (cs : Formula) : Prop :=
  ∀ c ∈ cs, ∃ l ∈ c, a l.1 = l.2

private theorem sat_toCNF (a : Assignment) (cs : Formula) :
    CNF.Sat a (toCNF cs) ↔ Holds a cs := by
  rw [CNF.sat_def, CNF.eval, Array.all_eq_true_iff_forall_mem]
  simp [toCNF, CNF.Clause.eval, Holds]

theorem numbered_iff :
    (∃ a : ℕ → Bool, CNF.Sat a frozenCNF) ↔ ∃ a, Holds a clauses := by
  constructor
  · rintro ⟨a, ha⟩
    rw [CNF.sat_def, frozenCNF, CNF.eval_relabel] at ha
    exact ⟨_, (sat_toCNF _ _).mp ha⟩
  · rintro ⟨a, ha⟩
    let b := Function.extend Var.index a (fun _ => false)
    refine ⟨b, CNF.sat_relabel ?_⟩
    have eq : b ∘ Var.index = a :=
      funext fun v => index_injective.extend_apply a (fun _ => false) v
    rw [eq]
    exact (sat_toCNF _ _).mpr ha

namespace Holds
variable {n : ℕ} {a : Assignment}

@[simp] theorem nil : Holds a [] := by simp [Holds]

@[simp] theorem append {cs ds : Formula} :
    Holds a (cs ++ ds) ↔ Holds a cs ∧ Holds a ds := by
  simp only [Holds, List.forall_mem_append]

@[simp] theorem all {f : Fin n → Formula} :
    Holds a (each f) ↔ ∀ i, Holds a (f i) := by
  simp only [Holds, each, List.forall_mem_flatMap, List.mem_finRange, forall_const]

@[simp] theorem unit {v : Var} {b : Bool} : Holds a [[(v, b)]] ↔ a v = b := by
  simp [Holds]

@[simp] theorem someTrue_iff {f : Fin n → Var} :
    Holds a (someTrue f) ↔ ∃ i, a (f i) = true := by
  simp [Holds, someTrue, pos, List.mem_finRange]

@[simp] theorem atMostOne_iff {f : Fin n → Var} :
    Holds a (atMostOne f) ↔ ∀ i j, a (f i) = true → a (f j) = true → i = j := by
  have pair (i j : Fin n) :
      Holds a (if i < j then [[neg (f i), neg (f j)]] else []) ↔
        (i < j → a (f i) = false ∨ a (f j) = false) := by
    split <;> simp_all [Holds, neg]
  simp only [atMostOne, pairs, all, pair]
  constructor
  · intro h i j hi hj
    rcases lt_trichotomy i j with lt | eq | gt
    · have hlt := h i j lt
      simp [hi, hj] at hlt
    · exact eq
    · have hgt := h j i gt
      simp [hi, hj] at hgt
  · intro h i j lt
    by_contra! h'
    simp at h'
    exact lt.ne (h i j h'.1 h'.2)

@[simp] theorem one_iff {f : Fin 7 → Var} :
    Holds a (one f) ↔ ∃! i, a (f i) = true := by
  rw [one, append, someTrue_iff, atMostOne_iff]
  exact ⟨fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, fun j hj => h j i hj hi⟩,
    fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, fun j k hj hk => (h j hj).trans (h k hk).symm⟩⟩

@[simp] theorem equiv_iff {u v : Var} : Holds a (equivGate u v) ↔ a u = a v := by
  simp only [equivGate, Holds, List.forall_mem_cons, List.exists_mem_cons_iff, pos, neg]
  cases a u <;> cases a v <;> simp

@[simp] theorem ite_iff {out cond yes no : Var} :
    Holds a (iteGate out cond yes no) ↔
      a out = (if a cond then a yes else a no) := by
  simp only [iteGate, Holds, List.forall_mem_cons, List.exists_mem_cons_iff, pos, neg]
  cases a cond <;> cases a out <;> simp

@[simp] theorem hit_iff {sel hit bit : Var} {v : Bool} :
    Holds a (hitGate sel hit bit v) ↔
      (a sel = true → a hit = decide (v = a bit)) := by
  simp only [hitGate, Holds, List.forall_mem_cons, List.exists_mem_cons_iff, pos, neg]
  cases a sel <;> cases a hit <;> cases v <;> cases a bit <;> simp

@[simp] theorem xor_iff {u v d : Var} :
    Holds a (xorGate u v d) ↔ (a d = true ↔ a u ≠ a v) := by
  simp only [xorGate, Holds, List.forall_mem_cons, List.exists_mem_cons_iff, pos, neg]
  cases a u <;> cases a v <;> cases a d <;> simp

@[simp] theorem order_iff {prev u v : Var} :
    Holds a (orderGate prev u v) ↔ (a prev = true → a u ≤ a v) := by
  simp only [orderGate, Holds, List.forall_mem_cons, List.exists_mem_cons_iff, pos, neg]
  cases a prev <;> cases a u <;> cases a v <;> simp

@[simp] theorem prefix_iff {prev u v next : Var} :
    Holds a (prefixGate prev u v next) ↔
      (a next = true ↔ a prev = true ∧ a u = a v) := by
  simp only [prefixGate, Holds, List.forall_mem_cons, List.exists_mem_cons_iff, pos, neg]
  cases a next <;> cases a prev <;> cases a u <;> cases a v <;> simp

end Holds
end Maj7SAT
