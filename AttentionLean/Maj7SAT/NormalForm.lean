/- SPDX-License-Identifier: MIT -/
import AttentionLean.WitnessMaj7SignPurity

/-!
The SAT encoder tests exactly seven distinct coordinates. We build such lists
directly from Fixable, including the case where a restriction is constant.
Then we normalize the five first tests and sort the output tables.
-/

namespace Maj7SAT

abbrev Cube := Fin 7 → Bool

/-- Input indices are little endian, as in the frozen Python encoder. -/
def point (x : Fin 128) : Cube := fun i => x.val.testBit i.val

/-- A fixed-length decision list. The permutation constraint is separate. -/
structure Program (n : ℕ) where
  coord : Fin n → Fin 7
  bit : Fin n → Bool
  ret : Fin n → Bool
  fallback : Bool

namespace Program

variable {n : ℕ}

def suffix (p : Program n) (s : ℕ) : DL 7 :=
  ((List.finRange n).drop s).foldr
    (fun j => DL.node (p.coord j) (p.bit j) (p.ret j)) (.const p.fallback)

def run (p : Program n) : Cube → Bool := (p.suffix 0).eval

theorem suffix_last (p : Program n) : p.suffix n = .const p.fallback := by
  unfold suffix
  rw [List.drop_eq_nil_of_le (by simp)]
  rfl

theorem suffix_step (p : Program n) (s : Fin n) :
    p.suffix s.val = .node (p.coord s) (p.bit s) (p.ret s) (p.suffix (s.val + 1)) := by
  have h : s.val < (List.finRange n).length := by simp
  unfold suffix
  rw [List.drop_eq_getElem_cons h]
  simp


theorem run_first (p : Program 7) (x : Cube) (h : x (p.coord 0) = p.bit 0) :
    p.run x = p.ret 0 := by
  unfold run
  rw [show (0 : ℕ) = (0 : Fin 7).val from rfl, p.suffix_step]
  simp [DL.eval, h]

def cons (i : Fin 7) (b c : Bool) (p : Program n) : Program (n + 1) :=
  ⟨Fin.cons i p.coord, Fin.cons b p.bit, Fin.cons c p.ret, p.fallback⟩

theorem run_cons (i : Fin 7) (b c : Bool) (p : Program n) (x : Cube) :
    (cons i b c p).run x = if x i = b then c else p.run x := by
  simp [run, suffix, List.finRange_succ, List.foldr_map, cons, DL.eval]

/-- At each step select a fresh forcing coordinate. If the forcing coordinate
    is outside the support, the function is constant, so any unused one works. -/
private theorem on_support (n : ℕ) (L : Finset (Fin 7)) (hL : L.card = n)
    (f : Cube → Bool) (hf : Fixable f)
    (dep : ∀ x y : Cube, (∀ j ∈ L, x j = y j) → f x = f y) :
    ∃ p : Program n, Function.Injective p.coord ∧ (∀ j, p.coord j ∈ L) ∧ p.run = f := by
  induction n generalizing L f with
  | zero =>
    have h : L = ∅ := Finset.card_eq_zero.mp hL
    refine ⟨⟨Fin.elim0, Fin.elim0, Fin.elim0, f (fun _ => false)⟩,
      Function.injective_of_subsingleton _, fun j => Fin.elim0 j, ?_⟩
    funext x
    exact dep _ _ (by simp [h])
  | succ n ih =>
    obtain ⟨b, c, i, hi, face⟩ :
        ∃ (b c : Bool) (i : Fin 7), i ∈ L ∧ ∀ x : Cube, x i = b → f x = c := by
      obtain ⟨j, b, c, h⟩ := fixable_halfcube_const hf
      by_cases hj : j ∈ L
      · exact ⟨b, c, j, hj, h⟩
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
      refine ⟨b, c, i, hi, fun x _ => ?_⟩
      apply Eq.trans _ (h (Function.update x j b) (Function.update_self ..))
      apply dep
      intro k hk
      rw [Function.update_of_ne (show k ≠ j from fun e => hj (e ▸ hk))]
    have hcard : (L.erase i).card = n := by rw [Finset.card_erase_of_mem hi, hL, Nat.add_sub_cancel]
    obtain ⟨p, inj, mem, heq⟩ := ih (L.erase i) hcard _
      (fixable_update_restrict hf i (!b)) (by
        intro x y he
        apply dep
        intro j hj
        by_cases e : j = i
        · subst j
          simp
        · simpa only [Function.update_of_ne e] using he j (Finset.mem_erase.mpr ⟨e, hj⟩))
    refine ⟨cons i b c p, Fin.cons_injective_of_injective ?_ inj, ?_, ?_⟩
    · rintro ⟨j, h⟩
      exact (Finset.mem_erase.mp (mem j)).1 h
    · intro j
      cases j using Fin.cases with
      | zero => simpa [cons] using hi
      | succ j => simpa [cons] using (Finset.mem_erase.mp (mem j)).2
    · funext x
      rw [run_cons, heq]
      by_cases hx : x i = b
      · rw [ite_eq_left hx, face x hx]
      · rw [ite_eq_right hx]
        have h : (!b) = x i := Bool.not_eq.mpr (Ne.symm hx)
        simp only [h, Function.update_eq_self]

theorem of_fixable {f : Cube → Bool} (hf : Fixable f) :
    ∃ p : Program 7, Function.Injective p.coord ∧ p.run = f := by
  obtain ⟨p, inj, _, h⟩ := on_support 7 Finset.univ (by simp) f hf
    (fun x y h => congrArg f (funext fun j => h j (Finset.mem_univ _)))
  exact ⟨p, inj, h⟩

/-- Flip the tested bits when complementing the input. The output bits stay
    unchanged since we only need to preserve separation of opposite labels. -/
def rename (p : Program n) (σ : Equiv.Perm (Fin 7)) (b : Bool) : Program n :=
  { p with coord := σ ∘ p.coord, bit := fun s => p.bit s ^^ b }

theorem run_rename (p : Program n) (σ : Equiv.Perm (Fin 7)) (b : Bool) (x : Cube) :
    (p.rename σ b).run x = p.run (fun j => x (σ j) ^^ b) := by
  simp only [run, suffix, List.drop_zero, rename, Function.comp_apply]
  induction List.finRange n with
  | nil => rfl
  | cons s l ih =>
    simp only [List.foldr_cons, DL.eval, ih]
    have eq : x (σ (p.coord s)) = (p.bit s ^^ b) ↔
        (x (σ (p.coord s)) ^^ b) = p.bit s := by
      cases b <;> cases x (σ (p.coord s)) <;> cases p.bit s <;> decide
    simp only [eq]

end Program

/-- All 128 inputs occur in the SAT tables. -/
theorem point_surjective : Function.Surjective point := by
  suffices Function.Bijective point from this.2
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Cube]⟩
  intro x y h
  have he : (⟨x⟩ : BitVec 7) = ⟨y⟩ :=
    BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => congrFun h ⟨i, hi⟩
  exact congrArg BitVec.toFin he

private theorem maj_rename (σ : Equiv.Perm (Fin 7)) (b : Bool) (x : Cube) :
    maj (fun j => x (σ j) ^^ b) = (maj x ^^ b) := by
  have perm (f : Cube) : maj (fun j => f (σ j)) = maj f := by
    unfold maj
    rw [Finset.card_equiv σ (t := Finset.univ.filter fun i => f i = true)
      (s := Finset.univ.filter fun i => f (σ i) = true) (by simp)]
  rw [perm (fun j => x j ^^ b)]
  cases b
  · simp
  · have hc := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i => x i = true)
    simp at hc
    rw [Bool.eq_iff_iff]
    simp [maj]
    omega

def Computes (k : ℕ) : Prop :=
  ∃ w : Fin k → Cube → Bool, (∀ i, Fixable (w i)) ∧
    ∃ agg : (Fin k → Bool) → Bool, (fun x => agg (fun i => w i x)) = maj

def table (p : Program 7) : Fin 128 → Bool := fun x => p.run (point x)

/-- A representative satisfying all three symmetry choices of the frozen run. -/
structure Canonical (p : Fin 5 → Program 7) : Prop where
  perm : ∀ w, Function.Injective (p w).coord
  first : ∀ w, (p w).bit 0 = false
  bound : ∀ w, ((p w).coord 0).val < 5
  distinct : Function.Injective (fun w => (p w).coord 0)
  sorted : Monotone (fun w => toLex (table (p w)))
  separates : ∀ x y : Cube, maj x ≠ maj y → ∃ w, (p w).run x ≠ (p w).run y

/-- Sign purity and no shared face apply before any symmetry is used.
    Rename the five distinct first coordinates into 0..4, complement all
    inputs if necessary, then sort by the transformed output tables. -/
theorem canonical_of_computes (h : Computes 5) : ∃ p, Canonical p := by
  obtain ⟨w, hf, agg, heq⟩ := h
  choose p hinj hr using fun i => Program.of_fixable (hf i)
  have face (i : Fin 5) (x : Cube) (hx : x ((p i).coord 0) = (p i).bit 0) :
      w i x = (p i).ret 0 := by rw [← hr i]; exact (p i).run_first x hx
  obtain ⟨b, hb⟩ := maj7_five_witness_sign_purity w hf agg heq
  have sign (i : Fin 5) : (p i).bit 0 = b := hb i _ _ _ (face i)
  have heads : Function.Injective (fun i => (p i).coord 0) := by
    intro i j e
    change (p i).coord 0 = (p j).coord 0 at e
    by_contra ne
    apply maj7_no_shared_face_pair w hf agg heq i j (Ne.symm ne)
      ((p i).coord 0) b ((p i).ret 0) ((p j).ret 0)
    · intro x hx
      exact face i x (hx.trans (sign i).symm)
    · intro x hx
      exact face j x (by rw [← e, hx, sign])
  let embed : Fin 5 → Fin 7 := Fin.castLE (by decide)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ embed heads
    (by intro i j e; exact Fin.ext (congrArg (Fin.val (n := 7)) e))
  let q := fun i => (p i).rename σ b
  let key := fun i => toLex (table (q i))
  let τ := Tuple.sort key
  refine ⟨q ∘ τ, fun i => σ.injective.comp (hinj _), ?_, ?_, ?_,
    Tuple.monotone_sort key, ?_⟩
  · intro i
    change ((p (τ i)).bit 0 ^^ b) = false
    rw [sign]
    simp
  · intro i
    change (σ ((p (τ i)).coord 0)).val < 5
    rw [hσ]
    exact (τ i).isLt
  · exact σ.injective.comp (heads.comp τ.injective)
  · intro x y hxy
    by_contra! same
    have eq := (witness_computable_iff_refines maj w).mp ⟨agg, heq⟩
      (fun j => x (σ j) ^^ b) (fun j => y (σ j) ^^ b) (by
        intro i
        obtain ⟨k, rfl⟩ := τ.surjective i
        simpa only [Function.comp_apply, q, Program.run_rename, hr] using same k)
    rw [maj_rename, maj_rename] at eq
    exact hxy (by cases b <;> simpa using eq)

end Maj7SAT
