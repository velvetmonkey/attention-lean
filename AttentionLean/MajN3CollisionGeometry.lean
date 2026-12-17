import AttentionLean.MajN3NoticeSound
import AttentionLean.MajN3Average

open Classical Finset

noncomputable section

namespace MajN3

def selectedOnes {n : ℕ} (sel : Fin 4 → Fin n) (v : FlipCase) :
    Finset (Fin n) :=
  (univ.filter fun j : Fin 4 => v.1.2 j = true).image sel

def caseOnes {n k : ℕ} (first : Fin k → Fin n) (sel : Fin 4 → Fin n)
    (chosen : Finset (Fin k)) (v : FlipCase) : Finset (Fin n) :=
  chosen.image first ∪ selectedOnes sel v

theorem selectedOnes_mem {n : ℕ} (sel : Fin 4 → Fin n)
    (hs : Function.Injective sel) (v : FlipCase) (j : Fin 4) :
    sel j ∈ selectedOnes sel v ↔ v.1.2 j = true := by
  constructor
  · intro h
    obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp h
    have hjeq : j' = j := hs heq
    subst j'
    exact (Finset.mem_filter.mp hj').2
  · intro h
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem caseOnes_selected_mem {n k : ℕ}
    (first : Fin k → Fin n) (sel : Fin 4 → Fin n)
    (hs : Function.Injective sel)
    (hdis : ∀ i j, first i ≠ sel j)
    (chosen : Finset (Fin k)) (v : FlipCase) (j : Fin 4) :
    sel j ∈ caseOnes first sel chosen v ↔ v.1.2 j = true := by
  rw [caseOnes, Finset.mem_union]
  constructor
  · rintro (hf | hs')
    · obtain ⟨i, -, heq⟩ := Finset.mem_image.mp hf
      exact False.elim ((hdis i j) heq)
    · exact (selectedOnes_mem sel hs v j).mp hs'
  · intro hj
    exact Or.inr ((selectedOnes_mem sel hs v j).mpr hj)

theorem caseOnes_first_mem {n k : ℕ}
    (first : Fin k → Fin n) (sel : Fin 4 → Fin n)
    (hf : Function.Injective first)
    (hdis : ∀ i j, first i ≠ sel j)
    (chosen : Finset (Fin k)) (v : FlipCase) (i : Fin k) :
    first i ∈ caseOnes first sel chosen v ↔ i ∈ chosen := by
  rw [caseOnes, Finset.mem_union]
  constructor
  · rintro (hfirst | hsel)
    · obtain ⟨i', hi', heq⟩ := Finset.mem_image.mp hfirst
      have hii : i' = i := hf heq
      simpa [hii] using hi'
    · obtain ⟨j, -, heq⟩ := Finset.mem_image.mp hsel
      exact False.elim ((hdis i j) heq.symm)
  · intro hi
    exact Or.inl (Finset.mem_image.mpr ⟨i, hi, rfl⟩)

theorem caseOnes_flip_not_mem {n k : ℕ}
    (first : Fin k → Fin n) (sel : Fin 4 → Fin n)
    (hs : Function.Injective sel)
    (hdis : ∀ i j, first i ≠ sel j)
    (chosen : Finset (Fin k)) (v : FlipCase) :
    sel v.1.1 ∉ caseOnes first sel chosen v := by
  rw [caseOnes_selected_mem first sel hs hdis chosen v v.1.1]
  intro h
  exact Bool.false_ne_true (v.2.symm.trans h)

theorem caseOnes_card {n k : ℕ}
    (first : Fin k → Fin n) (sel : Fin 4 → Fin n)
    (hf : Function.Injective first) (hs : Function.Injective sel)
    (hdis : ∀ i j, first i ≠ sel j)
    (chosen : Finset (Fin k)) (v : FlipCase) :
    (caseOnes first sel chosen v).card = chosen.card + fixedOnes v := by
  have hdisj : Disjoint (chosen.image first) (selectedOnes sel v) := by
    apply Finset.disjoint_left.mpr
    intro x hfirst hsel
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hfirst
    obtain ⟨j, -, heq⟩ := Finset.mem_image.mp hsel
    exact (hdis i j) heq.symm
  rw [caseOnes, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective chosen hf,
    selectedOnes, Finset.card_image_of_injective _ hs]
  rfl

#print axioms caseOnes_card

end MajN3
