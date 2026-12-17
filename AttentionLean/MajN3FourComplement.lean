import Mathlib

open Classical Finset

noncomputable section

namespace MajN3

/-- An injection of `2m-3` first-test positions into `2m+1`
    coordinates leaves exactly four distinct positions. -/
theorem exists_four_complement (m : ℕ) (hm : 3 ≤ m)
    (first : Fin (2 * m - 3) → Fin (2 * m + 1))
    (hf : Function.Injective first) :
    ∃ sel : Fin 4 → Fin (2 * m + 1),
      Function.Injective sel ∧ ∀ i j, first i ≠ sel j := by
  let used : Finset (Fin (2 * m + 1)) := univ.image first
  let free : Finset (Fin (2 * m + 1)) := univ \ used
  have hused : used.card = 2 * m - 3 := by
    change (univ.image first).card = 2 * m - 3
    rw [Finset.card_image_of_injective _ hf]
    simp
  have hfree : free.card = 4 := by
    change (univ \ used).card = 4
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used)]
    simp only [Finset.card_univ, Fintype.card_fin, hused]
    omega
  let e : Fin 4 ≃ free := (Finset.equivFinOfCardEq hfree).symm
  let sel : Fin 4 → Fin (2 * m + 1) := fun j => (e j).val
  refine ⟨sel, ?_, ?_⟩
  · intro j j' heq
    have hsub : e j = e j' := Subtype.ext heq
    exact e.injective hsub
  · intro i j heq
    have hmem : sel j ∈ free := (e j).property
    have hnot : sel j ∉ used := (Finset.mem_sdiff.mp hmem).2
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩)

#print axioms exists_four_complement

end MajN3
