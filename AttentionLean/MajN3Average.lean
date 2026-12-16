import AttentionLean.MajN3Count
import AttentionLean.MajN3Completion

open Classical Finset

noncomputable section

namespace MajN3

def fixedOnes (v : FlipCase) : ℕ :=
  (univ.filter fun j : Fin 4 => v.1.2 j = true).card

theorem fixedOnes_le_three (v : FlipCase) : fixedOnes v ≤ 3 := by
  have h : ∀ v : FlipCase, fixedOnes v ≤ 3 := by decide
  exact h v

theorem fixedOnes_sum :
    ∑ v : FlipCase, fixedOnes v = 48 := by decide

/-- Double count the possible notices, once by flip case and once by list. -/
theorem notice_sum_swap {k : ℕ} (notice : Fin k → FlipCase → Bool) :
    (∑ v : FlipCase, (univ.filter fun i : Fin k => notice i v = true).card) =
    (∑ i : Fin k, (univ.filter fun v : FlipCase => notice i v = true).card) := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]

/-- If each list has at most fifteen possible notices, one of the
    32 flip choices has fewer possible notices plus fixed ones than the
    majority threshold. -/
theorem exists_case_below_threshold (m : ℕ) (hm : 3 ≤ m)
    (notice : Fin (2 * m - 3) → FlipCase → Bool)
    (hper : ∀ i, (univ.filter fun v => notice i v = true).card ≤ 15) :
    ∃ v : FlipCase,
      (univ.filter (fun i : Fin (2 * m - 3) => notice i v = true)).card
        + fixedOnes v < m := by
  by_contra h
  push_neg at h
  have hcard : Fintype.card FlipCase = 32 := by
    simpa only [Finset.card_univ] using flip_case_card
  have hlo : 32 * m ≤
      ∑ v : FlipCase,
        ((univ.filter (fun i : Fin (2 * m - 3) => notice i v = true)).card
          + fixedOnes v) := by
    calc
      32 * m = ∑ _v : FlipCase, m := by
        simp [hcard, mul_comm]
      _ ≤ ∑ v : FlipCase,
          ((univ.filter (fun i : Fin (2 * m - 3) => notice i v = true)).card
            + fixedOnes v) := by
              apply Finset.sum_le_sum
              intro v _
              exact h v
  have hhi : (∑ v : FlipCase,
      ((univ.filter (fun i : Fin (2 * m - 3) => notice i v = true)).card
        + fixedOnes v)) ≤ 15 * (2 * m - 3) + 48 := by
    rw [Finset.sum_add_distrib, notice_sum_swap, fixedOnes_sum]
    have hsum : (∑ i : Fin (2 * m - 3),
        (univ.filter (fun v : FlipCase => notice i v = true)).card) ≤
        ∑ _i : Fin (2 * m - 3), 15 := by
      apply Finset.sum_le_sum
      intro i _
      exact hper i
    simpa [mul_comm] using hsum
  exact (not_lt_of_ge hlo) (lt_of_le_of_lt hhi (notice_mean_strict m hm))

#print axioms exists_case_below_threshold

end MajN3
