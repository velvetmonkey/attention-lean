import Mathlib

namespace MajN3

/-- The outputs of the `n-1` lists, in input order. The carry is the
reserved bit while all preceding inputs are one. -/
def boost : Bool → List Bool → List Bool
  | _, [] => []
  | y, x :: xs => (x || y) :: boost (y && x) xs

def bitCount (xs : List Bool) : ℕ := (xs.map Bool.toNat).sum

def finalCarry : Bool → List Bool → Bool
  | y, [] => y
  | y, x :: xs => finalCarry (y && x) xs

theorem boost_count (xs : List Bool) (y : Bool) :
    bitCount (boost y xs) + (finalCarry y xs).toNat =
      bitCount xs + y.toNat := by
  induction xs generalizing y with
  | nil => simp [boost, bitCount, finalCarry]
  | cons x xs ih =>
      have h0 := ih false
      have h1 := ih true
      cases x <;> cases y <;>
        simp [boost, bitCount, finalCarry, Bool.toNat] at h0 h1 ⊢ <;>
        omega

theorem finalCarry_false (xs : List Bool) : finalCarry false xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [finalCarry, ih]

theorem finalCarry_true_count (xs : List Bool) (y : Bool)
    (h : finalCarry y xs = true) : bitCount xs = xs.length := by
  induction xs generalizing y with
  | nil => rfl
  | cons x xs ih =>
      cases x
      · simp [finalCarry, finalCarry_false] at h
      · have ht : finalCarry y xs = true := by simpa [finalCarry] using h
        have hc := ih y ht
        simp [bitCount] at hc ⊢
        omega

/-- Thresholding the `n-1` outputs at `m+1` gives strict majority on
the `2m+1` bits formed by the reserved bit and the list. -/
theorem boost_threshold (m : ℕ) (hm : 1 ≤ m) (xs : List Bool)
    (hlen : xs.length = 2 * m) (y : Bool) :
    (m + 1 ≤ bitCount (boost y xs)) ↔
      (m + 1 ≤ bitCount xs + y.toNat) := by
  have hc := boost_count xs y
  cases hcarry : finalCarry y xs with
  | false => simp [hcarry] at hc; omega
  | true =>
      have hfull := finalCarry_true_count xs y hcarry
      cases y
      · simp [finalCarry_false] at hcarry
      · simp [hcarry] at hc
        rw [hfull, hlen] at hc ⊢
        omega

#print axioms boost_count
#print axioms finalCarry_false
#print axioms finalCarry_true_count
#print axioms boost_threshold

end MajN3
