import AttentionLean.MajN3Main

namespace MajN3

/-- No family of at most `n-4` hard-attention heads computes odd
    majority through an arbitrary Boolean readout. -/
theorem maj_odd_requires_n_minus_three_heads
    (n k d : ℕ) [NeZero n] (hodd : Odd n) (hn : 5 ≤ n) (hk : k ≤ n - 4)
    (h : Fin k → HardAttentionHead n d)
    (agg : (Fin k → Bool) → Bool) :
    (fun x => agg (fun i => headOutput (h i) x)) ≠
      (maj : (Fin n → Bool) → Bool) := by
  exact maj_odd_requires_n_minus_three_witnesses n k hodd hn hk
    (fun i => headOutput (h i))
    (fun i => headOutput_fixable (h i)) agg

/-- Strict majority on 31 bits needs at least 28 hard-attention heads,
    regardless of the Boolean readout. -/
theorem maj31_requires_28_heads
    (k d : ℕ) (hk : k < 28)
    (h : Fin k → HardAttentionHead 31 d)
    (agg : (Fin k → Bool) → Bool) :
    (fun x => agg (fun i => headOutput (h i) x)) ≠
      (maj : (Fin 31 → Bool) → Bool) := by
  exact maj_odd_requires_n_minus_three_heads 31 k d (by norm_num)
    (by norm_num) (by omega) h agg

#print axioms maj_odd_requires_n_minus_three_heads
#print axioms maj31_requires_28_heads

end MajN3
