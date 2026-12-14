/- SPDX-License-Identifier: MIT -/
import AttentionLean.Maj7SAT.Correctness
import Std.Tactic.BVDecide.LRAT.Checker

/-!
The one external input is a hypothesis, so these declarations add no axiom.
See docs/maj7-nightfix-proofcheck.txt for the two DRAT checks.
-/

namespace Maj7SAT

/-- External DRAT result for the frozen CNF. SHA-256 digests in order
    (CNF, CaDiCaL 195 DRAT, Kissat 4.0.4 DRAT):

    48363701e52db30b75c51af6a7937182c6b6c5b39cf7b2a5b5d601a95949765d
    b43432fd850296f62f6d36d8a0dc6d83d72548d14566e8e4b8080668780e1490
    452bae324ecd807f516c132b5ee3a08c31a3174ce76c80d8b86b8b2e69170470 -/
def ExternalDRATUnsat : Prop := frozenCNF.Unsat

/-- A future successful LRAT replay on the numbered formula would discharge
    the hypothesis. No successful replay is asserted here. -/
theorem of_checked_lrat (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (h : Std.Tactic.BVDecide.LRAT.check proof frozenCNF = true) : ExternalDRATUnsat :=
  Std.Tactic.BVDecide.LRAT.check_sound proof frozenCNF h

theorem no_five (unsat : ExternalDRATUnsat) : ¬ Computes 5 := by
  intro h
  obtain ⟨a, ha⟩ := encoding_iff.mpr h
  exact Bool.false_ne_true ((unsat a).symm.trans ha)

/-- Extra witnesses can be ignored, even when the original family is empty. -/
private theorem pad {k : ℕ} (hk : k ≤ 5) (h : Computes k) : Computes 5 := by
  obtain ⟨w, hf, agg, he⟩ := h
  let v : Fin 5 → Cube → Bool := fun i =>
    if h : i.val < k then w ⟨i.val, h⟩ else fun x => x 0
  refine ⟨v, ?_, fun y => agg (fun i => y (Fin.castLE hk i)), ?_⟩
  · intro j
    unfold v
    split
    · exact hf _
    · exact dictator_fixable 0
  · have hcast (i : Fin k) : v (Fin.castLE hk i) = w i := by simp [v]
    simpa only [hcast] using he

/-- Conditional exact minimum, in witness form. -/
theorem maj7_witness_number_exact (unsat : ExternalDRATUnsat) :
    IsLeast {k | Computes k} 6 := by
  refine ⟨maj7_computable_by_six_fixable, ?_⟩
  intro k hk
  by_contra! h
  exact no_five unsat (pad (by omega) hk)

/-- The same minimum for hard-attention heads with arbitrary readout. -/
theorem maj7_head_number_exact (unsat : ExternalDRATUnsat) :
    IsLeast {k : ℕ | ∃ (d : ℕ) (h : Fin k → HardAttentionHead 7 d)
      (agg : (Fin k → Bool) → Bool),
      (fun x => agg (fun i => headOutput (h i) x)) = maj} 6 := by
  simp only [heads_computability_iff_fixable_witnesses]
  exact maj7_witness_number_exact unsat

end Maj7SAT

/--
info: 'Maj7SAT.encoding_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Maj7SAT.encoding_iff

/--
info: 'Maj7SAT.maj7_witness_number_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Maj7SAT.maj7_witness_number_exact

/--
info: 'Maj7SAT.maj7_head_number_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Maj7SAT.maj7_head_number_exact
