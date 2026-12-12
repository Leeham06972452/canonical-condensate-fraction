import BoseEinstein.CanonicalShortProbeSparseSites
import BoseEinstein.LongProbePartitionRatio

/-! The physical-time logarithmic short-cycle moment from the canonical supporting line. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- In physical time, the short-cycle occupation is the normalized
canonical probe count multiplied by one inverse-temperature period. -/
def canonicalShortCycleProbeTime (b : Box) (T : Temperature) (D : Set (Torus b.side))
    (Q : ℕ) (p : CanonicalLoopSample b) : ℝ :=
  T.val⁻¹ * canonicalShortCycleProbeCount b T D Q p

theorem canonical_shortProbe_partitionRatio_of_support (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) {μ : ℝ}
    (hSupport : ∀ k ≤ b.particles, canonicalFreeEnergy b v T - μ * k ≤
      canonicalFreeEnergy (b.withParticles (b.particles - k)) v T) :
    ∀ k ≤ b.particles, ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) /
      ENNReal.ofReal (interactionPartitionFunction b v T) ≤ ENNReal.ofReal (Real.exp (T.val⁻¹ * μ * k)) := by
  intro k hk
  rw [← ENNReal.ofReal_div_of_pos hZ]
  exact ENNReal.ofReal_le_ofReal (canonical_partitionRatio_le_of_support b v T hZ
    (interactionPartitionFunction_nonneg _ _ _) (hSupport k hk))

private theorem mgf_shortCycleProbeCount_pos (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {D : Set (Torus b.side)} (hD : MeasurableSet D)
    (Q : ℕ) {field : ℝ} (hfield : 0 ≤ field) :
    0 < mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) field := by
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  apply mgf_pos
  apply integrable_of_le_of_le (g₁ := fun _ ↦ (0 : ℝ)) (g₂ := fun _ ↦ Real.exp (field * b.particles))
    ((measurable_canonicalShortCycleProbeCount b T hD Q).const_mul _).exp.aestronglyMeasurable
  · exact .of_forall fun _ ↦ Real.exp_nonneg _
  · exact .of_forall fun p ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (canonicalShortCycleProbeCount_le_particles b T hD Q p) hfield)
  · exact integrable_const _
  · exact integrable_const _

/-- The short-cycle logarithmic moment in physical time, with the exact
fugacity-weighted torus thermal sum and the canonical free-energy supporting line. -/
theorem exists_sparseSites_cgf_shortCycleProbeTime_le {C : ℝ≥0∞} (hC : C ≠ ∞)
    {ν : ℝ} (hν : ν < 1) (κ : ℝ) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧
      ∀ {I : Type} [Fintype I] (b : Box) (v : Interaction) (T : Temperature),
        0 < interactionPartitionFunction b v T → ∀ (z : I → Torus b.side)
        {D : Set (Torus b.side)}, MeasurableSet D →
        ∀ {r K : ℝ}, 0 < r → r ≤ K → 4 * K < b.side.val →
        SparseTorusGrowth b.side z r K C ν →
        (∀ x ∈ D, ∃ i, torusDistance b.side (z i) x ≤ κ * r) →
        ∀ (Q : ℕ) {a μ : ℝ}, 0 ≤ a →
        (∀ k ≤ b.particles, canonicalFreeEnergy b v T - μ * k ≤
          canonicalFreeEnergy (b.withParticles (b.particles - k)) v T) →
        ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 / 2 →
        A * ENNReal.ofReal (a * r ^ 2) ≤ ENNReal.ofReal η →
        (Q : ℝ) * T.val⁻¹ ≤ 4 * K ^ 2 →
        cgf (canonicalShortCycleProbeTime b T D Q) (canonicalLoopMeasure b v T) a ≤
          a * T.val⁻¹ * ((1 + 2 * η) * (volume : Measure (Torus b.side)).real D) *
            ∑ j : Fin Q, Real.exp (T.val⁻¹ * μ * (j.val + 1 : ℕ)) *
              (freeTorusHeatKernel b.side ((j.val + 1 : ℕ) * T.val⁻¹) 0 0).toReal := by
  obtain ⟨A, hAfin, h⟩ := exists_sparseSites_shortCycleThermalMoment hC hν κ
  refine ⟨A, hAfin, ?_⟩
  intro I _ b v T hZ z D hD r K hr hrK hSide hz hCover Q a μ ha hSupport η hη₀ hη hSmall hLong
  have hfield : 0 ≤ T.val⁻¹ * a := mul_nonneg (inv_nonneg.mpr T.property.le) ha
  have hCancel : T.val⁻¹ * a * T.val = a := by
    rw [mul_comm T.val⁻¹ a, mul_assoc, inv_mul_cancel₀ T.property.ne', mul_one]
  have hRatio := canonical_shortProbe_partitionRatio_of_support b v T hZ hSupport
  have hMoment := h b v T hZ z hD hr hrK hSide hz hCover Q hfield hRatio le_rfl hη₀ hη
    (by rwa [hCancel]) hLong
  unfold cgf canonicalShortCycleProbeTime
  rw [mgf_const_mul, mul_comm a T.val⁻¹, ← Real.log_exp
    (T.val⁻¹ * a * ((1 + 2 * η) * (volume : Measure (Torus b.side)).real D) *
      ∑ j : Fin Q, Real.exp (T.val⁻¹ * μ * (j.val + 1 : ℕ)) *
        (freeTorusHeatKernel b.side ((j.val + 1 : ℕ) * T.val⁻¹) 0 0).toReal)]
  apply Real.log_le_log (mgf_shortCycleProbeCount_pos b v T hZ hD Q hfield)
  exact hMoment

end
end BoseEinstein
