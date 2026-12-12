import BoseEinstein.CanonicalShortProbePhysicalTimeMoment

/-! The physical short-cycle moment supplies the long-occupation lower tail. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- A pressure density margin and the unshifted thermal sum give the
long-cycle lower tail on the same sparse physical probes. The upper
thermal estimate and the Kato correction consume at most one eighth of
the pressure margin together. -/
theorem exists_sparseSites_canonicalLongProbeLowerTail {C : ℝ≥0∞} (hC : C ≠ ∞)
    {ν : ℝ} (hν : ν < 1) (κ : ℝ) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧
      ∀ {I : Type} [Fintype I] (b : Box) (v : Interaction) (T : Temperature),
        0 < interactionPartitionFunction b v T → ∀ (z : I → Torus b.side)
        {D : Set (Torus b.side)}, MeasurableSet D →
        ∀ {r K : ℝ}, 0 < r → r ≤ K → 4 * K < b.side.val →
        SparseTorusGrowth b.side z r K C ν →
        (∀ x ∈ D, ∃ i, torusDistance b.side (z i) x ≤ κ * r) →
        ∀ (Q : ℕ) {field fieldShort μ thermal margin : ℝ}, 0 ≤ field → 0 ≤ fieldShort →
        (∀ k ≤ b.particles, canonicalFreeEnergy b v T - μ * k ≤
          canonicalFreeEnergy (b.withParticles (b.particles - k)) v T) →
        (∑ j : Fin Q, Real.exp (T.val⁻¹ * μ * (j.val + 1 : ℕ)) *
          (freeTorusHeatKernel b.side ((j.val + 1 : ℕ) * T.val⁻¹) 0 0).toReal) ≤
            thermal + margin / 16 →
        ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 / 2 →
        A * ENNReal.ofReal ((fieldShort * T.val) * r ^ 2) ≤ ENNReal.ofReal η →
        2 * η * (thermal + margin / 16) ≤ margin / 16 →
        (Q : ℝ) * T.val⁻¹ ≤ 4 * K ^ 2 →
        let vol := (volume : Measure (Torus b.side)).real D
        canonicalStaticFieldPressure b v T (D.indicator 1) (-field * T.val) ≤
          T.val * (-field * ((thermal + margin) * vol)) →
        (canonicalLoopMeasure b v T).real
          {p | canonicalLongCycleProbeCount b T D Q p ≤ (margin / 4) * vol} ≤
          Real.exp (-field * (margin * vol / 2)) + Real.exp (-fieldShort * (margin * vol / 8)) := by
  obtain ⟨A, hAfin, h⟩ := exists_sparseSites_shortCycleThermalMoment hC hν κ
  refine ⟨A, hAfin, ?_⟩
  intro I _ b v T hZ z D hD r K hr hrK hSide hz hCover Q field fieldShort μ thermal margin
    hfield hfieldShort hSupport hThermal η hη₀ hη hSmall hMargin hLong vol hPressure
  have hRatio := canonical_shortProbe_partitionRatio_of_support b v T hZ hSupport
  have hMgf := h b v T hZ z hD hr hrK hSide hz hCover Q hfieldShort hRatio hThermal hη₀ hη hSmall hLong
  have hBound : (1 + 2 * η) * (thermal + margin / 16) ≤ thermal + margin / 8 := by
    linarith only [hMargin]
  refine canonicalLoop_real_longCycleProbeCount_lowerTail_of_pressure b v T hZ hD Q
    hfield hfieldShort hPressure (hMgf.trans (Real.exp_le_exp.mpr ?_))
  calc
    _ = fieldShort * (((1 + 2 * η) * (thermal + margin / 16)) * vol) := by
      change fieldShort * ((1 + 2 * η) * vol) * (thermal + margin / 16) = _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBound measureReal_nonneg) hfieldShort

end
end BoseEinstein
