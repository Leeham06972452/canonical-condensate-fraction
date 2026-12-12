import BoseEinstein.WarmTransportCanonicalCandidateMean

/-! Localized whole-period diameter moments in terminal intensity units. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment
open scoped ENNReal Classical

noncomputable section

/-- Convert the canonical localized diameter mass bound to the exact
expected loss per unit volume. -/
theorem warmTransportCanonicalTerminalDiameterCost_le_of_ennreal
    (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hBath : 0 < interactionPartitionFunction (b.withParticles (b.particles - halfPieces k)) v T)
    (A : Set (Torus b.side)) (hA : 0 < (volume : Measure (Torus b.side)).real A) (R : ℝ)
    (K : ℝ≥0∞) (hK : K < ∞) :
    let B := b.withParticles (b.particles - halfPieces k)
    let ν := (volume : Measure (Torus b.side))
    (∑ i : Fin b.particles, canonicalLoopMeasure b v T
      {p | i ∈ canonicalTerminalLargeDiameterLabels b T A (halfPieces k) k R p}) ≤
      (ENNReal.ofReal (interactionPartitionFunction B v T) / ENNReal.ofReal (interactionPartitionFunction b v T)) *
        ((B.particles : ℝ≥0∞) / ν univ) * (ν A * K) →
    warmTransportCanonicalTerminalDiameterCost b v T k A R ≤
      (interactionPartitionFunction B v T / interactionPartitionFunction b v T) * b.density * K.toReal := by
  intro B ν hBound
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let Z := interactionPartitionFunction b v T
  let Y := interactionPartitionFunction B v T
  let E (i : Fin b.particles) := {p | i ∈ canonicalTerminalLargeDiameterLabels b T A (halfPieces k) k R p}
  have hν : ν.real univ = b.volume := localState_torusVolumeReal b.side
  have hν₀ : ν univ ≠ 0 := by
    intro h
    exact b.volume_pos.ne' (by simpa only [Measure.real_def, h, ENNReal.toReal_zero] using hν.symm)
  have hPartFin : ENNReal.ofReal Y / ENNReal.ofReal Z ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hZ).ne'
  have hDensityFin : (B.particles : ℝ≥0∞) / ν univ ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hν₀
  have hFin := ENNReal.mul_ne_top (ENNReal.mul_ne_top hPartFin hDensityFin)
    (ENNReal.mul_ne_top (measure_ne_top ν A) hK.ne)
  have hReal := ENNReal.toReal_mono hFin hBound
  change (∑ i : Fin b.particles, μ (E i)).toReal ≤ _ at hReal
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _)] at hReal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (show 0 ≤ Y from hBath.le),
    ENNReal.toReal_ofReal (show 0 ≤ Z from hZ.le), ENNReal.toReal_natCast] at hReal
  change (∑ i : Fin b.particles, μ.real (E i)) ≤ (Y / Z) * ((B.particles : ℝ) / ν.real univ) *
    (ν.real A * K.toReal) at hReal
  rw [hν] at hReal
  change (∑ i : Fin b.particles, μ.real (E i) / ν.real A) ≤ _
  rw [← Finset.sum_div]
  apply (div_le_iff₀ hA).mpr
  have hD : (B.particles : ℝ) / b.volume ≤ b.density := by
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) b.volume_pos.le
  calc
    _ ≤ (Y / Z) * ((B.particles : ℝ) / b.volume) * (ν.real A * K.toReal) := hReal
    _ ≤ (Y / Z) * b.density * (ν.real A * K.toReal) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (div_nonneg hBath.le hZ.le))
        (mul_nonneg hA.le ENNReal.toReal_nonneg)
    _ = _ := by ring

end
end BoseEinstein
