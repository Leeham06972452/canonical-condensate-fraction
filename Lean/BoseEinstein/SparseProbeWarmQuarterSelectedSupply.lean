import BoseEinstein.SparseProbeWarmQuarterSelectionBudget
import BoseEinstein.SparseFieldHardSphereQuarterWideCaps

/-! Normalize the warm quarter selection in an actual maximizing sector. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private integrable_sparseProbeLabelCount from BoseEinstein.SparseProbeAnchorCongestion

noncomputable section

set_option maxHeartbeats 1800000 in
/-- The coarse filling and the three numerical loss budgets leave a
positive retained mean on the same physical mesh in the maximizing sector. -/
theorem lintegral_sparseProbeWarmQuarter_selectedSupply_ge
    (b : Box) (a : SideLength) (T : Temperature) {m n unit fine : ℕ}
    (hm : 0 < m) (hf : 0 < fine) (S : Finset (Child n)) (coarse : Finset (Child m))
    {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ) (j : Fin (b.particles + 1)) (k M : ℕ)
    {R clearance thermal δ : ℝ}
    (hR : R ≤ torusMeshWidth b.side m) (hFine : 4 * clearance < torusMeshWidth b.side fine / 2)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    let B := b.withParticles j
    let w := sparseProbeQuarterField b.side S ε
    let η := canonicalStaticFieldTiltedLaw B (.hardSphere a) T w (-1)
    let ν := η.map (fun p ↦ p.2.1.1)
    let C := exchangeCoarseMeshRegion b.side coarse
    let V := (coarse.card : ℝ) * torusMeshWidth b.side m ^ 3
    let U (i : sparseProbeWarmAnchorCells b.side (n := unit) coarse) := torusMeshCell b.side i.val
    let F (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) :=
      halfShiftedTorusMeshCell b.side i.val.1 i.val.2
    staticFieldMaxSectorRatio b (.hardSphere a) T w (-1) μ =
      staticFieldSectorRatio b (.hardSphere a) T w (-1) μ j →
    (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount B C (fun _ ↦ univ) p ∂η) →
    (∑ l ∈ Finset.range (halfPieces k),
      (freeTorusHeatKernel b.side ((l + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
        Real.exp (μ * (l + 1 : ℕ) / T.val)) ≤ thermal + δ / 12 →
    (∫ p, ((sparseProbeWarmFarOldRoots B coarse k R p).card : ℝ) ∂η) ≤ δ / 12 * V →
    2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) ≤ δ / 6 * V →
    ENNReal.ofReal (δ / 6 * V) ≤ ∫⁻ p, (sparseProbeWarmSelectedOldRoots B (n := unit) coarse k R clearance M p).card ∂η := by
  intro B w η ν C V U F hActive hCoarse hThermal hFar hOcc
  let v := Interaction.hardSphere a
  have hZj := wholePeriod_partition_pos_withParticles_le b v T hZ (Nat.le_of_lt_succ j.isLt)
  have hw : Measurable w := sparseProbeQuarterField_measurable b.side S ε
  have hwAbs (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth b.side n) ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg b.side S hε x)).trans_le
      (sparseProbeQuarterField_le b.side S hε x)
  let _ : IsProbabilityMeasure (canonicalLoopMeasure B v T) := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure B v T)
    (measurable_canonicalStaticFieldOccupation B T hw) (abs_canonicalStaticFieldOccupation_le B T hwAbs) _
  have hC : MeasurableSet C := measurableSet_exchangeCoarseMeshRegion b.side coarse
  have hVol : volume.real C = V := volumeReal_sparseProbeWarmCoarseRegion b.side hm coarse
  have hShort := (integral_sparseProbeQuarter_activeShortCount_le b a T S hε μ j (halfPieces k) hC hZ
    hActive).trans (mul_le_mul_of_nonneg_left hThermal measureReal_nonneg)
  rw [hVol] at hShort
  change (∫ p, canonicalTerminalCount B C (fun i ↦ {σ | rootedCycleLength σ i ≤ halfPieces k}) p ∂η) ≤
    V * (thermal + δ / 12) at hShort
  have hSplit := sparseProbe_integral_retained_add_short B hC (halfPieces k) η
  have hDisplacement := integral_sparseProbeWarmNearOldRoots_add_far B coarse k R η
  have hCongestion := integral_sparseProbeWarmSelectedOldRoots_add_occupancy_ge B (n := unit) coarse k M hf hR hFine η
  let roots := sparseProbeWarmSelectedOldRoots B (n := unit) coarse k R clearance M
  have hCount : δ / 6 * V ≤ ∫ p, ((roots p).card : ℝ) ∂η := by
    change _ ≤ (∫ p, ((roots p).card : ℝ) ∂η) +
      2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) at hCongestion
    linarith only [hCoarse, hShort, hSplit, hDisplacement, hFar, hCongestion, hOcc]
  have hInt : Integrable (fun p ↦ ((roots p).card : ℝ)) η :=
    integrable_sparseProbeLabelCount roots (measurableSet_mem_sparseProbeWarmSelectedOldRoots B coarse k R clearance M)
  have hL := ENNReal.ofReal_le_ofReal hCount
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)] at hL
  simpa only [ENNReal.ofReal_natCast, roots] using hL

end
end BoseEinstein
