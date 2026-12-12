import BoseEinstein.SparseFieldHardSphereQuarterBathCap
import BoseEinstein.ExchangeFillingTiltedShortCycles

/-! Whole-cycle exclusion for the actual repulsive quarter-field maximizer. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener

open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

/-- The loop law depends on the product of the field shape and its coupling. -/
private theorem canonicalStaticFieldTiltedLaw_rescale (b : Box) (v : Interaction)
    (T : Temperature) (f : Torus b.side → ℝ) (s : ℝ) :
    canonicalStaticFieldTiltedLaw b v T (fun x ↦ -s * f x) (-1) =
      canonicalStaticFieldTiltedLaw b v T f s := by
  have hExponent (p : CanonicalLoopSample b) :
      (-1 / T.val) * canonicalStaticFieldOccupation b T (fun x ↦ -s * f x) p =
        (s / T.val) * canonicalStaticFieldOccupation b T f p := by
    simp only [canonicalStaticFieldOccupation, staticFieldHalfOccupation, ← Finset.mul_sum, integral_const_mul]
    ring
  simp only [canonicalStaticFieldTiltedLaw, staticFieldTiltedLaw, staticFieldPartitionRatio, hExponent]

set_option maxHeartbeats 1300000 in
/-- Every root up to the warm cycle cutoff is charged to the free return
series of its actual residual sector. This bound applies to every maximizing
sector of the same quarter field used for the old-root count. -/
theorem integral_sparseProbeQuarter_activeShortCount_le (b : Box) (a : SideLength)
    (T : Temperature) {n : ℕ} (S : Finset (Child n)) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : ℝ) (j : Fin (b.particles + 1)) (Q : ℕ) {A : Set (Torus b.side)}
    (hA : MeasurableSet A) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hActive : staticFieldMaxSectorRatio b (.hardSphere a) T (sparseProbeQuarterField b.side S ε) (-1) μ =
      staticFieldSectorRatio b (.hardSphere a) T (sparseProbeQuarterField b.side S ε) (-1) μ j) :
    let B := b.withParticles j
    let w := sparseProbeQuarterField b.side S ε
    (∫ p, canonicalTerminalCount B A (fun i ↦ {σ | rootedCycleLength σ i ≤ Q}) p
      ∂canonicalStaticFieldTiltedLaw B (.hardSphere a) T w (-1)) ≤
      volume.real A * ∑ k ∈ Finset.range Q,
        (freeTorusHeatKernel b.side ((k + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
          Real.exp (μ * (k + 1 : ℕ) / T.val) := by
  intro B w
  let v := Interaction.hardSphere a
  let r := torusMeshWidth b.side n
  let D := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (r / 4)
  let f := D.indicator (fun _ ↦ (1 : ℝ))
  let s := ε / r ^ 2
  have hs : 0 ≤ s := div_nonneg hε (sq_nonneg _)
  have hD : MeasurableSet D := measurableSet_coldProbeHalfRegion _ _ _ _
  have hw : w = fun x ↦ -(-s) * f x := by
    dsimp only [w, s, f, D, r]
    rw [neg_neg]
    exact sparseProbeQuarterField_eq_mul_indicator b.side S ε
  have hRatio (i : Fin (b.particles + 1)) :
      staticFieldSectorRatio b v T w (-1) μ i = staticFieldSectorRatio b v T f (-s) μ i := by
    unfold staticFieldSectorRatio
    rw [hw, canonicalStaticFieldLoopMeasure_scale]
  have hMax : staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldMaxSectorRatio b v T f (-s) μ := by
    simp only [staticFieldMaxSectorRatio, hRatio]
  rw [hw, canonicalStaticFieldTiltedLaw_rescale]
  apply integral_exchangeFilling_activeShortCount_le b v T hA hD hs μ j Q hZ
  exact hMax.symm.trans (hActive.trans (hRatio j))

end
end BoseEinstein
