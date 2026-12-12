import BoseEinstein.SparseProbeWarmQuarterTailBudget
import BoseEinstein.SparseFieldBoundedQuarterWideCaps

/-! Physical coarse long-root supply in the bounded-repulsion maximizing sector. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal Topology

open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity
open private measurable_wholePeriodCutDensity from BoseEinstein.SparseFieldWholePeriodDensitySmoothing
open private integrable_sparseProbeLabelCount from BoseEinstein.SparseProbeAnchorCongestion
open private exists_sparseProbeWarm_anchorTailCutoff from BoseEinstein.SparseProbeWarmQuarterTailBudget

noncomputable section

set_option maxHeartbeats 1300000 in
/-- Every root up to the warm cycle cutoff is charged to the free return
series of its actual residual sector. This bound applies to every maximizing
sector of the same quarter field used for the old-root count. -/
theorem integral_sparseProbeBoundedQuarter_activeShortCount_le (b : Box) (a : BoundedRepulsion)
    (T : Temperature) {n : ℕ} (S : Finset (Child n)) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : ℝ) (j : Fin (b.particles + 1)) (Q : ℕ) {A : Set (Torus b.side)}
    (hA : MeasurableSet A)
    (hActive : staticFieldMaxSectorRatio b (.bounded a) T (sparseProbeQuarterField b.side S ε) (-1) μ =
      staticFieldSectorRatio b (.bounded a) T (sparseProbeQuarterField b.side S ε) (-1) μ j) :
    let B := b.withParticles j
    let w := sparseProbeQuarterField b.side S ε
    (∫ p, canonicalTerminalCount B A (fun i ↦ {σ | rootedCycleLength σ i ≤ Q}) p
      ∂canonicalStaticFieldTiltedLaw B (.bounded a) T w (-1)) ≤
      volume.real A * ∑ k ∈ Finset.range Q,
        (freeTorusHeatKernel b.side ((k + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
          Real.exp (μ * (k + 1 : ℕ) / T.val) := by
  intro B w
  let v := Interaction.bounded a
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
  have hZj := boundedPartitionFunction_pos (b.withParticles j) a T
  have hf : Measurable f := measurable_const.indicator hD
  have hF (x : Torus b.side) : |f x| ≤ 1 := by by_cases hx : x ∈ D <;> simp [f, hx]
  rw [hw, neg_neg, canonicalStaticFieldTiltedLaw_repulsive_scale B v T hZj hf hF s]
  apply integral_exchangeFilling_activeShortCount_le b v T hA hD hs μ j Q (boundedPartitionFunction_pos b a T)
  exact hMax.symm.trans (hActive.trans (hRatio j))


/-- The wide cap supplies the normalized residual density on the very same
coarse mesh, uniformly at every positive heat time. -/
theorem BoundedQuarterWideDensityCaps.lintegral_sparseProbeWarm_coarseConvolution_le
    (b : Box) (a : BoundedRepulsion) (T : Temperature) {m n : ℕ} (hm : 0 < m)
    (S : Finset (Child n)) (coarse : Finset (Child m)) {ε μ distance A : ℝ}
    (hDistance : 0 ≤ distance)
    (hCap : BoundedQuarterWideDensityCaps b a T S ε μ distance
      (fun i : coarse ↦ torusMeshCenter b.side i.val) A)
    (j : Fin (b.particles + 1)) {t : ℝ} (ht : 0 < t) :
    let w := sparseProbeQuarterField b.side S ε
    let v := Interaction.bounded a
    let D (x : Torus b.side) := ENNReal.ofReal (staticFieldSectorWeight b v T w (-1) μ j) *
      canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) x
    (∫⁻ x in exchangeCoarseMeshRegion b.side coarse, ∫⁻ y, freeTorusHeatKernel b.side t x y * D y) ≤
      (coarse.card : ℝ≥0∞) * ENNReal.ofReal (torusMeshWidth b.side m ^ 3) * ENNReal.ofReal A := by
  intro w v D
  have hD : Measurable D := (measurable_wholePeriodCutDensity (b.withParticles j) v T
    (sparseProbeQuarterField_measurable b.side S ε)).const_mul _
  refine BoseEinstein.lintegral_sparseProbeWarm_coarseConvolution_le b.side hm coarse ht hD _ ?_
  have hRef (i : coarse) : torusDistance b.side (torusMeshCenter b.side i.val) (torusMeshCenter b.side i.val) ≤
      distance := by simpa [torusDistance] using hDistance
  simpa only [Fintype.card_coe] using hCap.1 j (fun i : coarse ↦ torusMeshCenter b.side i.val) hRef


set_option maxHeartbeats 1800000 in
/-- The coarse filling and the three numerical loss budgets leave a
positive retained mean on the same physical mesh in the maximizing sector. -/
theorem lintegral_sparseProbeWarmBoundedQuarter_selectedSupply_ge
    (b : Box) (a : BoundedRepulsion) (T : Temperature) {m n unit fine : ℕ}
    (hm : 0 < m) (hf : 0 < fine) (S : Finset (Child n)) (coarse : Finset (Child m))
    {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ) (j : Fin (b.particles + 1)) (k M : ℕ)
    {R clearance thermal δ : ℝ}
    (hR : R ≤ torusMeshWidth b.side m) (hFine : 4 * clearance < torusMeshWidth b.side fine / 2)
    :
    let B := b.withParticles j
    let w := sparseProbeQuarterField b.side S ε
    let η := canonicalStaticFieldTiltedLaw B (.bounded a) T w (-1)
    let ν := η.map (fun p ↦ p.2.1.1)
    let C := exchangeCoarseMeshRegion b.side coarse
    let V := (coarse.card : ℝ) * torusMeshWidth b.side m ^ 3
    let U (i : sparseProbeWarmAnchorCells b.side (n := unit) coarse) := torusMeshCell b.side i.val
    let F (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) :=
      halfShiftedTorusMeshCell b.side i.val.1 i.val.2
    staticFieldMaxSectorRatio b (.bounded a) T w (-1) μ =
      staticFieldSectorRatio b (.bounded a) T w (-1) μ j →
    (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount B C (fun _ ↦ univ) p ∂η) →
    (∑ l ∈ Finset.range (halfPieces k),
      (freeTorusHeatKernel b.side ((l + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
        Real.exp (μ * (l + 1 : ℕ) / T.val)) ≤ thermal + δ / 12 →
    (∫ p, ((sparseProbeWarmFarOldRoots B coarse k R p).card : ℝ) ∂η) ≤ δ / 12 * V →
    2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) ≤ δ / 6 * V →
    ENNReal.ofReal (δ / 6 * V) ≤ ∫⁻ p, (sparseProbeWarmSelectedOldRoots B (n := unit) coarse k R clearance M p).card ∂η := by
  intro B w η ν C V U F hActive hCoarse hThermal hFar hOcc
  let v := Interaction.bounded a
  have hZj := boundedPartitionFunction_pos (b.withParticles j) a T
  have hw : Measurable w := sparseProbeQuarterField_measurable b.side S ε
  have hwAbs (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth b.side n) ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg b.side S hε x)).trans_le
      (sparseProbeQuarterField_le b.side S hε x)
  let _ : IsProbabilityMeasure (canonicalLoopMeasure B v T) := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure B v T)
    (measurable_canonicalStaticFieldOccupation B T hw) (abs_canonicalStaticFieldOccupation_le B T hwAbs) _
  have hC : MeasurableSet C := measurableSet_exchangeCoarseMeshRegion b.side coarse
  have hVol : volume.real C = V := volumeReal_sparseProbeWarmCoarseRegion b.side hm coarse
  have hShort := (integral_sparseProbeBoundedQuarter_activeShortCount_le b a T S hε μ j (halfPieces k) hC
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


set_option maxHeartbeats 2200000 in
/-- The exact maximizer and its native wide density cap give the required
small displacement loss at the common physical coarse scale. -/
theorem exists_sparseProbeWarmBoundedQuarter_activeFarBudget {A B δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : Box) (a : BoundedRepulsion) (T : Temperature)
      {m n : ℕ} (_hm : 0 < m) (S : Finset (Child n)) (coarse : Finset (Child m))
      {ε μ distance : ℝ} (_hε : 0 ≤ ε) (_hDistance : 0 ≤ distance)
      (j : Fin (b.particles + 1)) (k : ℕ) (_hLarge : halfPieces k < j.val),
      let w := sparseProbeQuarterField b.side S ε
      let v := Interaction.bounded a
      let P := b.withParticles j
      let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
      let η := canonicalStaticFieldTiltedLaw P v T w (-1)
      staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
      μ * (halfPieces k : ℝ) / T.val ≤ B →
      BoundedQuarterWideDensityCaps b a T S ε μ distance (fun i : coarse ↦ torusMeshCenter b.side i.val) A →
      (∫ p, ((sparseProbeWarmFarOldRoots P coarse k (D * Real.sqrt l) p).card : ℝ) ∂η) ≤
        δ / 12 * ((coarse.card : ℝ) * torusMeshWidth b.side m ^ 3) := by
  obtain ⟨D, hD, hRate⟩ := exists_sparseProbeWarm_anchorTailCutoff (B := B) hA hδ
  refine ⟨D, hD, ?_⟩
  intro b a T m n hm S coarse ε μ distance hε hDistance j k hLarge w v P l η hActive hFugacity hCap
  let r : Fin (b.particles + 1) := ⟨j.val - halfPieces k, (Nat.sub_le _ _).trans_lt j.isLt⟩
  let V := (coarse.card : ℝ) * torusMeshWidth b.side m ^ 3
  have hWidth : 0 ≤ torusMeshWidth b.side m := div_nonneg b.side.property.le (Nat.cast_nonneg _)
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hWidth _)
  have hl : 0 < l := mul_pos (by unfold halfPieces; positivity)
    (div_pos (inv_pos.mpr T.property) (by norm_num))
  have hC (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth b.side n) ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg b.side S hε x)).trans_le
      (sparseProbeQuarterField_le b.side S hε x)
  have hw := sparseProbeQuarterField_measurable b.side S ε
  have hRaw := lintegral_sparseProbeWarm_activeFarOldRoots_le_convolution b v T (boundedPartitionFunction_pos b a T) hw hC
    (sparseProbeQuarterField_nonneg b.side S hε) coarse μ j k hLarge hD hActive
  have hSmooth := BoundedQuarterWideDensityCaps.lintegral_sparseProbeWarm_coarseConvolution_le
    b a T hm S coarse hDistance hCap r (show 0 < 2 * l by positivity)
  let roots := sparseProbeWarmFarOldRoots P coarse k (D * Real.sqrt l)
  have hBound : (∫⁻ p, (roots p).card ∂η) ≤ ENNReal.ofReal (δ / 12 * V) := by
    refine hRaw.trans ((mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr hFugacity)) le_rfl) hSmooth).trans ?_)
    rw [← ENNReal.ofReal_natCast coarse.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      show (coarse.card : ℝ) * torusMeshWidth b.side m ^ 3 = V from rfl]
    calc
      _ = ENNReal.ofReal ((Real.exp B * (8 * Real.exp (-D ^ 2 / 8)) * A) * V) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hV]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp B * (8 * Real.exp (-D ^ 2 / 8)))]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hRate hV)
  have hZj := boundedPartitionFunction_pos (b.withParticles j) a T
  let _ : IsProbabilityMeasure (canonicalLoopMeasure P v T) := isProbabilityMeasure_canonicalLoopMeasure P v T hZj
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure P v T)
    (measurable_canonicalStaticFieldOccupation P T hw) (abs_canonicalStaticFieldOccupation_le P T hC) _
  have hInt : Integrable (fun p ↦ ((roots p).card : ℝ)) η :=
    integrable_sparseProbeLabelCount roots (measurableSet_mem_sparseProbeWarmFarOldRoots P coarse k (D * Real.sqrt l))
  rw [show (∫⁻ p, (roots p).card ∂η) = ENNReal.ofReal (∫ p, ((roots p).card : ℝ) ∂η) by
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity : 0 ≤ δ / 12) hV)).mp hBound

set_option maxHeartbeats 2200000 in
/-- Fix the displacement threshold before shrinking the warm arm scale.
The exact wide cap then pays the displacement losses for every active
sector. The remaining inputs are coarse filling, the short thermal return
bound, and the physical cut's two occupancy tests. -/
theorem exists_sparseProbeWarmBoundedQuarter_activeSelectedSupply {A B δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : Box) (a : BoundedRepulsion) (T : Temperature)
      {m n unit fine : ℕ} (_hm : 0 < m) (_hf : 0 < fine) (S : Finset (Child n)) (coarse : Finset (Child m))
      {ε μ distance clearance thermal : ℝ} (_hε : 0 ≤ ε) (_hDistance : 0 ≤ distance)
      (j : Fin (b.particles + 1)) (k M : ℕ) (_hLarge : halfPieces k < j.val),
      let w := sparseProbeQuarterField b.side S ε
      let v := Interaction.bounded a
      let P := b.withParticles j
      let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
      let η := canonicalStaticFieldTiltedLaw P v T w (-1)
      let ν := η.map (fun p ↦ p.2.1.1)
      let C := exchangeCoarseMeshRegion b.side coarse
      let V := (coarse.card : ℝ) * torusMeshWidth b.side m ^ 3
      let U (i : sparseProbeWarmAnchorCells b.side (n := unit) coarse) := torusMeshCell b.side i.val
      let F (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) :=
        halfShiftedTorusMeshCell b.side i.val.1 i.val.2
      staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
      μ * (halfPieces k : ℝ) / T.val ≤ B →
      D * Real.sqrt l ≤ torusMeshWidth b.side m →
      4 * clearance < torusMeshWidth b.side fine / 2 →
      BoundedQuarterWideDensityCaps b a T S ε μ distance (fun i : coarse ↦ torusMeshCenter b.side i.val) A →
      (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount P C (fun _ ↦ univ) p ∂η) →
      (∑ l' ∈ Finset.range (halfPieces k),
        (freeTorusHeatKernel b.side ((l' + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
          Real.exp (μ * (l' + 1 : ℕ) / T.val)) ≤ thermal + δ / 12 →
      2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) ≤ δ / 6 * V →
      ENNReal.ofReal (δ / 6 * V) ≤ ∫⁻ p,
        (sparseProbeWarmSelectedOldRoots P (n := unit) coarse k (D * Real.sqrt l) clearance M p).card ∂η := by
  obtain ⟨D, hD, hTail⟩ := exists_sparseProbeWarmBoundedQuarter_activeFarBudget (B := B) hA hδ
  refine ⟨D, hD, ?_⟩
  intro b a T m n unit fine hm hf S coarse ε μ distance clearance thermal hε hDistance j k M hLarge
    w v P l η ν C V U F hActive hFugacity hR hFine hCap hCoarse hThermal hOcc
  exact lintegral_sparseProbeWarmBoundedQuarter_selectedSupply_ge b a T hm hf S coarse hε μ j k M hR hFine
    hActive hCoarse hThermal (hTail b a T hm S coarse hε hDistance j k hLarge hActive hFugacity hCap) hOcc


end
end BoseEinstein
