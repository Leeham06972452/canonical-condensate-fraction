import BoseEinstein.SparseFieldTiltedStationarity
import BoseEinstein.CanonicalColdTrimmedCut

/-! The pressure barrier from the one-body density of an active sector. -/

namespace BoseEinstein

open MeasureTheory Set
open GoodSiteRouting OAI.PeriodicCutoff
open scoped ENNReal

open private coldProbeInterior_subset_trimmedCell from BoseEinstein.CanonicalColdTrimmedCut
open private torusMeshWidth_pos from BoseEinstein.TorusUniformMesh

noncomputable section

/-- The repulsive reference pressure is at most the negative field work at
an active sector with a chemical-potential support line. -/
theorem canonicalStaticFieldPressure_le_of_activeDensity
    (b : Box) (v : Interaction) (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T)
    {field : ℝ} (hField : 0 ≤ field) (μ : ℝ) (j : Fin (b.particles + 1))
    (hActive : staticFieldMaxSectorRatio b v T f (-field) μ = staticFieldSectorRatio b v T f (-field) μ j)
    (hSupport : canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) v T)
    (n : ℝ) (hDensity : n ≤ ∫ x, f x *
      (canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f (-field) x).toReal) :
    canonicalStaticFieldPressure b v T f (-field) ≤ -field * n := by
  let s := -field
  let Q := staticFieldMaxSectorRatio b v T f s μ
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (f := f) s μ j
    (hActive ▸ staticFieldMaxSectorRatio_pos b v T hf hC s μ hZ)
  have hMean : n ≤ canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f s := by
    rw [canonicalStaticFieldTiltedOccupation_eq_density (b.withParticles j) v T hf hC hZj s]
    exact hDensity
  have hWork : s * canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f s ≤ s * n :=
    mul_le_mul_of_nonpos_left hMean (neg_nonpos.mpr hField)
  have hMax : T.val * Real.log Q ≤ s * n :=
    staticFieldMaxPressure_le b v T hf hC s μ j hZ hZj hActive hSupport hWork
  have hRef : canonicalStaticFieldPressure b v T f s ≤ T.val * Real.log Q := by
    let k := Fin.last b.particles
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_log (staticFieldSectorRatio_pos b v T hf hC s μ k hZ hZ)
        (staticFieldSectorRatio_le_max b v T f s μ k)) T.property.le
    rw [staticFieldSectorRatio_log b v T hf hC s μ k hZ hZ] at h
    change canonicalStaticFieldPressure b v T f s -
      (canonicalFreeEnergy b v T - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - b.particles)) ≤ _ at h
    simpa only [sub_self, mul_zero, add_zero, sub_zero] using h
  exact hRef.trans hMax

/-- A uniform active-sector density lower bound at the chosen coupling
yields the repulsive pressure barrier for the original canonical law. -/
theorem canonicalStaticFieldPressure_barrier_of_activeDensities
    (b : Box) (v : Interaction) (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T)
    {field : ℝ} (hField : 0 ≤ field) (μ n : ℝ)
    (hSupport : ∀ j : Fin (b.particles + 1), canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) v T)
    (hDensity : ∀ j : Fin (b.particles + 1),
      staticFieldMaxSectorRatio b v T f (-field) μ = staticFieldSectorRatio b v T f (-field) μ j →
      n ≤ ∫ x, f x * (canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f (-field) x).toReal) :
    field * n ≤ -canonicalStaticFieldPressure b v T f (-field) := by
  obtain ⟨j, hj⟩ := exists_staticFieldActiveSector b v T f (-field) μ
  have h := canonicalStaticFieldPressure_le_of_activeDensity b v T hf hC hZ hField μ j hj (hSupport j) n (hDensity j hj)
  simpa only [neg_mul, neg_neg] using neg_le_neg h

/-- The closed quarter-cells supporting the inner static probes have the
same physical volume as the corresponding disjoint Euclidean quarter-cubes. -/
theorem volume_real_coldProbeQuarterCells (L : SideLength) {m : ℕ} (hm : 0 < m)
    (S : Finset (Child m)) :
    let radius := torusMeshWidth L m
    (volume : Measure (Torus L)).real (coldProbeHalfRegion L S (torusMeshCenter L) (radius / 4)) =
      (S.card : ℝ) * (radius / 4) ^ 3 := by
  intro radius
  have hR : 0 < radius := torusMeshWidth_pos L hm
  have hRL : radius ≤ L.val := div_le_self L.property.le (by exact_mod_cast Nat.succ_le_of_lt hm)
  let U (i : Child m) := box L.val (radius / 8) (torusMeshCenter L i)
  have hMeas (i : Child m) : MeasurableSet (U i) :=
    MeasurableSet.univ_pi (fun _ ↦ Metric.isClosed_closedBall.measurableSet)
  have hSub (i : Child m) : U i ⊆ torusTrimmedMeshCell L i (1 / 4) := by
    apply Set.Subset.trans _ (coldProbeInterior_subset_trimmedCell L hm i)
    intro x hx
    apply mem_univ_pi.mpr
    intro j
    have hD : dist (x j) (torusMeshCenter L i j) ≤ radius / 8 := Metric.mem_closedBall.mp (mem_univ_pi.mp hx j)
    exact Metric.mem_ball.mpr (hD.trans_lt (show radius / 8 < radius / 4 by linarith only [hR]))
  have hDisj : (↑S : Set (Child m)).PairwiseDisjoint U := by
    intro i _ j _ hij
    exact ((pairwise_disjoint_torusTrimmedMeshCell L hm (by norm_num : (0 : ℝ) ≤ 1 / 4)) hij).mono
      (hSub i) (hSub j)
  have hVol (i : Child m) : volume (U i) = ENNReal.ofReal ((radius / 4) ^ 3) := by
    change volume (univ.pi fun j ↦ Metric.closedBall (torusMeshCenter L i j) (radius / 8)) = _
    rw [volume_pi, Measure.pi_pi]
    simp only [AddCircle.volume_closedBall, show (2 : ℝ) * (radius / 8) = radius / 4 by ring,
      min_eq_right (show radius / 4 ≤ L.val by linarith)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by positivity)]
  have hRegion : coldProbeHalfRegion L S (torusMeshCenter L) (radius / 4) = ⋃ i ∈ S, U i := by
    unfold coldProbeHalfRegion U
    rw [show radius / 4 / 2 = radius / 8 by ring]
  rw [hRegion, Measure.real, measure_biUnion_finset hDisj (fun i _ ↦ hMeas i)]
  have hNonneg : 0 ≤ (radius / 4) ^ 3 := by positivity
  simp only [hVol, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hNonneg]

/-- A density lower bound on the actual inner quarter-cell union produces the
pressure barrier at the inverse-square field strength. -/
theorem coldProbeQuarterCells_pressureBarrier_of_activeDensities
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {ε : ℝ} (hε : 0 ≤ ε) (μ d : ℝ) :
    let radius := torusMeshWidth b.side m
    let U := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
    let f := U.indicator (fun _ ↦ (1 : ℝ))
    let field := ε / radius ^ 2
    (∀ j : Fin (b.particles + 1), canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) v T) →
    (∀ j : Fin (b.particles + 1),
      staticFieldMaxSectorRatio b v T f (-field) μ = staticFieldSectorRatio b v T f (-field) μ j →
      d * (volume : Measure (Torus b.side)).real U ≤ ∫ x, f x *
        (canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f (-field) x).toReal) →
    (ε * d / 64) * (S.card : ℝ) * radius ≤ -canonicalStaticFieldPressure b v T f (-field) := by
  intro radius U f field hSupport hDensity
  have hR : 0 < radius := torusMeshWidth_pos b.side hm
  have hU : MeasurableSet U := measurableSet_coldProbeHalfRegion _ _ _ _
  have hMf : Measurable f := measurable_const.indicator hU
  have hBf (x : Torus b.side) : |f x| ≤ 1 := by
    change |U.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1
    by_cases h : x ∈ U <;> simp [h]
  have h := canonicalStaticFieldPressure_barrier_of_activeDensities b v T hMf hBf hZ
    (div_nonneg hε (sq_nonneg radius)) μ (d * (volume : Measure (Torus b.side)).real U) hSupport hDensity
  refine le_trans (le_of_eq ?_) h
  rw [volume_real_coldProbeQuarterCells b.side hm S]
  field_simp [hR.ne', show torusMeshWidth b.side m ≠ 0 from hR.ne']
  ring

end
end BoseEinstein
