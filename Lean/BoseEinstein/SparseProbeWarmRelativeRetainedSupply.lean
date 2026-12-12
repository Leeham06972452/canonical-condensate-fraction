import BoseEinstein.SparseProbeWarmHardSphereRelativeDensity
import BoseEinstein.SparseProbeWarmQuarterSelectedSupply
import BoseEinstein.SparseProbeWarmQuarterTailBudget

/-! The warm long supply with the relative anchor test follows from the
same physical coarse count, short-cycle bound, and displacement estimate. -/

namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private integrable_sparseProbeLabelCount from BoseEinstein.SparseProbeAnchorCongestion

noncomputable section

set_option maxHeartbeats 2600000 in
/-- The relative old-root supply uses the model-independent decomposition
of coarse mass into short roots, far anchors, and anchor exclusions. -/
theorem lintegral_sparseProbeWarm_relativeSupply_of_countBudgets
    (B : Box) {m fine : ℕ} (hm : 0 < m) (hf : 0 < fine) (coarse : Finset (Child m))
    (origin : coarse → Fin 3 → ℝ) (k M : ℕ) {H R clearance thermal δ : ℝ}
    (hR : R ≤ torusMeshWidth B.side m) (hFine : 4 * clearance < torusMeshWidth B.side fine / 2)
    (η : Measure (CanonicalLoopSample B)) [IsFiniteMeasure η] :
    let C := exchangeCoarseMeshRegion B.side coarse
    let V := (coarse.card : ℝ) * torusMeshWidth B.side m ^ 3
    let ν := η.map (fun p ↦ p.2.1.1)
    let U (h : coarse × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell B.side H (origin h.1) h.2
    let F (i : sparseProbeWarmFineAnchorCells B.side (n := fine) coarse) := halfShiftedTorusMeshCell B.side i.val.1 i.val.2
    (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount B C (fun _ ↦ univ) p ∂η) →
    (∫ p, canonicalTerminalCount B C (fun i ↦ {σ | rootedCycleLength σ i ≤ halfPieces k}) p ∂η) ≤
      V * (thermal + δ / 12) →
    (∫ p, ((sparseProbeWarmFarOldRoots B coarse k R p).card : ℝ) ∂η) ≤ δ / 12 * V →
    2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) ≤ δ / 6 * V →
    ENNReal.ofReal (δ / 6 * V) ≤ ∑ i : coarse,
      ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots B coarse origin k H R clearance M i p.1 p.2.1).card ∂η := by
  intro C V ν U F hCoarse hShort hFar hOcc
  have hC : MeasurableSet C := measurableSet_exchangeCoarseMeshRegion B.side coarse
  have hSplit := sparseProbe_integral_retained_add_short B hC (halfPieces k) η
  have hDisplacement := integral_sparseProbeWarmNearOldRoots_add_far B coarse k R η
  have hCongestion := integral_sparseProbeWarmBoundedRelativeOldRoots_add_occupancy_ge B coarse origin k
    (H := H) M hf hR hFine η
  let roots := sparseProbeWarmBoundedRelativeOldRoots B coarse origin k H R clearance M
  have hCount : δ / 6 * V ≤ ∫ p, ((roots p).card : ℝ) ∂η := by
    change _ ≤ (∫ p, ((roots p).card : ℝ) ∂η) +
      2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) at hCongestion
    linarith only [hCoarse, hShort, hSplit, hDisplacement, hFar, hCongestion, hOcc]
  have hInt : Integrable (fun p ↦ ((roots p).card : ℝ)) η :=
    integrable_sparseProbeLabelCount roots (measurableSet_mem_sparseProbeWarmBoundedRelativeOldRoots B coarse origin k H R clearance M)
  have hL := ENNReal.ofReal_le_ofReal hCount
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)] at hL
  simp only [ENNReal.ofReal_natCast] at hL
  have hMeas (i : coarse) : Measurable (fun p : CanonicalLoopSample B ↦
      ((sparseProbeWarmRelativeCoarseRoots B coarse origin k H R clearance M i p.1 p.2.1).card : ℝ≥0∞)) := by
    apply measurable_from_prod_countable_right
    intro σ
    have hCard := (Finset.measurable_fun_sum Finset.univ fun l _ ↦
      measurable_const.ite ((measurableSet_mem_sparseProbeWarmRelativeCoarseRoots B coarse origin k H R clearance M i σ l).preimage
        measurable_fst) measurable_const : Measurable (fun p : LoopPathSample B ↦ ∑ l : Fin B.particles,
          if l ∈ sparseProbeWarmRelativeCoarseRoots B coarse origin k H R clearance M i σ p.1 then (1 : ℝ≥0∞) else 0))
    convert hCard using 1
    ext p
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← lintegral_finsetSum _ (fun i _ ↦ hMeas i)]
  exact hL.trans_eq (lintegral_congr fun p ↦
    (sparseProbeWarmRelativeCoarseRoots_sum_card B hm coarse origin k H R clearance M p).symm)

/-- The actual maximizing hard-sphere quarter law supplies the relative
old-root count from the physical thermal sum and native occupancy budgets. -/
theorem lintegral_sparseProbeWarmHardSphere_relativeSupply_ge
    (b : Box) (a : SideLength) (T : Temperature) {m n fine : ℕ}
    (hm : 0 < m) (hf : 0 < fine) (S : Finset (Child n)) (coarse : Finset (Child m))
    (origin : coarse → Fin 3 → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (μ : ℝ) (j : Fin (b.particles + 1)) (k M : ℕ)
    {H R clearance thermal δ : ℝ}
    (hR : R ≤ torusMeshWidth b.side m) (hFine : 4 * clearance < torusMeshWidth b.side fine / 2)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    let B := b.withParticles j
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField b.side S ε
    let η := canonicalStaticFieldTiltedLaw B v T w (-1)
    let ν := η.map (fun p ↦ p.2.1.1)
    let C := exchangeCoarseMeshRegion b.side coarse
    let V := (coarse.card : ℝ) * torusMeshWidth b.side m ^ 3
    let U (h : coarse × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell b.side H (origin h.1) h.2
    let F (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) := halfShiftedTorusMeshCell b.side i.val.1 i.val.2
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount B C (fun _ ↦ univ) p ∂η) →
    (∑ l ∈ Finset.range (halfPieces k),
      (freeTorusHeatKernel b.side ((l + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
        Real.exp (μ * (l + 1 : ℕ) / T.val)) ≤ thermal + δ / 12 →
    (∫ p, ((sparseProbeWarmFarOldRoots B coarse k R p).card : ℝ) ∂η) ≤ δ / 12 * V →
    2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) ≤ δ / 6 * V →
    ENNReal.ofReal (δ / 6 * V) ≤ ∑ i : coarse,
      ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots B coarse origin k H R clearance M i p.1 p.2.1).card ∂η := by
  intro B v w η ν C V U F hActive hCoarse hThermal hFar hOcc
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
  exact lintegral_sparseProbeWarm_relativeSupply_of_countBudgets B hm hf coarse origin k M hR hFine η
    hCoarse hShort hFar hOcc

/-- Choose the displacement cutoff from the native wide cap before
choosing the arm duration. The cutoff does not require the active sector
to have more particles than the cycle threshold. -/
theorem exists_sparseProbeWarmHardSphere_relativeSupply_of_nativeOccupancy {A B δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (b : Box) (a : SideLength) (T : Temperature) {m n fine : ℕ}
    (_hm : 0 < m) (_hf : 0 < fine) (S : Finset (Child n)) (coarse : Finset (Child m))
    {ε μ clearance thermal : ℝ} (_hε : 0 ≤ ε) (_hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (j : Fin (b.particles + 1)) (k M : ℕ),
    let P := b.withParticles j
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField b.side S ε
    let η := canonicalStaticFieldTiltedLaw P v T w (-1)
    let ν := η.map (fun p ↦ p.2.1.1)
    let C := exchangeCoarseMeshRegion b.side coarse
    let H := torusMeshWidth b.side m
    let V := (coarse.card : ℝ) * H ^ 3
    let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    let origin (i : coarse) := sparseProbeWarmCoarseOrigin b.side i.val
    let U (h : coarse × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell b.side H (origin h.1) h.2
    let F (i : sparseProbeWarmFineAnchorCells b.side (n := fine) coarse) := halfShiftedTorusMeshCell b.side i.val.1 i.val.2
    staticFieldMaxSectorRatio b v T w (-1) μ = staticFieldSectorRatio b v T w (-1) μ j →
    μ * (halfPieces k : ℝ) / T.val ≤ B → D * Real.sqrt l ≤ H →
    4 * clearance < torusMeshWidth b.side fine / 2 →
    SparseProbeQuarterWideDensityCaps b a T S ε μ (6 * H) (fun i : coarse ↦ torusMeshCenter b.side i.val) A →
    (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount P C (fun _ ↦ univ) p ∂η) →
    (∑ l' ∈ Finset.range (halfPieces k),
      (freeTorusHeatKernel b.side ((l' + 1 : ℕ) * T.val⁻¹) 0 0).toReal *
        Real.exp (μ * (l' + 1 : ℕ) / T.val)) ≤ thermal + δ / 12 →
    2 * (exchangeNumberTailMean ν U M + ∑ i, ∫ z, (localMultipleCount (F i) z : ℝ) ∂ν) ≤ δ / 6 * V →
    ENNReal.ofReal (δ / 6 * V) ≤ ∑ i : coarse,
      ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots P coarse origin k H (D * Real.sqrt l) clearance M i p.1 p.2.1).card ∂η := by
  obtain ⟨D, hD, hFar⟩ := exists_sparseProbeWarmQuarter_activeFarBudget (B := B) hA hδ
  refine ⟨D, hD, ?_⟩
  intro b a T m n fine hm hf S coarse ε μ clearance thermal hε hZ j k M P v w η ν C H V l origin U F
    hActive hFugacity hR hFine hCap hCoarse hThermal hOcc
  have hH : 0 ≤ H := div_nonneg b.side.property.le (Nat.cast_nonneg _)
  refine lintegral_sparseProbeWarmHardSphere_relativeSupply_ge b a T hm hf S coarse origin hε μ j k M
    hR hFine hZ hActive hCoarse hThermal ?_ hOcc
  by_cases hLarge : halfPieces k < j.val
  · exact hFar b a T hm S coarse hε (by positivity : 0 ≤ 6 * H) hZ j k hLarge hActive hFugacity hCap
  · have hEmpty (p : CanonicalLoopSample P) : sparseProbeWarmFarOldRoots P coarse k (D * Real.sqrt l) p = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      have hLong := ((Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2).2
      exact hLarge (hLong.trans_le (rootedCycleLength_le p.1 r))
    change (∫ p, ((sparseProbeWarmFarOldRoots P coarse k (D * Real.sqrt l) p).card : ℝ) ∂η) ≤ δ / 12 * V
    simp only [hEmpty, Finset.card_empty, Nat.cast_zero, integral_zero]
    exact mul_nonneg (div_nonneg hδ.le (by norm_num)) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hH _))

end
end BoseEinstein
