import BoseEinstein.WarmSelectedQuarterFineCounts

/-! Exact relative anchor occupancy at the selected coarse scale. -/
namespace BoseEinstein

open Filter Set MeasureTheory GoodSiteRouting OAI.HardSphere
open scoped ENNReal Classical Topology

noncomputable section

/-- The coarse filling and anchor occupancy estimates on the original
relative mesh, in one and the same active sector. -/
def WarmSelectedQuarterCoarseFillAndOccupancy (A₀ W gain δ thermal clearance : ℝ) (M : ℕ)
  (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  ∀ {n fiber : ℕ} (C : Finset (Child n)) (sites : C × Fin fiber ↪ Child m), C.Nonempty →
    let H := torusMeshWidth full.side n
    4 * K ≤ H → A₀ * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
    (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
    (Pairwise fun i j : C ↦ 30 * H ≤
      torusDistance full.side (torusMeshCenter full.side i.val) (torusMeshCenter full.side j.val)) →
    ∃ (previous : ℕ) (hj : previous + 1 ≤ full.particles) (fine : ℕ), 0 < fine ∧
      4 * clearance < torusMeshWidth full.side fine / 2 ∧
      let w := sparseProbeQuarterField full.side S gain
      let j : Fin (full.particles + 1) := ⟨previous + 1, Nat.lt_succ_of_le hj⟩
      let b := full.withParticles j
      let η := canonicalStaticFieldTiltedLaw b v T w (-1)
      let ν := η.map (fun p ↦ p.2.1.1)
      let V := (C.card : ℝ) * H ^ 3
      let U (r : C × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell full.side H
        (sparseProbeWarmCoarseOrigin full.side r.1.val) r.2
      let F (r : sparseProbeWarmFineAnchorCells full.side (n := fine) C) :=
        halfShiftedTorusMeshCell full.side r.val.1 r.val.2
      staticFieldMaxSectorRatio full v T w (-1) μ =
          staticFieldSectorRatio full v T w (-1) μ j ∧
      (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount b (exchangeCoarseMeshRegion full.side C) (fun _ ↦ univ) p ∂η) ∧
      2 * (exchangeNumberTailMean ν U M + ∑ r, ∫ p, (localMultipleCount (F r) p : ℝ) ∂ν) ≤ δ / 6 * V

set_option maxHeartbeats 3800000 in
/-- Fix the relative-cell occupancy cap before the warm arm. It suffices
to bound the two actual fine multiple counts in each native active sector. -/
theorem exists_warmSelectedQuarterCoarseFillAndOccupancy_of_activeFineBounds {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ M : ℕ, ∀ (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m))
      {A₀ W gain δ thermal clearance : ℝ}, 0 ≤ gain → 0 < δ → 0 ≤ thermal → 1 ≤ K →
      0 < interactionPartitionFunction full v T →
      WarmSelectedQuarterFineCountsAndFilling r₀ A₀ W gain δ thermal clearance full v T K μ S →
      WarmSelectedQuarterCoarseFillAndOccupancy A₀ W gain δ thermal clearance M full v T K μ S := by
  obtain ⟨M, hFineBudget⟩ := exists_sparseProbeWarmRelative_occupancyBudget_of_fineCounts hr₀
  refine ⟨M, ?_⟩
  intro full v T K μ m S A₀ W gain δ thermal clearance hGain hδ hThermal hK hZ hBounds n fiber C sites hC H hHlo
    hSelected hHhi hSites hHome hSep
  let w := sparseProbeQuarterField full.side S gain
  let f (j : Fin (full.particles + 1)) := staticFieldSectorRatio full v T w (-1) μ j
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hActive : staticFieldMaxSectorRatio full v T w (-1) μ = f j :=
    le_antisymm (Finset.sup'_le _ _ hj) (staticFieldSectorRatio_le_max full v T w (-1) μ j)
  let b := full.withParticles j
  let η := canonicalStaticFieldTiltedLaw b v T w (-1)
  let V := (C.card : ℝ) * H ^ 3
  obtain ⟨hCoarse, fine₁, fine₂, hf₁, hf₂, hrFine, hClear, hFine₁, hFine₂⟩ :=
    hBounds C sites hC hHlo hSelected hHhi hSites hHome hSep j hActive
  have hH : 1 ≤ H := by linarith only [hHlo, hK]
  have hV : 0 < V := mul_pos (Nat.cast_pos.mpr hC.card_pos) (pow_pos (by linarith only [hH]) 3)
  have hCount : 0 < ∫ p, canonicalTerminalCount b (exchangeCoarseMeshRegion full.side C) (fun _ ↦ univ) p ∂η :=
    (mul_pos (by linarith only [hThermal, hδ]) hV).trans_le hCoarse
  have hj₀ := sparseProbeWarm_positiveSector_of_positive_count full j _ η hCount
  let previous := j.val - 1
  have hPrev : previous + 1 = j.val := Nat.sub_add_cancel hj₀
  have hPrevLe : previous + 1 ≤ full.particles := hPrev.symm ▸ Nat.le_of_lt_succ j.isLt
  let budget (k : ℕ) : Prop :=
    let b := full.withParticles k
    let η := canonicalStaticFieldTiltedLaw b v T w (-1)
    let ν := η.map (fun p ↦ p.2.1.1)
    let U (r : C × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell full.side H
      (sparseProbeWarmCoarseOrigin full.side r.1.val) r.2
    let F (r : sparseProbeWarmFineAnchorCells full.side (n := fine₂) C) := halfShiftedTorusMeshCell full.side r.val.1 r.val.2
    staticFieldMaxSectorRatio full v T w (-1) μ = staticFieldSectorRatio full v T w (-1) μ k ∧
    (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount b (exchangeCoarseMeshRegion full.side C) (fun _ ↦ univ) p ∂η) ∧
    2 * (exchangeNumberTailMean ν U M + ∑ r, ∫ p, (localMultipleCount (F r) p : ℝ) ∂ν) ≤ δ / 6 * V
  refine ⟨previous, hPrevLe, fine₂, hf₂, hClear, ?_⟩
  change budget (previous + 1)
  rw [hPrev]
  refine ⟨hActive, hCoarse, ?_⟩
  have hZj := wholePeriod_partition_pos_withParticles_le full v T hZ (Nat.le_of_lt_succ j.isLt)
  have hw := sparseProbeQuarterField_measurable full.side S gain
  have hwAbs (x : Torus full.side) : |w x| ≤ gain / (torusMeshWidth full.side m) ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hGain x)).trans_le
      (sparseProbeQuarterField_le full.side S hGain x)
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZj
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure b v T)
    (measurable_canonicalStaticFieldOccupation b T hw) (abs_canonicalStaticFieldOccupation_le b T hwAbs) _
  exact hFineBudget full.side hf₁ C (η.map (fun p ↦ p.2.1.1)) (fun i ↦ sparseProbeWarmCoarseOrigin full.side i.val)
    hH hrFine hSep M le_rfl hFine₁ hFine₂

/-- A single exact relative occupancy cap works on the selected layouts
in the three ordered limits for both interactions. -/
theorem exists_eventually_warmSelectedQuarterCoarseFillAndOccupancy_of_activeFineBounds_of_reducedTemperatureLimit
    (coarseFactor : ℕ) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} {ζ δ r₀ clearance : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀) :
    ∃ M : ℕ, ∀ {gain : ℝ}, 0 ≤ gain →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterFineCountsAndFilling r₀ (4 * (coarseFactor : ℝ))
          (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance) →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ))
          (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) := by
  obtain ⟨M, hOcc⟩ := exists_warmSelectedQuarterCoarseFillAndOccupancy_of_activeFineBounds hr₀
  refine ⟨M, ?_⟩
  intro gain hGain hFine
  have hK := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ hθ₁ hWarm
  unfold EventuallyWarmRoundedWitnesses at hFine ⊢
  filter_upwards [hFine] with nominal hNominal
  filter_upwards [hNominal, hPart, hK.eventually_ge_atTop (1 : ℝ)] with i hi hiPart hiK
  filter_upwards [hi, hiPart] with box hb hbPart
  intro b w τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  have hZ : 0 < interactionPartitionFunction b w τ := (hbPart 0 (Nat.zero_le _)).2.1
  intro p fiber
  exact hOcc b w τ K μ S hGain hδ (Real.rpow_nonneg hθ _) hiK hZ (hb mesh V hV hValid)
    (n := p) (fiber := fiber)

/-- Specialization to positive limiting reduced temperature. -/
theorem exists_eventually_warmSelectedQuarterCoarseFillAndOccupancy_of_activeFineBounds
    (coarseFactor : ℕ) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} {ζ δ r₀ clearance : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀) :
    ∃ M : ℕ, ∀ {gain : ℝ}, 0 ≤ gain →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterFineCountsAndFilling r₀ (4 * (coarseFactor : ℝ))
          (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance) →
      EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
        (WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ))
          (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) :=
  exists_eventually_warmSelectedQuarterCoarseFillAndOccupancy_of_activeFineBounds_of_reducedTemperatureLimit coarseFactor v ρ T hρ hρ₀ hθ.le hθ₁ hWarm hδ hr₀

end
end BoseEinstein
