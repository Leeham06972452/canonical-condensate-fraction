import BoseEinstein.WarmHardSphereCoarseFromFineBudgets
import BoseEinstein.WarmBoundedOrderedRelativeLower

/-! The actual bounded coarse input from the same two fine multiple counts. -/
namespace BoseEinstein

open Filter Set MeasureTheory GoodSiteRouting OAI.HardSphere
open scoped ENNReal Classical Topology

noncomputable section

/-- The original coarse filling and the two fine multiple counts in the
native maximizing quarter-field law. -/
def WarmRoundedBoundedFineCountsAndFilling (r₀ W gain δ thermal clearance : ℝ)
    (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  match v with
  | .hardSphere _ => False
  | .bounded a =>
      ∀ {n fiber : ℕ} (C : Finset (Child n)) (sites : C × Fin fiber ↪ Child m), C.Nonempty →
        let H := torusMeshWidth full.side n
        4 * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
        (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
        (Pairwise fun i j : C ↦ 30 * H ≤ torusDistance full.side (torusMeshCenter full.side i.val) (torusMeshCenter full.side j.val)) →
        ∀ (j : Fin (full.particles + 1)),
        let w := sparseProbeQuarterField full.side S gain
        let b := full.withParticles j
        let η := canonicalStaticFieldTiltedLaw b (.bounded a) T w (-1)
        let ν := η.map (fun p ↦ p.2.1.1)
        let V := (C.card : ℝ) * H ^ 3
        let origin (i : C) := sparseProbeWarmCoarseOrigin full.side i.val
        staticFieldMaxSectorRatio full (.bounded a) T w (-1) μ = staticFieldSectorRatio full (.bounded a) T w (-1) μ j →
        ((thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount b (exchangeCoarseMeshRegion full.side C) (fun _ ↦ univ) p ∂η)) ∧
        ∃ fine₁ fine₂ : ℕ, 0 < fine₁ ∧ 0 < fine₂ ∧ r₀ ≤ torusMeshWidth full.side fine₁ ∧
          4 * clearance < torusMeshWidth full.side fine₂ / 2 ∧
          let F (r : sparseProbeWarmFineAnchorCells full.side (n := fine₂) C) :=
            halfShiftedTorusMeshCell full.side r.val.1 r.val.2
          (∑ q ∈ sparseProbeWarmRelativeFinePatch full.side H origin fine₁,
            ∫ x, (localMultipleCount (torusMeshCell full.side q) x : ℝ) ∂ν) ≤ δ / 36 * V ∧
          (∑ r, ∫ x, (localMultipleCount (F r) x : ℝ) ∂ν) ≤ δ / 36 * V

set_option maxHeartbeats 3800000 in
/-- Fix the relative-cell occupancy cap before the warm arm. It suffices
to bound the two actual fine multiple counts in each native active sector. -/
theorem exists_warmBoundedCoarseFillAndOccupancy_of_activeFineBounds {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ M : ℕ, ∀ (full : Box) (a : BoundedRepulsion) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m))
      {W gain δ thermal clearance : ℝ}, 0 ≤ gain → 0 < δ → 0 ≤ thermal → 1 ≤ K →
      WarmRoundedBoundedFineCountsAndFilling r₀ W gain δ thermal clearance full (.bounded a) T K μ S →
      WarmRoundedBoundedCoarseFillAndOccupancy W gain δ thermal clearance M full (.bounded a) T K μ S := by
  obtain ⟨M, hFineBudget⟩ := exists_sparseProbeWarmRelative_occupancyBudget_of_fineCounts hr₀
  refine ⟨M, ?_⟩
  intro full a T K μ m S W gain δ thermal clearance hGain hδ hThermal hK hBounds n fiber C sites hC H hHlo
    hHhi hSites hHome hSep
  let v := Interaction.bounded a
  let w := sparseProbeQuarterField full.side S gain
  let f (j : Fin (full.particles + 1)) := staticFieldSectorRatio full v T w (-1) μ j
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hActive : staticFieldMaxSectorRatio full v T w (-1) μ = f j :=
    le_antisymm (Finset.sup'_le _ _ hj) (staticFieldSectorRatio_le_max full v T w (-1) μ j)
  let b := full.withParticles j
  let η := canonicalStaticFieldTiltedLaw b v T w (-1)
  let V := (C.card : ℝ) * H ^ 3
  obtain ⟨hCoarse, fine₁, fine₂, hf₁, hf₂, hrFine, hClear, hFine₁, hFine₂⟩ :=
    hBounds C sites hC hHlo hHhi hSites hHome hSep j hActive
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
  have hZj := boundedPartitionFunction_pos b a T
  have hw := sparseProbeQuarterField_measurable full.side S gain
  have hwAbs (x : Torus full.side) : |w x| ≤ gain / (torusMeshWidth full.side m) ^ 2 :=
    (abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hGain x)).trans_le
      (sparseProbeQuarterField_le full.side S hGain x)
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZj
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw (canonicalLoopMeasure b v T)
    (measurable_canonicalStaticFieldOccupation b T hw) (abs_canonicalStaticFieldOccupation_le b T hwAbs) _
  exact hFineBudget full.side hf₁ C (η.map (fun p ↦ p.2.1.1)) (fun i ↦ sparseProbeWarmCoarseOrigin full.side i.val)
    hH hrFine hSep M le_rfl hFine₁ hFine₂

/-- One finite cap works on all native rounded witnesses throughout the
ordered limits, once the two fine-count bounds are available. -/
theorem exists_eventually_warmBoundedCoarseFillAndOccupancy_of_activeFineBounds
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (_hθ₁ : θ < 1)
    (_hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} {ζ δ r₀ clearance : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀) :
    ∃ M : ℕ, ∀ {gain : ℝ}, 0 ≤ gain →
      EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
        (WarmRoundedBoundedFineCountsAndFilling r₀ (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance) →
      EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
        (WarmRoundedBoundedCoarseFillAndOccupancy (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) := by
  obtain ⟨M, hOcc⟩ := exists_warmBoundedCoarseFillAndOccupancy_of_activeFineBounds hr₀
  refine ⟨M, ?_⟩
  intro gain hGain hFine
  have hK := tendsto_densityDilationHealingLength (.bounded a) ρ hρ hρ₀
  unfold EventuallyColdRoundedWitnesses at hFine ⊢
  filter_upwards [hFine] with nominal hNominal
  filter_upwards [hNominal, hK.eventually_ge_atTop (1 : ℝ)] with i hi hiK
  filter_upwards [hi] with box hb
  intro b v τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  let a' := a.canonicalDilation (densityDilationScale (hρ i))
    (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  have hv : v = .bounded a' := rfl
  have h : WarmRoundedBoundedCoarseFillAndOccupancy (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M
      b (.bounded a') τ K μ S :=
    hOcc b a' τ K μ S hGain hδ (Real.rpow_nonneg hθ.le _) hiK (hb mesh V hV hValid)
  change WarmRoundedBoundedCoarseFillAndOccupancy _ _ _ _ _ _ b v τ K μ S
  rw [hv]
  exact @h

end
end BoseEinstein


