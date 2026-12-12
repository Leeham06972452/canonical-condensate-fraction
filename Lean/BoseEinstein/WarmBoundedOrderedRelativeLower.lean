import BoseEinstein.WarmBoundedRelativeLowerFromCoarse
import BoseEinstein.WarmBoundedRetainedUsingNativeCap
import BoseEinstein.WarmRoundedQuarterNativeThermalUpper

/-! Ordered bounded retained lower mean from exact coarse filling and occupancy. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped ENNReal Classical Topology

noncomputable section

/-- The coarse filling and anchor occupancy estimates on the original
relative mesh, in one and the same active sector. -/
def WarmRoundedBoundedCoarseFillAndOccupancy (W gain δ thermal clearance : ℝ) (M : ℕ)
    (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  match v with
  | .hardSphere _ => False
  | .bounded a =>
    ∀ {n fiber : ℕ} (C : Finset (Child n)) (sites : C × Fin fiber ↪ Child m), C.Nonempty →
      let H := torusMeshWidth full.side n
      4 * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
      (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
      (Pairwise fun i j : C ↦ 30 * H ≤
        torusDistance full.side (torusMeshCenter full.side i.val) (torusMeshCenter full.side j.val)) →
      ∃ (previous : ℕ) (hj : previous + 1 ≤ full.particles) (fine : ℕ), 0 < fine ∧
        4 * clearance < torusMeshWidth full.side fine / 2 ∧
        let w := sparseProbeQuarterField full.side S gain
        let j : Fin (full.particles + 1) := ⟨previous + 1, Nat.lt_succ_of_le hj⟩
        let b := full.withParticles j
        let η := canonicalStaticFieldTiltedLaw b (.bounded a) T w (-1)
        let ν := η.map (fun p ↦ p.2.1.1)
        let V := (C.card : ℝ) * H ^ 3
        let U (r : C × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell full.side H
          (sparseProbeWarmCoarseOrigin full.side r.1.val) r.2
        let F (r : sparseProbeWarmFineAnchorCells full.side (n := fine) C) :=
          halfShiftedTorusMeshCell full.side r.val.1 r.val.2
        staticFieldMaxSectorRatio full (.bounded a) T w (-1) μ =
            staticFieldSectorRatio full (.bounded a) T w (-1) μ j ∧
        (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount b (exchangeCoarseMeshRegion full.side C) (fun _ ↦ univ) p ∂η) ∧
        2 * (exchangeNumberTailMean ν U M + ∑ r, ∫ p, (localMultipleCount (F r) p : ℝ) ∂ν) ≤ δ / 6 * V

set_option maxHeartbeats 3900000 in
/-- Choose the Gaussian cutoff before the arm, then use the native
thermal and fugacity estimates on each maximizing sector. -/
theorem exists_eventually_warmBoundedRetainedLowerWithCap_of_coarseOccupancy
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (_hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {gain arm clearance : ℝ} (M : ℕ), 0 ≤ gain → 0 < arm → arm ≤ 2 → D ^ 2 * arm ≤ 64 * Real.pi →
    EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
      (WarmRoundedBoundedCoarseFillAndOccupancy (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) →
    EventuallyColdRoundedWitnesses (.bounded a) ρ T hρ base ζ
      (WarmRoundedBoundedRetainedLowerWithCap (4 * (base : ℝ)) gain arm (δ / 6) A D clearance M) := by
  obtain ⟨D, hD, hLower⟩ := exists_sparseProbeWarmBounded_relativeSupply_of_nativeOccupancy (B := 432) hA hδ
  refine ⟨D, hD, ?_⟩
  intro gain arm clearance M hGain hArm hArmHi hRange hOcc
  have hK := tendsto_densityDilationHealingLength (.bounded a) ρ hρ hρ₀
  have hShort := eventually_warmRoundedQuarterNativeShortReturn_and_fugacity (.bounded a) ρ T hρ hρ₀ hθ hWarm
    hArm hArmHi (show 0 < δ / 12 by positivity)
  let W := 4 * (base : ℝ)
  have hW : 0 < W := mul_pos (by norm_num) (Nat.cast_pos.mpr hBase)
  unfold EventuallyColdRoundedWitnesses at hOcc ⊢
  filter_upwards [hOcc] with nominal hNominal
  filter_upwards [hNominal, hShort, hK.eventually_ge_atTop (64 * Real.pi * W / arm)]
    with i hi hiShort hKLarge
  filter_upwards [hi, hiShort] with box hb hbShort
  intro b v τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  let a' := a.canonicalDilation (densityDilationScale (hρ i))
    (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  have hv : v = .bounded a' := rfl
  have hBudget : WarmRoundedBoundedCoarseFillAndOccupancy W gain δ (θ ^ (3 / 2 : ℝ)) clearance M b v τ K μ S :=
    hb mesh V hV hValid
  change WarmRoundedBoundedRetainedLowerWithCap W gain arm (δ / 6) A D clearance M b v τ K μ S
  rw [hv] at hBudget ⊢
  intro n' fiber C sites hC H hHlo hHhi hSites hHome hSep hWide
  obtain ⟨previous, hj, fine, hf, hClear, hActive, hCoarse, hOcc⟩ :=
    hBudget C sites hC hHlo hHhi hSites hHome hSep
  let j : Fin (b.particles + 1) := ⟨previous + 1, Nat.lt_succ_of_le hj⟩
  let k := sparseWholePeriodArmIndex a'.scatteringLength (scaledInverseTemperature 1 τ) arm
  have hn : 0 < n' := by
    obtain ⟨c, _⟩ := hC
    exact Nat.zero_lt_of_lt (c 0).isLt
  have huK : a'.scatteringLength * K ^ 2 = 1 := by
    change a'.scatteringLength * ((Real.sqrt a'.scatteringLength)⁻¹) ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt a'.scatteringLength_pos.le, mul_inv_cancel₀ a'.scatteringLength_pos.ne']
  have hK₀ : 0 < K := inv_pos.mpr (Real.sqrt_pos_of_pos a'.scatteringLength_pos)
  obtain ⟨hThermal, hFugacity, hSmall⟩ := hbShort
  have hClock := sparseProbeWarm_nativeArm_bounds τ a'.scatteringLength_pos hArm hSmall
  have hR := (sparseProbeWarm_nativeArm_coarse_scales a'.scatteringLength_pos hArm hArmHi hK₀ hW huK
    hHlo hHhi hClock.1 hClock.2 hKLarge hD hRange).2.2.2.2
  refine ⟨previous, hj, hActive, ?_⟩
  simpa only [H, mul_assoc] using
    hLower b a' τ hn hf S C hGain j k M hActive hFugacity hR hClear hWide hCoarse hThermal hOcc


end
end BoseEinstein

