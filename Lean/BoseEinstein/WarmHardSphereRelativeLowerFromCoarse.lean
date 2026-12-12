import BoseEinstein.WarmHardSphereRetainedUsingNativeCap
import BoseEinstein.WarmRoundedQuarterNativeThermalUpper

/-! Native hard-sphere coarse filling and the exact two occupancy tests
give the retained lower input at the chosen arm parameters. -/

namespace BoseEinstein

open Filter Set MeasureTheory GoodSiteRouting MarkedSegment OAI.HardSphere
open scoped ENNReal Topology Classical

noncomputable section

/-- The coarse filling and anchor occupancy estimates on the original
relative mesh, in one and the same active sector. -/
def WarmRoundedHardSphereCoarseFillAndOccupancy (W gain δ thermal clearance : ℝ) (M : ℕ)
    (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ) {m : ℕ} (S : Finset (Child m)) : Prop :=
  match v with
  | .bounded _ => False
  | .hardSphere a =>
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
        let η := canonicalStaticFieldTiltedLaw b (.hardSphere a) T w (-1)
        let ν := η.map (fun p ↦ p.2.1.1)
        let V := (C.card : ℝ) * H ^ 3
        let U (r : C × SparseProbeAnchorOffset H) := sparseProbeRelativeAnchorCell full.side H
          (sparseProbeWarmCoarseOrigin full.side r.1.val) r.2
        let F (r : sparseProbeWarmFineAnchorCells full.side (n := fine) C) :=
          halfShiftedTorusMeshCell full.side r.val.1 r.val.2
        staticFieldMaxSectorRatio full (.hardSphere a) T w (-1) μ =
            staticFieldSectorRatio full (.hardSphere a) T w (-1) μ j ∧
        (thermal + δ / 2) * V ≤ (∫ p, canonicalTerminalCount b (exchangeCoarseMeshRegion full.side C) (fun _ ↦ univ) p ∂η) ∧
        2 * (exchangeNumberTailMean ν U M + ∑ r, ∫ p, (localMultipleCount (F r) p : ℝ) ∂ν) ≤ δ / 6 * V

set_option maxHeartbeats 3900000 in
/-- Choose the Gaussian cutoff before the arm, then use the native
thermal and fugacity estimates on each maximizing sector. -/
theorem exists_eventually_warmHardSphereRetainedLowerWithCap_of_coarseOccupancy
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {gain arm clearance : ℝ} (M : ℕ), 0 ≤ gain → 0 < arm → arm ≤ 2 → D ^ 2 * arm ≤ 64 * Real.pi →
    EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ
      (WarmRoundedHardSphereCoarseFillAndOccupancy (4 * (base : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) →
    EventuallyColdRoundedWitnesses (.hardSphere a) ρ T hρ base ζ
      (WarmRoundedHardSphereRetainedLowerWithCap (4 * (base : ℝ)) gain arm δ A D clearance M) := by
  obtain ⟨D, hD, hLower⟩ := exists_sparseProbeWarmHardSphere_relativeSupply_of_nativeOccupancy (B := 432) hA hδ
  refine ⟨D, hD, ?_⟩
  intro gain arm clearance M hGain hArm hArmHi hRange hOcc
  have hK := tendsto_densityDilationHealingLength (.hardSphere a) ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le (.hardSphere a) ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hShort := eventually_warmRoundedQuarterNativeShortReturn_and_fugacity (.hardSphere a) ρ T hρ hρ₀ hθ hWarm
    hArm hArmHi (show 0 < δ / 12 by positivity)
  let W := 4 * (base : ℝ)
  have hW : 0 < W := mul_pos (by norm_num) (Nat.cast_pos.mpr hBase)
  unfold EventuallyColdRoundedWitnesses at hOcc ⊢
  filter_upwards [hOcc] with nominal hNominal
  filter_upwards [hNominal, hPart, hShort, hK.eventually_ge_atTop (64 * Real.pi * W / arm)]
    with i hi hiPart hiShort hKLarge
  filter_upwards [hi, hiPart, hiShort] with box hb hbPart hbShort
  intro b v τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  let a' : SideLength := ⟨v.scatteringLength, v.scatteringLength_pos⟩
  have hv : v = .hardSphere a' := rfl
  have hBudget : WarmRoundedHardSphereCoarseFillAndOccupancy W gain δ (θ ^ (3 / 2 : ℝ)) clearance M b v τ K μ S :=
    hb mesh V hV hValid
  change WarmRoundedHardSphereRetainedLowerWithCap W gain arm δ A D clearance M b v τ K μ S
  rw [hv] at hBudget ⊢
  intro n' fiber C sites hC H hHlo hHhi hSites hHome hSep hWide
  obtain ⟨previous, hj, fine, hf, hClear, hActive, hCoarse, hOcc⟩ :=
    hBudget C sites hC hHlo hHhi hSites hHome hSep
  let j : Fin (b.particles + 1) := ⟨previous + 1, Nat.lt_succ_of_le hj⟩
  let k := sparseWholePeriodArmIndex a'.val (scaledInverseTemperature 1 τ) arm
  have hn : 0 < n' := by
    obtain ⟨c, _⟩ := hC
    exact Nat.zero_lt_of_lt (c 0).isLt
  have hZ : 0 < interactionPartitionFunction b (.hardSphere a') τ := (hbPart 0 (Nat.zero_le _)).2.1
  have huK : a'.val * K ^ 2 = 1 := by
    change a'.val * ((Real.sqrt a'.val)⁻¹) ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt a'.property.le, mul_inv_cancel₀ a'.property.ne']
  have hK₀ : 0 < K := inv_pos.mpr (Real.sqrt_pos_of_pos a'.property)
  obtain ⟨hThermal, hFugacity, hSmall⟩ := hbShort
  have hClock := sparseProbeWarm_nativeArm_bounds τ a'.property hArm hSmall
  have hR := (sparseProbeWarm_nativeArm_coarse_scales a'.property hArm hArmHi hK₀ hW huK
    hHlo hHhi hClock.1 hClock.2 hKLarge hD hRange).2.2.2.2
  refine ⟨previous, hj, hActive, ?_⟩
  simpa only [H, mul_assoc] using
    hLower b a' τ hn hf S C hGain hZ j k M hActive hFugacity hR hClear hWide hCoarse hThermal hOcc

end
end BoseEinstein
