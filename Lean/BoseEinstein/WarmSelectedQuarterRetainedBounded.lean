import BoseEinstein.WarmSelectedQuarterReferenceCaps
import BoseEinstein.WarmSelectedQuarterRelativeOccupancy
import BoseEinstein.WarmBoundedOrderedLongSupplyParameters

/-! The selected large layout retains the original bounded-repulsion quarter-field law. -/
namespace BoseEinstein

open Filter Set MeasureTheory GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped Classical ENNReal Topology

noncomputable section

/-- The physical retained lower mean in the maximizing sector on the
represented coarse cubes. The selected layout is the one used for the cap. -/
def WarmSelectedBoundedRetainedLowerWithCap (A₀ W gain arm δ A D clearance : ℝ) (M : ℕ)
    (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ)
    {m : ℕ} (S : Finset (Child m)) : Prop :=
  match v with
  | .hardSphere _ => False
  | .bounded a =>
    ∀ {n fiber : ℕ} (C : Finset (Child n)) (sites : C × Fin fiber ↪ Child m), C.Nonempty →
      let H := torusMeshWidth full.side n
      4 * K ≤ H → A₀ * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
      (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
      (Pairwise fun i j : C ↦ 30 * H ≤
        torusDistance full.side (torusMeshCenter full.side i.val) (torusMeshCenter full.side j.val)) →
      BoundedQuarterWideDensityCaps full a T S gain μ (6 * H)
        (fun i : C ↦ torusMeshCenter full.side i.val) A →
      ∃ (previous : ℕ) (hj : previous + 1 ≤ full.particles),
        let w := sparseProbeQuarterField full.side S gain
        let j : Fin (full.particles + 1) := ⟨previous + 1, Nat.lt_succ_of_le hj⟩
        let b := full.withParticles j
        let η := canonicalStaticFieldTiltedLaw b (.bounded a) T w (-1)
        let k := sparseWholePeriodArmIndex a.scatteringLength (scaledInverseTemperature 1 T) arm
        let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
        let origin (i : C) := sparseProbeWarmCoarseOrigin full.side i.val
        staticFieldMaxSectorRatio full (.bounded a) T w (-1) μ =
            staticFieldSectorRatio full (.bounded a) T w (-1) μ j ∧
        ENNReal.ofReal (δ * ((C.card : ℝ) * H ^ 3)) ≤ ∑ i : C,
          ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots b C origin k H (D * Real.sqrt l) clearance M i p.1 p.2.1).card ∂η

/-- The actual separated coarse cap and physical retained lower bound assemble
the native bounded replant input at the same rounded witness and clock. -/
theorem exists_eventually_warmSelectedBoundedRetainedData_of_occupancyAndLowerWithCap_of_periodBound
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (hPeriod : ∀ᶠ i in atTop,
      (densityDilationTemperature (hρ i) (T i)).val⁻¹ ≤ densityDilationHealingLength (.bounded a) (hρ i) ^ 2)
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ mass : ℝ} (R₀ : ℝ) (hζ : ζ ≤ 1) (hMass : 0 ≤ mass) :
    ∃ A : ℝ, 0 ≤ A ∧ R₀ ≤ A ∧ ∀ gain arm δ D clearance : ℝ, ∀ M : ℕ, 0 ≤ gain → gain ≤ 1 →
      EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) →
      EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
        (WarmSelectedBoundedRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm δ A D clearance M) →
      EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
        (WarmRoundedBoundedRetainedInput (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M) := by
  obtain ⟨raw, hRaw, hCap⟩ := exists_eventually_warmSelectedQuarterBalancedReferenceCaps_of_occupancy_of_periodBound hCoarseFactor
    (.bounded a) ρ T hρ hρ₀ hθ hθ₁ hWarm hPeriod hBase hζ hMass
  let A := max raw R₀
  refine ⟨A, hRaw.trans (le_max_left _ _), le_max_right _ _, ?_⟩
  intro gain arm δ D clearance M hGain hGain₁ hOcc hLower
  have hWide := hCap gain hGain hGain₁ hOcc
  have hK := tendsto_densityDilationHealingLength (.bounded a) ρ hρ hρ₀
  unfold EventuallyWarmRoundedWitnesses at hLower ⊢
  filter_upwards [hWide, hLower] with nominal hnWide hnLower
  filter_upwards [hnWide, hnLower, hK.eventually_ge_atTop ((base : ℝ) * nominal)]
    with i hiWide hiLower hiScale
  filter_upwards [hiWide, hiLower] with box hbWide hbLower
  intro b w τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  let a' := a.canonicalDilation (densityDilationScale (hρ i))
    (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  have hw : w = .bounded a' := rfl
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hn : 0 < n := pow_pos hBase _
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hH := RoundedCondensateMesh.selectedWarmCoarseWidth b.side hBase mesh
  have hCoarseFactor' : (1 : ℝ) ≤ (coarseFactor : ℝ) := by exact_mod_cast hCoarseFactor
  have hK₀ : 0 < K := inv_pos.mpr (Real.sqrt_pos_of_pos w.scatteringLength_pos)
  have hHlo : 4 * K ≤ torusMeshWidth b.side n := by
    have h := mul_le_mul_of_nonneg_right hCoarseFactor' (show 0 ≤ 4 * K by positivity)
    exact (by linarith only [h] : 4 * K ≤ 4 * (coarseFactor : ℝ) * K).trans hH.1
  have hHhi := hH.2.le
  have hFine : r ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiScale
  obtain ⟨C, hC, fiber, sites, hSites, hHome, hSep, hWide⟩ := hbWide mesh V hV hValid
  have hPhysicalWide : BoundedQuarterWideDensityCaps b a' τ S gain μ (6 * torusMeshWidth b.side n)
      (fun i : C ↦ torusMeshCenter b.side i.val) A := by
    have hMono : (Fintype.card C : ℝ≥0∞) * ENNReal.ofReal raw ≤
        (Fintype.card C : ℝ≥0∞) * ENNReal.ofReal A :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    exact ⟨fun j center hCenter ↦ (hWide.1 j center hCenter).mono (fun _ h ↦ h.trans hMono),
      fun j probe z hProbe hDistance ↦ (hWide.2 j probe z hProbe hDistance).trans hMono⟩
  have hLower' : WarmSelectedBoundedRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm δ A D clearance M
      b w τ K μ S := hbLower mesh V hV hValid
  have hLowerBounded : WarmSelectedBoundedRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm δ A D clearance M
      b (.bounded a') τ K μ S := hw ▸ hLower'
  change Nonempty (WarmRoundedBoundedRetainedData (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M
    b a' τ K μ S)
  obtain ⟨previous, hPrevious, hActive, hRetained⟩ :=
    hLowerBounded C sites hC hHlo hH.1 hHhi hSites hHome hSep hPhysicalWide
  exact ⟨{
    coarseSize := n
    coarseSize_pos := hn
    fineSize_pos := hm
    coarse := C
    fiber := fiber
    sites := sites
    full_sites := hSites
    home := hHome
    width_lo := hHlo
    width_hi := hHhi
    fine_width := hFine
    growth := sparseTorusGrowth_subperiodWitnessSites b.side hm hMesh V hV hValid
    previous := previous
    sector_le := hPrevious
    active := hActive
    wide := hPhysicalWide
    lower := hRetained
  }⟩

/-- Specialization to positive limiting reduced temperature. -/
theorem exists_eventually_warmSelectedBoundedRetainedData_of_occupancyAndLowerWithCap
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ mass : ℝ} (R₀ : ℝ) (hζ : ζ ≤ 1) (hMass : 0 ≤ mass) :
    ∃ A : ℝ, 0 ≤ A ∧ R₀ ≤ A ∧ ∀ gain arm δ D clearance : ℝ, ∀ M : ℕ, 0 ≤ gain → gain ≤ 1 →
      EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) →
      EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
        (WarmSelectedBoundedRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm δ A D clearance M) →
      EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
        (WarmRoundedBoundedRetainedInput (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M) :=
  exists_eventually_warmSelectedBoundedRetainedData_of_occupancyAndLowerWithCap_of_periodBound a ρ T hρ hρ₀ hθ.le hθ₁ hWarm
    (eventually_nativeInverseTemperature_le_healingLength_sq (.bounded a) ρ T hρ hρ₀ hθ hWarm)
    hCoarseFactor hBase R₀ hζ hMass


set_option maxHeartbeats 3900000 in
/-- Choose the Gaussian cutoff before the arm, then use the native
thermal and fugacity estimates on each maximizing sector. -/
theorem exists_eventually_warmSelectedBoundedRetainedLowerWithCap_of_coarseOccupancy_of_periodBound
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (_hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (hPeriod : Tendsto (fun i ↦ ((Interaction.bounded a).densityDilation (hρ i)).scatteringLength *
      scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i))) atTop (𝓝 0))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {gain arm clearance : ℝ} (M : ℕ), 0 ≤ gain → 0 < arm → arm ≤ 2 → D ^ 2 * arm ≤ 64 * Real.pi →
    EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
      (WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) →
    EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
      (WarmSelectedBoundedRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm (δ / 6) A D clearance M) := by
  obtain ⟨D, hD, hLower⟩ := exists_sparseProbeWarmBounded_relativeSupply_of_nativeOccupancy (B := 432) hA hδ
  refine ⟨D, hD, ?_⟩
  intro gain arm clearance M hGain hArm hArmHi hRange hOcc
  have hK := tendsto_densityDilationHealingLength (.bounded a) ρ hρ hρ₀
  have hNative := eventually_nativeInverseTemperature_ge_of_reducedTemperature_lt_one ρ T hρ hθ₁ hWarm
  have hβ₀ : 0 < 4 * Real.pi * (idealTemperature 1)⁻¹ := by positivity [idealTemperature_pos one_pos]
  have hScaled : ∀ᶠ i in atTop,
      4 * Real.pi * (idealTemperature 1)⁻¹ ≤
        scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i)) := by
    filter_upwards [hNative] with i hβ
    rw [sparseProbeWarm_scaledInverseTemperature_one]
    exact mul_le_mul_of_nonneg_left hβ (by positivity)
  have hShort := eventually_warmRoundedQuarterNativeShortReturn_and_fugacity_of_periodLimit (.bounded a) ρ T hρ
    hβ₀ hWarm hScaled hPeriod hArm hArmHi (show 0 < δ / 12 by positivity)
  let W := 4 * ((coarseFactor * base : ℕ) : ℝ)
  have hW : 0 < W := mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.mul_pos hCoarseFactor hBase))
  unfold EventuallyWarmRoundedWitnesses at hOcc ⊢
  filter_upwards [hOcc] with nominal hNominal
  filter_upwards [hNominal, hShort, hK.eventually_ge_atTop (64 * Real.pi * W / arm)]
    with i hi hiShort hKLarge
  filter_upwards [hi, hiShort] with box hb hbShort
  intro b v τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  let a' := a.canonicalDilation (densityDilationScale (hρ i))
    (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  have hv : v = .bounded a' := rfl
  have hBudget : WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ)) W gain δ (θ ^ (3 / 2 : ℝ)) clearance M b v τ K μ S :=
    hb mesh V hV hValid
  change WarmSelectedBoundedRetainedLowerWithCap (4 * (coarseFactor : ℝ)) W gain arm (δ / 6) A D clearance M b v τ K μ S
  rw [hv] at hBudget ⊢
  intro n' fiber C sites hC H hHlo hSelected hHhi hSites hHome hSep hWide
  obtain ⟨previous, hj, fine, hf, hClear, hActive, hCoarse, hOcc⟩ :=
    hBudget C sites hC hHlo hSelected hHhi hSites hHome hSep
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

/-- Specialization to positive limiting reduced temperature. -/
theorem exists_eventually_warmSelectedBoundedRetainedLowerWithCap_of_coarseOccupancy
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (_hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {gain arm clearance : ℝ} (M : ℕ), 0 ≤ gain → 0 < arm → arm ≤ 2 → D ^ 2 * arm ≤ 64 * Real.pi →
    EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
      (WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) →
    EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
      (WarmSelectedBoundedRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm (δ / 6) A D clearance M) :=
  exists_eventually_warmSelectedBoundedRetainedLowerWithCap_of_coarseOccupancy_of_periodBound a ρ T hρ hρ₀ hθ.le _hθ₁ hWarm
    (tendsto_scatteringLength_mul_scaledInverseTemperature_of_positive_reducedTemperature
      (.bounded a) ρ T hρ hρ₀ hθ hWarm)
    hCoarseFactor hBase hδ hA


/-- The physical relative retained mean and native weighted density cap
supply the original ordered warm long quota with a fixed positive gain. -/
theorem exists_eventually_warmSelectedBoundedLongSupply_parameters_of_periodLimit
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1)
    (hNative : ∀ᶠ i in atTop, β₀ ≤ (densityDilationTemperature (hρ i) (T i)).val⁻¹)
    (hPeriod : Tendsto (fun i ↦ ((Interaction.bounded a).densityDilation (hρ i)).scatteringLength *
      scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i))) atTop (𝓝 0))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ δ A D clearance R₀ : ℝ}
    (hζ : ζ < 1) (hδ : 0 < δ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hClearance : 0 < clearance)
    (hR₀ : 0 ≤ R₀) (hRange : confinementRange (.bounded a) / a.scatteringLength ≤ R₀) (hRA : R₀ ≤ A) (M : ℕ) :
    ∃ gain arm quota : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧ D ^ 2 * arm ≤ 64 * Real.pi ∧ 0 < quota ∧
      (EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
        (WarmRoundedBoundedRetainedInput (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M) →
        EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
          (fun b v τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b v τ μ S)) := by
  have hW : 0 < 4 * ((coarseFactor * base : ℕ) : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.mul_pos hCoarseFactor hBase))
  obtain ⟨gain, arm, quota, u₀, hGain, hGainHi, hArm, hArmHi, hArmRange, hQuota, hu₀, hLong⟩ :=
    exists_warmRoundedBoundedLongSupply_of_retainedData_of_smallPeriod hW hζ hδ hA hD hClearance (by norm_num : (0 : ℝ) ≤ 1)
      hR₀ hRA hβ₀ hβ₀₁ M
  refine ⟨gain, arm, quota, hGain, hGainHi, hArm, hArmHi, hArmRange, hQuota, ?_⟩
  intro hRetained
  let u (i : ℕ) := ρ i ^ (1 / 3 : ℝ) * a.scatteringLength
  let r (i : ℕ) := a.canonicalDilation (densityDilationScale (hρ i))
    (canonicalKineticDilationAmplitude (densityDilationScale (hρ i)))
  have huLim : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, Function.comp_apply, zero_mul] using h.mul_const a.scatteringLength
  have hMuLim : Tendsto (fun i ↦ 108 / rescaledKineticCoefficient * u i) atTop (𝓝 0) := by
    simpa only [mul_zero] using huLim.const_mul (108 / rescaledKineticCoefficient)
  unfold EventuallyWarmRoundedWitnesses at hRetained ⊢
  filter_upwards [hRetained] with nominal hNominal
  filter_upwards [hNominal, hNative, hPeriod.eventually_lt_const (half_pos hArm),
    huLim.eventually_lt_const hu₀, hMuLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
    with i hi hβi hPeriodi huSmall hμ
  have hv : (Interaction.bounded a).densityDilation (hρ i) = .bounded (r i) := rfl
  have hScatter : (r i).scatteringLength = u i := by
    have h := Interaction.scatteringLength_densityDilation (.bounded a) (hρ i)
    rw [hv] at h
    exact h
  have hRange' : (r i).range ≤ (r i).scatteringLength * R₀ := by
    change confinementRange (.bounded (r i)) ≤ (Interaction.bounded (r i)).scatteringLength * R₀
    rw [← hv, confinementRange_densityDilation, Interaction.densityDilation,
      Interaction.scatteringLength_canonicalKineticDilation]
    have h := (div_le_iff₀ a.scatteringLength_pos).mp hRange
    have hScale := mul_le_mul_of_nonneg_left h (densityDilationScale (hρ i)).property.le
    simpa only [Interaction.scatteringLength, mul_assoc, mul_comm R₀ a.scatteringLength] using hScale
  have hK : densityDilationHealingLength (.bounded a) (hρ i) = (Real.sqrt ((r i).scatteringLength))⁻¹ := by
    unfold densityDilationHealingLength
    rw [hv]
    rfl
  have hμ' : 108 / rescaledKineticCoefficient * ((Interaction.bounded a).densityDilation (hρ i)).scatteringLength ≤ 1 := by
    rw [hv]
    change 108 / rescaledKineticCoefficient * (r i).scatteringLength ≤ 1
    rw [hScatter]
    exact hμ.le
  have hSide : Tendsto (fun box ↦ ((scaledBox (hρ i) box).side).val) (thermodynamic (ρ i)) atTop :=
    (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  have hFinite := hLong (r i) (densityDilationTemperature (hρ i) (T i)) (hScatter.symm ▸ huSmall.le) hRange' hβi (by rw [hv] at hPeriodi; exact hPeriodi.le)
    (fun box ↦ (scaledBox (hρ i) box).side) hSide
  filter_upwards [hi, hFinite] with box hBox hFinite
  intro b v T' K μ mesh m fineWidth n N V hV hValid
  let S := subperiodWitnessSites V hValid
  have hData := hBox mesh V hV hValid
  change WarmRoundedBoundedRetainedInput _ _ _ _ _ _ _ _ _ b v T' K μ S at hData
  change WarmRoundedQuarterLongSupply gain arm quota b v T' μ S
  have hv' : v = .bounded (r i) := hv
  rw [hv']
  refine hFinite b rfl S hμ' ?_
  have hK' : K = (Real.sqrt ((r i).scatteringLength))⁻¹ := hK
  simpa only [hv', hK', WarmRoundedBoundedRetainedInput] using hData

/-- The many-period proposal on a fixed positive reduced-temperature sequence. -/
theorem exists_eventually_warmSelectedBoundedLongSupply_parameters
    (a : BoundedRepulsion) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ δ A D clearance R₀ : ℝ}
    (hζ : ζ < 1) (hδ : 0 < δ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hClearance : 0 < clearance)
    (hR₀ : 0 ≤ R₀) (hRange : confinementRange (.bounded a) / a.scatteringLength ≤ R₀) (hRA : R₀ ≤ A) (M : ℕ) :
    ∃ gain arm quota : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧ D ^ 2 * arm ≤ 64 * Real.pi ∧ 0 < quota ∧
      (EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
        (WarmRoundedBoundedRetainedInput (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M) →
        EventuallyWarmRoundedWitnesses coarseFactor (.bounded a) ρ T hρ base ζ
          (fun b v τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b v τ μ S)) := by
  let β := (idealTemperature 1 * θ)⁻¹
  let β₀ := min 1 (β / 2)
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ₀ : 0 < β₀ := lt_min one_pos (half_pos hβ)
  obtain ⟨hNative, hScaled⟩ := tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm
  have hScaled' : Tendsto (fun i ↦ scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i)))
      atTop (𝓝 ((4 * Real.pi) / (idealTemperature 1 * θ))) := by
    refine hScaled.congr fun i ↦ ?_
    rw [scaledInverseTemperature_eq_reducedTemperature (hρ i) (T i), sparseProbeWarm_scaledInverseTemperature_one,
      densityDilationTemperature_eq_reducedTemperature, div_eq_mul_inv]
  have hu : Tendsto (fun i ↦ ((Interaction.bounded a).densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const (Interaction.bounded a).scatteringLength
  exact exists_eventually_warmSelectedBoundedLongSupply_parameters_of_periodLimit a ρ T hρ hρ₀ hβ₀ (min_le_left _ _)
    ((hNative.eventually_const_lt ((min_le_right _ _).trans_lt (half_lt_self hβ))).mono fun _ h ↦ h.le)
    (by simpa only [zero_mul] using hu.mul hScaled') hCoarseFactor hBase hζ hδ hA hD hClearance hR₀ hRange hRA M


end
end BoseEinstein
