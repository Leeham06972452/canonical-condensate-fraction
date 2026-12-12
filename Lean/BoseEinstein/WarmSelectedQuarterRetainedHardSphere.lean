import BoseEinstein.WarmSelectedQuarterReferenceCaps
import BoseEinstein.WarmSelectedQuarterRelativeOccupancy
import BoseEinstein.WarmHardSphereLongSupplyParameters

/-! The selected large layout retains the original hard-sphere quarter-field law. -/
namespace BoseEinstein

open Filter Set MeasureTheory GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped Classical ENNReal Topology
open private hardSphere_densityDilation_eq_radius from BoseEinstein.CanonicalAnnularEnergyInputs

noncomputable section

/-- The physical retained lower mean in the maximizing sector on the
represented coarse cubes. The selected layout is the one used for the cap. -/
def WarmSelectedHardSphereRetainedLowerWithCap (A₀ W gain arm δ A D clearance : ℝ) (M : ℕ)
    (full : Box) (v : Interaction) (T : Temperature) (K μ : ℝ)
    {m : ℕ} (S : Finset (Child m)) : Prop :=
  match v with
  | .bounded _ => False
  | .hardSphere a =>
    ∀ {n fiber : ℕ} (C : Finset (Child n)) (sites : C × Fin fiber ↪ Child m), C.Nonempty →
      let H := torusMeshWidth full.side n
      4 * K ≤ H → A₀ * K ≤ H → H ≤ W * K → Finset.univ.map sites = S →
      (∀ i q, torusTrimmedMeshCell full.side (sites (i, q)) (3 / 8) ⊆ torusMeshCell full.side i.val) →
      (Pairwise fun i j : C ↦ 30 * H ≤
        torusDistance full.side (torusMeshCenter full.side i.val) (torusMeshCenter full.side j.val)) →
      SparseProbeQuarterWideDensityCaps full a T S gain μ (6 * H)
        (fun i : C ↦ torusMeshCenter full.side i.val) A →
      ∃ (previous : ℕ) (hj : previous + 1 ≤ full.particles),
        let w := sparseProbeQuarterField full.side S gain
        let j : Fin (full.particles + 1) := ⟨previous + 1, Nat.lt_succ_of_le hj⟩
        let b := full.withParticles j
        let η := canonicalStaticFieldTiltedLaw b (.hardSphere a) T w (-1)
        let k := sparseWholePeriodArmIndex a.val (scaledInverseTemperature 1 T) arm
        let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
        let origin (i : C) := sparseProbeWarmCoarseOrigin full.side i.val
        staticFieldMaxSectorRatio full (.hardSphere a) T w (-1) μ =
            staticFieldSectorRatio full (.hardSphere a) T w (-1) μ j ∧
        ENNReal.ofReal (δ / 6 * (C.card : ℝ) * H ^ 3) ≤ ∑ i : C,
          ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots b C origin k H (D * Real.sqrt l) clearance M i p.1 p.2.1).card ∂η

/-- The actual separated coarse cap and physical retained lower bound assemble
the native hard-sphere replant input at the same rounded witness and clock. -/
theorem exists_eventually_warmSelectedHardSphereRetainedData_of_occupancyAndLowerWithCap_of_periodBound
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (hPeriod : ∀ᶠ i in atTop,
      (densityDilationTemperature (hρ i) (T i)).val⁻¹ ≤ densityDilationHealingLength (.hardSphere a) (hρ i) ^ 2)
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ mass : ℝ} (hζ : ζ ≤ 1) (hMass : 0 ≤ mass) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ gain arm δ D clearance : ℝ, ∀ M : ℕ, 0 ≤ gain → gain ≤ 1 →
      EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) →
      EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
        (WarmSelectedHardSphereRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm δ A D clearance M) →
      EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
        (WarmRoundedHardSphereRetainedInput (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M) := by
  obtain ⟨A, hA, hCap⟩ := exists_eventually_warmSelectedQuarterBalancedReferenceCaps_of_occupancy_of_periodBound hCoarseFactor
    (.hardSphere a) ρ T hρ hρ₀ hθ hθ₁ hWarm hPeriod hBase hζ hMass
  refine ⟨A, hA, ?_⟩
  intro gain arm δ D clearance M hGain hGain₁ hOcc hLower
  have hWide := hCap gain hGain hGain₁ hOcc
  have hK := tendsto_densityDilationHealingLength (.hardSphere a) ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le (.hardSphere a) ρ T hρ hρ₀ hθ hθ₁ hWarm
  unfold EventuallyWarmRoundedWitnesses at hLower ⊢
  filter_upwards [hWide, hLower] with nominal hnWide hnLower
  filter_upwards [hnWide, hnLower, hPart, hK.eventually_ge_atTop ((base : ℝ) * nominal)]
    with i hiWide hiLower hiPart hiScale
  filter_upwards [hiWide, hiLower, hiPart] with box hbWide hbLower hbPart
  intro b w τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  let a' : SideLength := ⟨w.scatteringLength, w.scatteringLength_pos⟩
  have hw : w = .hardSphere a' := rfl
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
  have hZ : 0 < interactionPartitionFunction b (.hardSphere a') τ :=
    (hbPart 0 (Nat.zero_le _)).2.1
  obtain ⟨C, hC, fiber, sites, hSites, hHome, hSep, hWide⟩ := hbWide mesh V hV hValid
  have hPhysicalWide : SparseProbeQuarterWideDensityCaps b a' τ S gain μ (6 * torusMeshWidth b.side n)
      (fun i : C ↦ torusMeshCenter b.side i.val) A := hWide
  have hLower' : WarmSelectedHardSphereRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm δ A D clearance M
      b w τ K μ S := hbLower mesh V hV hValid
  have hLowerHard : WarmSelectedHardSphereRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm δ A D clearance M
      b (.hardSphere a') τ K μ S := hw ▸ hLower'
  change Nonempty (WarmRoundedHardSphereRetainedData (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M
    b a' τ K μ S)
  obtain ⟨previous, hPrevious, hActive, hRetained⟩ :=
    hLowerHard C sites hC hHlo hH.1 hHhi hSites hHome hSep hPhysicalWide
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
    partition_pos := hZ
    previous := previous
    sector_le := hPrevious
    active := hActive
    wide := hPhysicalWide
    lower := hRetained
  }⟩

/-- Specialization to positive limiting reduced temperature. -/
theorem exists_eventually_warmSelectedHardSphereRetainedData_of_occupancyAndLowerWithCap
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ mass : ℝ} (hζ : ζ ≤ 1) (hMass : 0 ≤ mass) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ gain arm δ D clearance : ℝ, ∀ M : ℕ, 0 ≤ gain → gain ≤ 1 →
      EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) →
      EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
        (WarmSelectedHardSphereRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm δ A D clearance M) →
      EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
        (WarmRoundedHardSphereRetainedInput (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M) :=
  exists_eventually_warmSelectedHardSphereRetainedData_of_occupancyAndLowerWithCap_of_periodBound a ρ T hρ hρ₀ hθ.le hθ₁ hWarm
    (eventually_nativeInverseTemperature_le_healingLength_sq (.hardSphere a) ρ T hρ hρ₀ hθ hWarm)
    hCoarseFactor hBase hζ hMass


set_option maxHeartbeats 3900000 in
/-- Choose the Gaussian cutoff before the arm, then use the native
thermal and fugacity estimates on each maximizing sector. -/
theorem exists_eventually_warmSelectedHardSphereRetainedLowerWithCap_of_coarseOccupancy_of_periodBound
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (hPeriod : Tendsto (fun i ↦ ((Interaction.hardSphere a).densityDilation (hρ i)).scatteringLength *
      scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i))) atTop (𝓝 0))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {gain arm clearance : ℝ} (M : ℕ), 0 ≤ gain → 0 < arm → arm ≤ 2 → D ^ 2 * arm ≤ 64 * Real.pi →
    EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
      (WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) →
    EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
      (WarmSelectedHardSphereRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm δ A D clearance M) := by
  obtain ⟨D, hD, hLower⟩ := exists_sparseProbeWarmHardSphere_relativeSupply_of_nativeOccupancy (B := 432) hA hδ
  refine ⟨D, hD, ?_⟩
  intro gain arm clearance M hGain hArm hArmHi hRange hOcc
  have hK := tendsto_densityDilationHealingLength (.hardSphere a) ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le (.hardSphere a) ρ T hρ hρ₀ hθ hθ₁ hWarm
  have hNative := eventually_nativeInverseTemperature_ge_of_reducedTemperature_lt_one ρ T hρ hθ₁ hWarm
  have hβ₀ : 0 < 4 * Real.pi * (idealTemperature 1)⁻¹ := by positivity [idealTemperature_pos one_pos]
  have hScaled : ∀ᶠ i in atTop,
      4 * Real.pi * (idealTemperature 1)⁻¹ ≤
        scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i)) := by
    filter_upwards [hNative] with i hβ
    rw [sparseProbeWarm_scaledInverseTemperature_one]
    exact mul_le_mul_of_nonneg_left hβ (by positivity)
  have hShort := eventually_warmRoundedQuarterNativeShortReturn_and_fugacity_of_periodLimit (.hardSphere a) ρ T hρ
    hβ₀ hWarm hScaled hPeriod hArm hArmHi (show 0 < δ / 12 by positivity)
  let W := 4 * ((coarseFactor * base : ℕ) : ℝ)
  have hW : 0 < W := mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.mul_pos hCoarseFactor hBase))
  unfold EventuallyWarmRoundedWitnesses at hOcc ⊢
  filter_upwards [hOcc] with nominal hNominal
  filter_upwards [hNominal, hPart, hShort, hK.eventually_ge_atTop (64 * Real.pi * W / arm)]
    with i hi hiPart hiShort hKLarge
  filter_upwards [hi, hiPart, hiShort] with box hb hbPart hbShort
  intro b v τ K μ mesh m r n N V hV hValid
  let S := subperiodWitnessSites V hValid
  let a' : SideLength := ⟨v.scatteringLength, v.scatteringLength_pos⟩
  have hv : v = .hardSphere a' := rfl
  have hBudget : WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ)) W gain δ (θ ^ (3 / 2 : ℝ)) clearance M b v τ K μ S :=
    hb mesh V hV hValid
  change WarmSelectedHardSphereRetainedLowerWithCap (4 * (coarseFactor : ℝ)) W gain arm δ A D clearance M b v τ K μ S
  rw [hv] at hBudget ⊢
  intro n' fiber C sites hC H hHlo hSelected hHhi hSites hHome hSep hWide
  obtain ⟨previous, hj, fine, hf, hClear, hActive, hCoarse, hOcc⟩ :=
    hBudget C sites hC hHlo hSelected hHhi hSites hHome hSep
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

/-- Specialization to positive limiting reduced temperature. -/
theorem exists_eventually_warmSelectedHardSphereRetainedLowerWithCap_of_coarseOccupancy
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ {gain arm clearance : ℝ} (M : ℕ), 0 ≤ gain → 0 < arm → arm ≤ 2 → D ^ 2 * arm ≤ 64 * Real.pi →
    EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
      (WarmSelectedQuarterCoarseFillAndOccupancy (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain δ (θ ^ (3 / 2 : ℝ)) clearance M) →
    EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
      (WarmSelectedHardSphereRetainedLowerWithCap (4 * (coarseFactor : ℝ)) (4 * ((coarseFactor * base : ℕ) : ℝ)) gain arm δ A D clearance M) :=
  exists_eventually_warmSelectedHardSphereRetainedLowerWithCap_of_coarseOccupancy_of_periodBound a ρ T hρ hρ₀ hθ.le hθ₁ hWarm
    (tendsto_scatteringLength_mul_scaledInverseTemperature_of_positive_reducedTemperature
      (.hardSphere a) ρ T hρ hρ₀ hθ hWarm)
    hCoarseFactor hBase hδ hA


/-- The physical relative retained mean and native weighted density cap
supply the original ordered warm long quota with a fixed positive gain. -/
theorem exists_eventually_warmSelectedHardSphereLongSupply_parameters_of_periodLimit
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1)
    (hNative : ∀ᶠ i in atTop, β₀ ≤ (densityDilationTemperature (hρ i) (T i)).val⁻¹)
    (hPeriod : Tendsto (fun i ↦ ((Interaction.hardSphere a).densityDilation (hρ i)).scatteringLength *
      scaledInverseTemperature 1 (densityDilationTemperature (hρ i) (T i))) atTop (𝓝 0))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ δ A D clearance : ℝ}
    (hζ : ζ < 1) (hδ : 0 < δ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hClearance : 0 < clearance) (M : ℕ) :
    ∃ gain arm quota : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧ D ^ 2 * arm ≤ 64 * Real.pi ∧ 0 < quota ∧
      (EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
        (WarmRoundedHardSphereRetainedInput (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M) →
        EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
          (fun b v τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b v τ μ S)) := by
  have hW : 0 < 4 * ((coarseFactor * base : ℕ) : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.mul_pos hCoarseFactor hBase))
  obtain ⟨gain, arm, quota, u₀, hGain, hGainHi, hArm, hArmHi, hRange, hQuota, hu₀, hLong⟩ :=
    exists_warmRoundedHardSphereLongSupply_of_retainedData_of_smallPeriod hW hζ hδ hA hD hClearance (by norm_num : (0 : ℝ) ≤ 1)
      hβ₀ hβ₀₁ M
  refine ⟨gain, arm, quota, hGain, hGainHi, hArm, hArmHi, hRange, hQuota, ?_⟩
  intro hRetained
  let u (i : ℕ) := ρ i ^ (1 / 3 : ℝ) * a.val
  have hu (i : ℕ) : 0 < u i := mul_pos (Real.rpow_pos_of_pos (hρ i) _) a.property
  let r (i : ℕ) : SideLength := ⟨u i, hu i⟩
  have huLim : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, Function.comp_apply, zero_mul] using h.mul_const a.val
  have hMuLim : Tendsto (fun i ↦ 108 / rescaledKineticCoefficient * u i) atTop (𝓝 0) := by
    simpa only [mul_zero] using huLim.const_mul (108 / rescaledKineticCoefficient)
  unfold EventuallyWarmRoundedWitnesses at hRetained ⊢
  filter_upwards [hRetained] with nominal hNominal
  filter_upwards [hNominal, hNative, hPeriod.eventually_lt_const (half_pos hArm),
    huLim.eventually_lt_const hu₀, hMuLim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
    with i hi hβi hPeriodi huSmall hμ
  have hv : (Interaction.hardSphere a).densityDilation (hρ i) = .hardSphere (r i) :=
    hardSphere_densityDilation_eq_radius a (hρ i) (hu i) rfl
  have hK : densityDilationHealingLength (.hardSphere a) (hρ i) = (Real.sqrt ((r i).val))⁻¹ := by
    unfold densityDilationHealingLength
    rw [hv]
    rfl
  have hμ' : 108 / rescaledKineticCoefficient * ((Interaction.hardSphere a).densityDilation (hρ i)).scatteringLength ≤ 1 := by
    rw [hv]
    exact hμ.le
  have hSide : Tendsto (fun box ↦ ((scaledBox (hρ i) box).side).val) (thermodynamic (ρ i)) atTop :=
    (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  have hFinite := hLong (r i) (densityDilationTemperature (hρ i) (T i)) huSmall.le hβi (by rw [hv] at hPeriodi; exact hPeriodi.le)
    (fun box ↦ (scaledBox (hρ i) box).side) hSide
  filter_upwards [hi, hFinite] with box hBox hFinite
  intro b v T' K μ mesh m fineWidth n N V hV hValid
  let S := subperiodWitnessSites V hValid
  have hData := hBox mesh V hV hValid
  change WarmRoundedHardSphereRetainedInput _ _ _ _ _ _ _ _ _ b v T' K μ S at hData
  change WarmRoundedQuarterLongSupply gain arm quota b v T' μ S
  have hv' : v = .hardSphere (r i) := hv
  rw [hv']
  refine hFinite b rfl S hμ' ?_
  have hK' : K = (Real.sqrt ((r i).val))⁻¹ := hK
  simpa only [hv', hK', WarmRoundedHardSphereRetainedInput] using hData

/-- The many-period proposal on a fixed positive reduced-temperature sequence. -/
theorem exists_eventually_warmSelectedHardSphereLongSupply_parameters
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {coarseFactor base : ℕ} (hCoarseFactor : 0 < coarseFactor) (hBase : 0 < base) {ζ δ A D clearance : ℝ}
    (hζ : ζ < 1) (hδ : 0 < δ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hClearance : 0 < clearance) (M : ℕ) :
    ∃ gain arm quota : ℝ, 0 < gain ∧ gain ≤ 1 ∧ 0 < arm ∧ arm ≤ 2 ∧ D ^ 2 * arm ≤ 64 * Real.pi ∧ 0 < quota ∧
      (EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
        (WarmRoundedHardSphereRetainedInput (4 * ((coarseFactor * base : ℕ) : ℝ)) ζ gain arm δ A D clearance M) →
        EventuallyWarmRoundedWitnesses coarseFactor (.hardSphere a) ρ T hρ base ζ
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
  have hu : Tendsto (fun i ↦ ((Interaction.hardSphere a).densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const (Interaction.hardSphere a).scatteringLength
  exact exists_eventually_warmSelectedHardSphereLongSupply_parameters_of_periodLimit a ρ T hρ hρ₀ hβ₀ (min_le_left _ _)
    ((hNative.eventually_const_lt ((min_le_right _ _).trans_lt (half_lt_self hβ))).mono fun _ h ↦ h.le)
    (by simpa only [zero_mul] using hu.mul hScaled') hCoarseFactor hBase hζ hδ hA hD hClearance M


end
end BoseEinstein
