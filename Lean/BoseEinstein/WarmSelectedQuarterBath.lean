import BoseEinstein.WarmSelectedQuarterPressureReadout
import BoseEinstein.WarmQuarterUniformOccupancy

/-! The ordered selected-quarter bath and pressure endpoint. -/
namespace BoseEinstein

open Classical Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped ENNReal Topology
open private warmQuarter_nativeFineCap from BoseEinstein.WarmQuarterOrderedPhysicalBath
open private exists_warmQuarterUniformCoarseOccupancy_densityDilation_of_nativeAuxiliary from BoseEinstein.WarmQuarterUniformOccupancy

noncomputable section

set_option maxHeartbeats 1500000 in
/-- The rounded witness geometry supplies the separated reference layout
and weighted field budget from the ordered physical coarse occupancy. -/
theorem exists_eventually_warmSelectedQuarterCoarseBathInputs_of_occupancy
    {coarseFactor : ℕ} (hCoarseFactor : 0 < coarseFactor) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ gain mass : ℝ} (hζ : ζ ≤ 1) (hGain : 0 ≤ gain)
    (hOccupancy : EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass)) :
    ∃ energy : ℝ, 0 ≤ energy ∧ EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (WarmRoundedQuarterCoarseBathInputs gain mass energy (4 * ((coarseFactor * base : ℕ) : ℝ) + 1)) := by
  let β := (idealTemperature 1 * θ)⁻¹
  let β₀ := β / 2
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ₀ : 0 < β₀ := half_pos hβ
  let energy := gain * 2 * (((coarseFactor * base : ℕ) : ℝ) ^ 3 * 216) / 64 + β₀⁻¹
  have hEnergy : 0 ≤ energy := by dsimp only [energy]; positivity
  refine ⟨energy, hEnergy, ?_⟩
  obtain ⟨hNative, _⟩ := tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  unfold EventuallyWarmRoundedWitnesses at hOccupancy ⊢
  filter_upwards [hOccupancy] with nominal hNominal
  filter_upwards [hNominal, hNative.eventually_const_lt (half_lt_self hβ),
    hHealing.eventually_ge_atTop (1 : ℝ), hHealing.eventually_ge_atTop ((base : ℝ) * nominal)]
    with i hiOccupancy hiβ hiHealing hiScale
  have hDensity := ((tendsto_density_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_lt_const
    (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [hiOccupancy, hDensity] with box hbOccupancy hbDensity
  intro b w τ K μ mesh m r n N V hV hValid
  have hMesh : m = n * N := by
    change base ^ (mesh.fineLevel + mesh.coarseLevel) = base ^ mesh.coarseLevel * base ^ mesh.fineLevel
    rw [Nat.add_comm, pow_add]
  have hH := RoundedCondensateMesh.selectedWarmCoarseWidth b.side hBase mesh
  have hCoarseFactor' : (1 : ℝ) ≤ (coarseFactor : ℝ) := by exact_mod_cast hCoarseFactor
  have hHlo : 4 * K ≤ torusMeshWidth b.side n := by
    have h := mul_le_mul_of_nonneg_right hCoarseFactor' (show 0 ≤ 4 * K by linarith only [hiHealing])
    exact (by linarith only [h] : 4 * K ≤ 4 * (coarseFactor : ℝ) * K).trans hH.1
  have hHhi : torusMeshWidth b.side n ≤ ((coarseFactor * base : ℕ) : ℝ) * (4 * K) :=
    hH.2.le.trans_eq (by ring)
  have hFine : torusMeshWidth b.side m ≤ K := by
    change torusMeshWidth b.side mesh.siteCount ≤ K
    rw [mesh.torusMeshWidth_siteCount hBase]
    exact mesh.fineSide_mem.2.le.trans hiScale
  exact warmQuarterCoarseBathInputs_of_balanced b w τ hMesh (pow_pos hBase _) (pow_pos hBase _)
    (Nat.mul_pos hCoarseFactor hBase)
    hiHealing hGain hβ₀ hiβ.le hζ (show b.density ≤ 2 from hbDensity.le)
    hHlo hHhi hFine
    V hV hValid (hbOccupancy mesh V hV hValid)

set_option maxHeartbeats 2800000 in
/-- The exact tilted thermal bath contact costs at most a fixed constant times
the scattering length for every short cycle below a fixed cutoff. -/
theorem exists_eventually_warmSelectedQuarterLinearBath_of_coarse
    (coarseFactor : ℕ) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) (ζ : ℝ) {gain mass energy reach : ℝ}
    (hGain : 0 ≤ gain) (hMass : 0 ≤ mass) (hEnergy : 0 ≤ energy)
    (hCoarse : EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (WarmRoundedQuarterCoarseBathInputs gain mass energy reach)) (P : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedQuarterWeightedBathBudget gain
        (A * w.scatteringLength) P b w τ μ S) := by
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let w (i : ℕ) := v.densityDilation (hρ i)
  let u (i : ℕ) := (w i).scatteringLength
  let K (i : ℕ) := densityDilationHealingLength v (hρ i)
  let M := 108 / rescaledKineticCoefficient
  let R := confinementRange v / v.scatteringLength
  let β := (idealTemperature 1 * θ)⁻¹
  let β₀ := β / 2
  let βMax := 2 * β
  have hM : 0 ≤ M := div_nonneg (by norm_num) rescaledKineticCoefficient_pos.le
  have hR : 0 ≤ R := div_nonneg (confinementRange_pos v).le v.scatteringLength_pos.le
  have hβ : 0 < β := inv_pos.mpr (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβ₀ : 0 < β₀ := half_pos hβ
  have hβMax : 0 ≤ βMax := by positivity
  obtain ⟨hNative, _⟩ := tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm
  have hLo : ∀ᶠ i in atTop, β₀ ≤ (τ i).val⁻¹ :=
    (hNative.eventually_const_lt (half_lt_self hβ)).mono fun _ h ↦ h.le
  have hHi : ∀ᶠ i in atTop, (τ i).val⁻¹ ≤ βMax :=
    (hNative.eventually_lt_const (show β < βMax by dsimp only [βMax]; linarith only [hβ])).mono fun _ h ↦ h.le
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [u, w, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  have huSmall : ∀ᶠ i in atTop, u i ≤ 1 ∧ u i ^ 2 ≤ β₀ / 8 := by
    have hSq := hu.pow 2
    rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hSq
    filter_upwards [hu.eventually_lt_const zero_lt_one, hSq.eventually_lt_const (by positivity : 0 < β₀ / 8)]
      with i h₁ h₂
    exact ⟨h₁.le, h₂.le⟩
  have hRange (i : ℕ) : confinementRange (w i) ≤ u i * R := by
    change confinementRange (v.densityDilation (hρ i)) ≤
      (v.densityDilation (hρ i)).scatteringLength * (confinementRange v / v.scatteringLength)
    rw [confinementRange_densityDilation, Interaction.densityDilation,
      Interaction.scatteringLength_canonicalKineticDilation]
    field_simp [v.scatteringLength_pos.ne']
    exact le_rfl
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  obtain ⟨A, hA, hCap⟩ := exists_warmQuarter_commonTranslateWideCap M reach hβ₀ hMass hEnergy
  obtain ⟨C, hC, hLoss⟩ := exists_warmQuarterThermalWeightedBathLoss_le hβ₀ hM hR hA
  refine ⟨C * ((P : ℝ) * βMax), by positivity, ?_⟩
  unfold EventuallyWarmRoundedWitnesses at hCoarse ⊢
  filter_upwards [hCoarse] with nominal hNominal
  filter_upwards [hNominal, hLo, hHi, huSmall, hHealing.eventually_ge_atTop (1 : ℝ),
    hHealing.eventually_ge_atTop (Real.sqrt βMax), hPart, hFree]
    with i hiCoarse hiLo hiHi hiSmall hiHealing hiβHealing hiPart hiFree
  have hSide := (tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))
  filter_upwards [hiCoarse, hiPart, hiFree,
    hSide.eventually_gt_atTop (4 * K i), hSide.eventually_ge_atTop (Real.sqrt (2 * β₀))]
    with box hbCoarse hbPart hbFree hbSide hbThermo
  intro b w' τ' K' μ mesh m r n L V hV hValid
  let S := subperiodWitnessSites V hValid
  have hm : 0 < m := mesh.siteCount_pos hBase
  have hu' : 0 < w'.scatteringLength := w'.scatteringLength_pos
  have huK : w'.scatteringLength * K' ^ 2 = 1 := by
    change w'.scatteringLength * (Real.sqrt w'.scatteringLength)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu'.le, mul_inv_cancel₀ hu'.ne']
  have hμ : 0 ≤ μ := mul_nonneg hM hu'.le
  have hμK : μ * K' ^ 2 ≤ M := by
    change (M * w'.scatteringLength) * K' ^ 2 ≤ M
    rw [mul_assoc, huK, mul_one]
  have hμSmall : μ ≤ M := by
    change M * u i ≤ M
    exact mul_le_of_le_one_right hM hiSmall.1
  have hZ : 0 < interactionPartitionFunction b w' τ' := by
    simpa using (hbPart 0 (Nat.zero_le _)).1
  have hSupp (j : Fin (b.particles + 1)) :
      canonicalFreeEnergy b w' τ' - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) w' τ' := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have hβK : τ'.val⁻¹ ≤ K' ^ 2 := hiHi.trans
    (by simpa only [Real.sq_sqrt hβMax] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hiβHealing 2)
  have hSideβ : 2 * β₀ ≤ b.side.val ^ 2 := by
    have hWidthβ : Real.sqrt (2 * β₀) ≤ b.side.val := hbThermo
    simpa only [Real.sq_sqrt (show 0 ≤ 2 * β₀ by positivity)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hWidthβ 2
  have hMicro : 4 * w'.scatteringLength ^ 2 ≤ τ'.val⁻¹ / 2 := by
    change 4 * u i ^ 2 ≤ (τ i).val⁻¹ / 2
    linarith only [hiSmall.2, hiLo]
  have hMicro' : w'.scatteringLength ^ 2 ≤ β₀ / 4 := by
    change u i ^ 2 ≤ β₀ / 4
    linarith only [hiSmall.2, hβ₀]
  obtain ⟨grid, refs, fiber, hGrid, hWidth, hWidth', reference, e, hSep, hNear, hCost, hCoarse'⟩ :=
    hbCoarse mesh V hV hValid
  let : NeZero grid := ⟨hGrid.ne'⟩
  have hCost' : gain * b.density * (S.card : ℝ) * r / 64 + τ'.val * Real.exp (-1) ≤
      energy * (Fintype.card (Fin refs) : ℝ) * K' := by simpa only [Fintype.card_fin] using hCost
  have hCoarseCap := hCap b w' τ' hZ hm S hiHealing hiLo hβK hbSide hWidth hWidth'
    hu' huK hGain hμ hμK hSupp reference hSep hCost' hCoarse'
  have hFine := WarmQuarterWideDensityCaps.of_balancedRefinement b w' τ' S reference
    (fun i : S ↦ torusMeshCenter b.side i.val) e hNear
    (by linarith : reach * K' - r / 4 + r / 4 ≤ reach * K') hCoarseCap
  intro j _ k hk _
  have h := hLoss b w' τ' hZ hm S hGain hμSmall hiLo hSideβ hu' hMicro hMicro' (hRange i)
    (le_refl (r / 4)) (warmQuarter_nativeFineCap b w' τ' hZ S hFine) j k
  have hCast : ((k + 1 : ℕ) : ℝ) ≤ P := by exact_mod_cast Nat.succ_le_of_lt hk
  have hDuration : ((k + 1 : ℕ) : ℝ) * τ'.val⁻¹ ≤ (P : ℝ) * βMax :=
    mul_le_mul hCast hiHi (inv_nonneg.mpr τ'.property.le) (Nat.cast_nonneg _)
  have hFraction : 0 ≤ (S.card : ℝ) * (r / 4) ^ 3 / b.volume := by
    have hr : 0 ≤ r := div_nonneg b.side.property.le (Nat.cast_nonneg _)
    positivity [b.volume_pos]
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hFraction))
  simpa only [mul_assoc, mul_comm w'.scatteringLength, mul_left_comm w'.scatteringLength] using
    mul_le_mul_of_nonneg_left hDuration (mul_nonneg hC hu'.le)

/-- The physical pressure deficit and long occupation lower tail share the
same gain, arm, and retained quota throughout all three warm limits. -/
theorem exists_eventually_warmSelectedQuarterPressureAndLongOccupationTail_of_occupancyAndRetained
    {coarseFactor : ℕ} (hCoarseFactor : 0 < coarseFactor) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hBase : 0 < base) {ζ gain arm quota mass : ℝ} (hζ : ζ < 1)
    (hGain : 0 < gain) (hArm : 0 < arm) (hArmHi : arm ≤ 2) (hQuota : 0 < quota) (hMass : 0 ≤ mass)
    (hOccupancy : EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass))
    (hRetained : EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (fun b w τ _ μ _ S ↦ WarmRoundedQuarterLongSupply gain arm quota b w τ μ S)) :
    ∃ rate > 0, EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ
      (fun b w τ _ _ _ S ↦
        WarmRoundedQuarterNegativePressure gain (θ ^ (3 / 2 : ℝ)) (quota / 2) b w τ S ∧
        WarmRoundedQuarterLongOccupationTail arm (quota / 2) rate b w τ S) := by
  obtain ⟨energy, hEnergy, hCoarse⟩ :=
    exists_eventually_warmSelectedQuarterCoarseBathInputs_of_occupancy hCoarseFactor v ρ T hρ hρ₀ hθ hWarm
      hBase hζ.le hGain.le hOccupancy
  have hPressure := eventually_warmSelectedQuarterNegativePressure_of_retainedAndThermalBath
    coarseFactor v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase ζ hGain hArm hQuota hRetained (fun P tolerance hTolerance ↦ by
      obtain ⟨C, _, hLinear⟩ := exists_eventually_warmSelectedQuarterLinearBath_of_coarse coarseFactor v ρ T hρ hρ₀
        hθ hθ₁ hWarm hBase ζ hGain.le hMass hEnergy hCoarse P
      exact eventually_warmSelectedQuarterWeightedBathBudget_of_linear coarseFactor v ρ T hρ hρ₀ base ζ gain P hTolerance
        (C := C) hLinear)
  obtain ⟨rate, hRate, hTail⟩ := exists_eventually_warmSelectedQuarterLongOccupationTail_of_pressure
    coarseFactor v ρ T hρ hρ₀ hθ hθ₁ hWarm hBase hζ hGain hArm hArmHi (half_pos hQuota) hPressure
  refine ⟨rate, hRate, ?_⟩
  unfold EventuallyWarmRoundedWitnesses at hPressure hTail ⊢
  filter_upwards [hPressure, hTail] with nominal hnPressure hnTail
  filter_upwards [hnPressure, hnTail] with i hiPressure hiTail
  filter_upwards [hiPressure, hiTail] with box hbPressure hbTail
  intro b w τ K mesh m r n L V hV hValid
  exact ⟨hbPressure mesh V hV hValid, hbTail mesh V hV hValid⟩

set_option maxHeartbeats 1800000 in
/-- The microscopic cutoff and coarse mass can be fixed before the quarter
gain, uniformly for all nonnegative gains in the native warm limits. -/
theorem exists_eventually_warmSelectedQuarterUniformCoarseOccupancy_of_nativeAuxiliary_of_reducedTemperatureLimit
    (coarseFactor : ℕ) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (base : ℕ) (ζ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ l₀ mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 ≤ mass ∧
      ∀ gain : ℝ, 0 ≤ gain →
        EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ (WarmRoundedQuarterNativeAuxiliary D l₀ gain) →
          EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) := by
  let β₀ := (idealTemperature 1)⁻¹ / rescaledKineticCoefficient
  have hβ₀ : 0 < β₀ := div_pos (inv_pos.mpr (idealTemperature_pos one_pos)) rescaledKineticCoefficient_pos
  obtain ⟨l₀, u₀, mass, hl₀, hl₁, hu₀, hMass, hCount⟩ :=
    exists_warmQuarterUniformCoarseOccupancy_densityDilation_of_nativeAuxiliary v hD hβ₀
  refine ⟨l₀, mass, hl₀, hl₁, hMass, ?_⟩
  intro gain hGain hAux
  have hNative := eventually_nativeInverseTemperature_ge_of_reducedTemperature_lt_one ρ T hρ hθ₁ hWarm
  have hHealing := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ hθ₁ hWarm
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ hθ₁ hWarm
  have hu : Tendsto (fun i ↦ (v.densityDilation (hρ i)).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  unfold EventuallyWarmRoundedWitnesses at hAux ⊢
  filter_upwards [hAux] with nominal hNominal
  filter_upwards [hNominal, hNative,
    hHealing.eventually_ge_atTop (1 : ℝ), hu.eventually_lt_const hu₀, hPart, hFree]
    with i hiAux hiβ hiHealing hiSmall hiPart hiFree
  filter_upwards [hiAux, hiPart, hiFree] with box hbAux hbPart hbFree
  intro b w τ K μ mesh m r n L V hV hValid
  have hZ : 0 < interactionPartitionFunction b w τ := (hbPart 0 (Nat.zero_le _)).2.1
  have hSupport (j : Fin (b.particles + 1)) :
      canonicalFreeEnergy b w τ - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) w τ := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have huK : w.scatteringLength * K ^ 2 = 1 := by
    have hu' := w.scatteringLength_pos
    change w.scatteringLength * (Real.sqrt w.scatteringLength)⁻¹ ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt hu'.le, mul_inv_cancel₀ hu'.ne']
  exact hCount gain hGain (hρ i) b τ hiSmall.le hiHealing
    (div_le_div_of_nonneg_right hiβ rescaledKineticCoefficient_pos.le) huK hZ hSupport
    (subperiodWitnessSites V hValid) (hbAux mesh V hV hValid)

/-- Specialization to positive limiting reduced temperature. -/
theorem exists_eventually_warmSelectedQuarterUniformCoarseOccupancy_of_nativeAuxiliary
    (coarseFactor : ℕ) (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (base : ℕ) (ζ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ l₀ mass : ℝ, 0 < l₀ ∧ l₀ < 1 ∧ 0 ≤ mass ∧
      ∀ gain : ℝ, 0 ≤ gain →
        EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ (WarmRoundedQuarterNativeAuxiliary D l₀ gain) →
          EventuallyWarmRoundedWitnesses coarseFactor v ρ T hρ base ζ (WarmRoundedQuarterCoarseOccupancy gain mass) :=
  exists_eventually_warmSelectedQuarterUniformCoarseOccupancy_of_nativeAuxiliary_of_reducedTemperatureLimit coarseFactor v ρ T hρ hρ₀ hθ.le hθ₁ hWarm base ζ hD

end
end BoseEinstein
