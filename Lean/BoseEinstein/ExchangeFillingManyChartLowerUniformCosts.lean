import BoseEinstein.ExchangeFillingManyChartLowerScaledCosts

/-! Constants for the sharp lower exchange are uniform over all chart families and spectra. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private singleChart from BoseEinstein.ExchangeFillingManyChartUniformDerivatives
open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private gibbsInputCounts gibbsInputJets gibbsInputJets_bosonic gibbsInputJets_norm
  from BoseEinstein.ExchangeFillingManyChartLowerGibbsScreen
open private nativeGibbsLowerScreenCharge_le tsum_productWeights_twoCoordinates tsum_productWeights_oneCoordinate
  FockSpectralTrial.lintegral_fullSpectralPositionLaw_prod from BoseEinstein.ExchangeFillingManyChartLowerGibbsScreen
open private lowerKineticChargeAt_le_screen_add_rotationCollar from BoseEinstein.ExchangeFillingManyChartLowerGibbsAngularCollar

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "Ω" => GibbsProductIndex L M v input
local notation "κ" => rescaledKineticCoefficient

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1850000 in
private theorem tsum_nativeGibbsLowerScreenCharge_le_of_uniformConstant (D : ℝ) (hD : 0 < D)
    (hDPoint : ∀ (c : C) (z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M))
      {H K r : ℝ}, H ≤ L.val → H ≤ M.val → 0 < K → 0 < r → 6 * r < L.val → 6 * r < M.val →
      3 * r ≤ K / 8 → ENNReal.ofReal (exchangeFillingNativeCrossScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c)
        r (canonicalExchangeLowerScreen H K) z.1 z.2) ≤ ENNReal.ofReal (D / r ^ 2) * F.lowerScreenCollision H K r c z)
    {H K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 8)
    (hStats : ∀ c, (input (some c)).translationInvariantSpatialMeans)
    (A : C → ℝ) (_hA : ∀ c, 0 ≤ A c) (hDen : ∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A c) :
    (∑' x : Ω, ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s)) * F.nativeGibbsLowerScreenCharge v input H K r x) ≤
      ENNReal.ofReal ((108 * Real.pi * D) * r) * ∑ c, ENNReal.ofReal (A c) *
        ∫⁻ z, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K) z
          ∂(input none).exchangePositionMeasure := by
  let P := input none
  let Q (c : C) := input (some c)
  let g (c : C) := F.lowerScreenCollision H K r c
  let J (c : C) (i : P.FullSpectralIndex) (a : (Q c).FullSpectralIndex) :=
    ∫⁻ z, g c z ∂((P.fullSpectralPositionLaw i).prod ((Q c).fullSpectralPositionLaw a))
  let W (x : Ω) := ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s))
  let B := ENNReal.ofReal (D / r ^ 2)
  have hL (c : C) : H ≤ L.val := hF.1 c ▸ F.physicalFits c
  have hM (c : C) : H ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hPure (x : Ω) : F.nativeGibbsLowerScreenCharge v input H K r x ≤ ∑ c, B * J c (x none) (x (some c)) :=
    nativeGibbsLowerScreenCharge_le F v input D
      (fun c z ↦ hDPoint c z (hL c) (hM c) hK hr hrL hrM hSmall) hK hF hr hrL x
  have hMix (c : C) : (∑' x : Ω, W x * J c (x none) (x (some c))) =
      ∫⁻ z, g c z ∂(P.exchangePositionMeasure.prod (Q c).exchangePositionMeasure) := by
    rw [tsum_productWeights_twoCoordinates (fun s ↦ (input s).fullSpectralWeight)
      (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
      none (some c) (by simp) (J c)]
    exact (FockSpectralTrial.lintegral_fullSpectralPositionLaw_prod P (Q c) (g c)).symm
  calc
    _ ≤ ∑' x : Ω, W x * ∑ c, B * J c (x none) (x (some c)) :=
      ENNReal.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (hPure x) zero_le)
    _ = ∑ c, B * ∫⁻ z, g c z ∂(P.exchangePositionMeasure.prod (Q c).exchangePositionMeasure) := by
      simp only [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro c _
      simp_rw [show ∀ x : Ω, W x * (B * J c (x none) (x (some c))) =
        B * (W x * J c (x none) (x (some c))) from fun _ ↦ by ac_rfl]
      rw [ENNReal.tsum_mul_left, hMix c]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      have hCollision := F.lintegral_lowerScreenCollision_le_stationary (H := H) (K := K) P.exchangePositionMeasure c
        (Q c) (hStats c) hr (hDen c)
      let Z := ∫⁻ x, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K) x
        ∂P.exchangePositionMeasure
      calc
        _ ≤ B * ((ENNReal.ofReal (A c) * ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3)) * Z) :=
          mul_le_mul_of_nonneg_left hCollision zero_le
        _ = _ := by
          have hFactor : D / r ^ 2 * (4 * Real.pi * (3 * r) ^ 3) = (108 * Real.pi * D) * r := by field_simp; ring
          change ENNReal.ofReal (D / r ^ 2) * ((ENNReal.ofReal (A c) * ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3)) * Z) =
            ENNReal.ofReal ((108 * Real.pi * D) * r) * (ENNReal.ofReal (A c) * Z)
          rw [show ∀ d a f z : ℝ≥0∞, d * ((a * f) * z) = (d * f) * (a * z) from fun _ _ _ _ ↦ by ac_rfl,
            ← ENNReal.ofReal_mul (by positivity), hFactor]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
private theorem tsum_nativeGibbsLowerKineticCharge_le_of_uniformConstant (A : ℝ)
    (hRot : ∀ (c : C) (j : Fin 3) {α β : ℝ}, α < β →
      F.angle c = canonicalExchangeRotationAngle (F.H c) α β → ∀ x,
      F.angularWeight c j x ≤ ENNReal.ofReal ((A / (β - α)) ^ 2) * F.collarIndicator c α β x)
    {H K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val) :
    (∑' x : Ω, ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s)) * F.nativeGibbsLowerKineticCharge v input H K r x) ≤
      (∑' x : Ω, ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s)) * F.nativeGibbsLowerScreenCharge v input H K r x) +
      ENNReal.ofReal ((A / (2 * K)) ^ 2) *
        (3 * ∑ c, ∑ s, ∫⁻ z, localExchangePositionCount (F.lowerRotationRegions K c s) z ∂(input s).exchangePositionMeasure) := by
  let p (x : Ω) := ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s))
  let B := ENNReal.ofReal ((A / (2 * K)) ^ 2)
  let J (c : C) (s : Option C) (i : (input s).FullSpectralIndex) :=
    ∫⁻ z, localExchangePositionCount (F.lowerRotationRegions K c s) z ∂(input s).fullSpectralPositionLaw i
  have hPure (x : Ω) : F.nativeGibbsLowerKineticCharge v input H K r x ≤
      F.nativeGibbsLowerScreenCharge v input H K r x + B * (3 * ∑ c, ∑ s, J c s (x s)) := by
    let n := nativeGibbsTotalCount L M v input x
    let k := gibbsInputCounts v input x
    let E := nativeGibbsLabelEquiv n ⟨k, rfl⟩
    let u := gibbsInputJets v input x
    let U := (symmetricProductJetAt L M k E u).1
    let ν := Measure.pi (fun _ : Fin n ↦ inputVolume C L M)
    let U₀ := symmetricProductInputRepresentative L M k E u
    have hRep : U =ᵐ[ν] U₀ := symmetricProductInputRepresentative_ae L M k E u
    have hMass (c : C) : nativeCountMass ν U (inputRegionFeature L M (F.lowerRotationRegions K c)) =
        ∑ s, J c s (x s) := by
      have hA : ∀ s, MeasurableSet (F.lowerRotationRegions K c s) := F.measurableSet_lowerRotationRegions K c
      have hRead := nativeCountMass_symmetricProduct_inputRegion_eq L M k E u
        (gibbsInputJets_bosonic v input x) (gibbsInputJets_norm v input x) (F.lowerRotationRegions K c) hA
      have hSwap : nativeCountMass ν U (inputRegionFeature L M (F.lowerRotationRegions K c)) =
          nativeCountMass ν U₀ (inputRegionFeature L M (F.lowerRotationRegions K c)) := by
        unfold nativeCountMass
        exact lintegral_congr_ae (hRep.mono (fun z hz ↦ congrArg
          (fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ 2) * ∑ i, (inputRegionFeature L M (F.lowerRotationRegions K c) (z i) : ℝ≥0∞)) hz))
      rw [hSwap, hRead]
      apply Finset.sum_congr rfl
      intro s _
      have hs : (inputJetPositionLaw L M k s (u s)).map (Sigma.mk (k s)) =
          (input s).fullSpectralPositionLaw (x s) := rfl
      exact ((lintegral_map (measurable_localExchangePositionCount (hA s)) (measurable_coherentPosition_mk (k s))).symm).trans
        (congrArg (fun μ ↦ ∫⁻ z, localExchangePositionCount (F.lowerRotationRegions K c s) z ∂μ) hs)
    have h := lowerKineticChargeAt_le_screen_add_rotationCollar F A hRot hK hF hr hrL n U
    exact h.trans_eq (congrArg (fun t ↦ F.nativeGibbsLowerScreenCharge v input H K r x + B * (3 * t))
      (Finset.sum_congr rfl (fun c _ ↦ hMass c)))
  have hWeight (c : C) (s : Option C) : (∑' x : Ω, p x * J c s (x s)) =
      ∫⁻ z, localExchangePositionCount (F.lowerRotationRegions K c s) z ∂(input s).exchangePositionMeasure := by
    rw [tsum_productWeights_oneCoordinate (fun s ↦ (input s).fullSpectralWeight)
      (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum) s (J c s)]
    let : Countable (input s).FullSpectralIndex := (input s).countable_fullSpectralIndex
    rw [(input s).exchangePositionMeasure_eq_fullSpectralPositionLaw, lintegral_sum_measure]
    simp only [J, lintegral_smul_measure, smul_eq_mul]
  calc
    _ ≤ ∑' x : Ω, p x * (F.nativeGibbsLowerScreenCharge v input H K r x + B * (3 * ∑ c, ∑ s, J c s (x s))) :=
      ENNReal.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (hPure x) zero_le)
    _ = _ := by
      simp only [mul_add, ENNReal.tsum_add]
      congr 1
      simp_rw [show ∀ x : Ω, p x * (B * (3 * ∑ c, ∑ s, J c s (x s))) =
        B * (3 * (p x * ∑ c, ∑ s, J c s (x s))) from fun _ ↦ by ac_rfl, ENNReal.tsum_mul_left]
      apply congrArg (fun q ↦ B * (3 * q))
      simp_rw [show ∀ x : Ω, p x * (∑ c, ∑ s, J c s (x s)) = ∑ c, ∑ s, p x * J c s (x s) by
        intro x; simp only [Finset.mul_sum]]
      rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro c _
      rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      exact Finset.sum_congr rfl (fun s _ ↦ hWeight c s)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
private theorem nativeGibbsLowerKineticCharge_scaled_le_of_uniformConstants {A D B rangeFactor : ℝ}
    (hA : 0 ≤ A) (hD : 0 < D) (hRangeFactor : 0 ≤ rangeFactor)
    (hDPoint : ∀ (c : C) (z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M))
      {H K r : ℝ}, H ≤ L.val → H ≤ M.val → 0 < K → 0 < r → 6 * r < L.val → 6 * r < M.val →
      3 * r ≤ K / 8 → ENNReal.ofReal (exchangeFillingNativeCrossScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c)
        r (canonicalExchangeLowerScreen H K) z.1 z.2) ≤ ENNReal.ofReal (D / r ^ 2) * F.lowerScreenCollision H K r c z)
    (hRot : ∀ (c : C) (j : Fin 3) {α β : ℝ}, α < β →
      F.angle c = canonicalExchangeRotationAngle (F.H c) α β → ∀ x,
      F.angularWeight c j x ≤ ENNReal.ofReal ((B / (β - α)) ^ 2) * F.collarIndicator c α β x)
    {K r u shell : ℝ} (hK : 0 < K) (hKM : K ≤ M.val) (hF : F.IsCanonicalLower M.val K)
    (hr : 0 < r) (hru : r ≤ rangeFactor * u) (hScale : u * K ^ 2 = 1) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val)
    (hSmall : 3 * r ≤ K / 8) (hStat : ∀ c, (input (some c)).translationInvariantSpatialMeans)
    (hDensity : ∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A)
    (hShell : (F.nativeGibbsLowerScreenCollarPopulation v input K).toReal +
      378 * A * (Fintype.card C : ℝ) * M.val ^ 2 * K ≤ shell) :
    κ * (∑' x : Ω, (∏ s, (input s).fullSpectralWeight (x s)) *
      (F.nativeGibbsLowerKineticCharge v input M.val K r x).toReal) ≤
      (κ * ((108 * Real.pi * D) * rangeFactor * A + 3 * (B / 2) ^ 2)) * u * shell := by
  let D₀ := 108 * Real.pi * D
  have hD₀ : 0 < D₀ := by unfold D₀; positivity
  have hScreen' := F.tsum_nativeGibbsLowerScreenCharge_le_of_uniformConstant v input D hD hDPoint
    hK hF hr hrL hrM hSmall hStat (fun _ ↦ A) (fun _ ↦ hA) hDensity
  have hKinetic := F.tsum_nativeGibbsLowerKineticCharge_le_of_uniformConstant v input B hRot hK hF hr hrL
  let p (x : Ω) := ∏ s, (input s).fullSpectralWeight (x s)
  let Q (x : Ω) := F.nativeGibbsLowerKineticCharge v input M.val K r x
  let R := F.nativeGibbsLowerScreenCollarPopulation v input K
  let S := 378 * A * (Fintype.card C : ℝ) * M.val ^ 2 * K
  have hp (x : Ω) : 0 ≤ p x := Finset.prod_nonneg (fun z _ ↦ (input z).fullSpectralWeight_nonneg _)
  have hS₀ : 0 ≤ S := by unfold S; positivity
  have hShell₀ : 0 ≤ shell := (add_nonneg ENNReal.toReal_nonneg hS₀).trans hShell
  have hR : R ≠ ⊤ := F.nativeGibbsLowerScreenCollarPopulation_ne_top v input K
  have hR₁ : R ≤ ENNReal.ofReal shell := by
    rw [← ENNReal.ofReal_toReal hR]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right hS₀).trans hShell)
  have hR₂ : R + ENNReal.ofReal S ≤ ENNReal.ofReal shell := by
    rw [← ENNReal.ofReal_toReal hR, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hS₀]
    exact ENNReal.ofReal_le_ofReal hShell
  have hSBound :
      (∑' x : Ω, ENNReal.ofReal (p x) * F.nativeGibbsLowerScreenCharge v input M.val K r x) ≤
        ENNReal.ofReal (D₀ * r * A * shell) := by
    refine hScreen'.trans ?_
    rw [← Finset.mul_sum]
    change ENNReal.ofReal (D₀ * r) * (ENNReal.ofReal A * R) ≤ _
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ D₀ * r)]
    exact (mul_le_mul_of_nonneg_left hR₁ zero_le).trans_eq (by rw [ENNReal.ofReal_mul (by positivity : 0 ≤ D₀ * r * A)])
  have hRot := F.sum_nativeGibbsLowerRotationCollarPopulation_le v input hK hKM hF hStat hA hDensity
  have hBound := hKinetic.trans (add_le_add hSBound
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRot.trans hR₂) zero_le) zero_le))
  have hBScale : (B / (2 * K)) ^ 2 = (B / 2) ^ 2 * u := by
    calc
      _ = (B / 2) ^ 2 / K ^ 2 := by ring
      _ = _ := (div_eq_iff (pow_ne_zero _ hK.ne')).mpr (by rw [mul_assoc, hScale, mul_one])
  rw [hBScale] at hBound
  have hu : 0 < u := (mul_pos_iff_of_pos_right (pow_pos hK 2)).mp (by rw [hScale]; exact zero_lt_one)
  have hStrong : (∑' x : Ω, ENNReal.ofReal (p x) * Q x) ≤
      ENNReal.ofReal ((D₀ * rangeFactor * A + 3 * (B / 2) ^ 2) * u * shell) := by
    refine hBound.trans ?_
    rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (B / 2) ^ 2 * u),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ D₀ * (rangeFactor * u) * A * shell + ((B / 2) ^ 2 * u) * (3 * shell) := by
        apply add_le_add_left
        gcongr
      _ = _ := by ring
  have hQ (x : Ω) : Q x ≠ ⊤ := by
    have hAt (n : ℕ) (U : Lp ℂ 2 (Measure.pi (fun _ : Fin n ↦ inputVolume C L M))) :
        F.nativeLowerKineticChargeAt M.val K r n U ≠ ⊤ := by
      cases n with
      | zero => simp [nativeLowerKineticChargeAt]
      | succ m => rw [F.nativeLowerKineticChargeAt_succ_eq_ofReal hK hF hr hrL]; exact ENNReal.ofReal_ne_top
    exact hAt _ _
  have hSum := F.summable_nativeGibbsLowerKineticCharge v input hK hF hr hrL hrM hSmall hStat (fun _ ↦ A) (fun _ ↦ hA) hDensity
  have hReal : (∑' x : Ω, p x * (Q x).toReal) ≤ (D₀ * rangeFactor * A + 3 * (B / 2) ^ 2) * u * shell := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (hp x) ENNReal.toReal_nonneg) hSum]
    refine (tsum_congr (fun x ↦ ?_)).trans_le hStrong
    rw [ENNReal.ofReal_mul (hp x), ENNReal.ofReal_toReal (hQ x)]
  exact (mul_le_mul_of_nonneg_left hReal rescaledKineticCoefficient_pos.le).trans_eq (by unfold D₀; ring)

/-- A single kinetic cap applies before choosing the thermodynamic
sequence, its finite chart type, or its interacting Gibbs factors. -/
theorem exists_uniform_nativeGibbsLowerKineticCharge_scaled_le {A rangeFactor : ℝ} (hA : 0 ≤ A) (hRangeFactor : 0 ≤ rangeFactor) :
    ∃ kineticCap : ℝ, 0 ≤ kineticCap ∧
    ∀ {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
      {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
      (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))
      {K r u shell : ℝ},
      0 < K → K ≤ M.val → F.IsCanonicalLower M.val K → 0 < r → r ≤ rangeFactor * u → u * K ^ 2 = 1 →
      6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 8 →
      (∀ c, (input (some c)).translationInvariantSpatialMeans) →
      (∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A) →
      (F.nativeGibbsLowerScreenCollarPopulation v input K).toReal +
        378 * A * (Fintype.card C : ℝ) * M.val ^ 2 * K ≤ shell →
      κ * (∑' x : GibbsProductIndex L M v input, (∏ s, (input s).fullSpectralWeight (x s)) *
        (F.nativeGibbsLowerKineticCharge v input M.val K r x).toReal) ≤ kineticCap * u * shell := by
  obtain ⟨D, hD, hDPoint⟩ := exists_lowerCrossGradient_le_lowerScreenCollision (C := Unit)
  obtain ⟨B, hB, hRot⟩ := exists_uniform_angularWeight_canonical_le_collarIndicator
  let cap : ℝ := κ * ((108 * Real.pi * D) * rangeFactor * A + 3 * (B / 2) ^ 2)
  refine ⟨cap, mul_nonneg rescaledKineticCoefficient_pos.le (by positivity), ?_⟩
  intro C _ _ _ _ L M F v input K r u shell hK hKM hF hr hru hScale hrL hrM hSmall hStat hDensity hShell
  exact F.nativeGibbsLowerKineticCharge_scaled_le_of_uniformConstants v input hA hD hRangeFactor
    (fun c z {H K r} hL hM hK hr hrL hrM hSmall ↦ hDPoint L M (singleChart F c) () hL hM hK hr hrL hrM hSmall z)
    (hRot F) hK hKM hF hr hru hScale hrL hrM hSmall hStat hDensity hShell

/-- A fixed ratio between the screen radius and the dilute parameter
adds only its cube to the exact lower discarded-number bound. -/
theorem sum_nativeGibbsLowerDiscardMean_scaled_le_of_rangeFactor {K r u shell A rangeFactor : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower M.val K) (hr : 0 < r) (hru : r ≤ rangeFactor * u)
    (hSmall : 3 * r ≤ K / 8) (hStat : ∀ c, (input (some c)).translationInvariantSpatialMeans)
    (hA : 0 ≤ A) (hDensity : ∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A)
    (hShell : (F.nativeGibbsLowerScreenCollarPopulation v input K).toReal ≤ shell)
    (vOut : C → Interaction) (out : ∀ c, FockSpectralTrial M (vOut c))
    (hCount : ∀ c n, (out c).numberWeight n =
      F.nativeGibbsLowerArmNumberMass v input M.val K r (some (c, true)) n) :
    (∑ c, (out c).meanParticles) ≤ (108 * Real.pi * A * rangeFactor ^ 3) * u ^ 3 * shell :=
  (F.sum_nativeGibbsLowerDiscardMean_scaled_le v input hK hF hr hru hSmall hStat hA hDensity hShell vOut out hCount).trans_eq
    (by rw [mul_pow, ← mul_assoc])

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
