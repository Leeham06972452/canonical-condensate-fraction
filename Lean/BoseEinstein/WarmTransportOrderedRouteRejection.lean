import BoseEinstein.WarmTransportRoundedRouteRejection
import BoseEinstein.WarmTransportRoundedObservedDensity
import BoseEinstein.WarmTransportRoundedRouteSelectionQuota

/-! Rejection of the physical warm sampler in the original order of limits. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting GoodSiteWitness MarkedSegment OAI.HardSphere
open scoped Classical ENNReal Topology

open private roundedWarmSelectionCap roundedWarmSelectionProbability_pos from BoseEinstein.WarmTransportRoundedRetainedMean

noncomputable section

/-- The three joint upper tests needed in addition to the marked shortage. -/
def WarmRoundedRouteUpperTests (p : ℝ≥0∞) (b : Box) (v : Interaction) (T : Temperature)
    {m : ℕ} (S : Finset (Child m)) : Prop :=
  let r := torusMeshWidth b.side m
  let u := v.scatteringLength
  let cap := ⌊r ^ 10⌋₊
  warmTransportMeshPhaseTail b v T S (u ^ (1 / 16 : ℝ)) p ∧
    ∀ α : Icc (0 : ℝ) 1,
      canonicalMarkedLoopMeasure b v T α
        {z | ∀ i ∈ S, WarmTransportHalfVisitorFail b T r cap (torusMeshCenter b.side i) z.1} ≤ p ^ S.card ∧
      canonicalMarkedLoopMeasure b v T α
        {z | ∀ i ∈ S, WarmTransportHalfRegularFail b T r u (torusMeshCenter b.side i) z.1} ≤ p ^ S.card

/-- On the rounded mesh the exact closed record supplies a probability
law and the missing mass of the actual route draw is bounded uniformly in
the two endpoint addresses. -/
def RoundedWarmRouteRejectionBoundAt (b : Box) (v : Interaction) (τ : Temperature)
    (β : ℝ) {base : ℕ} (hb : 4 ≤ base) (K nominal t₀ unmarked η limit tolerance : ℝ)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 8)) (coarseMultiplier : ℝ := 4) : Prop :=
  ∀ mesh : RoundedCondensateMesh (base : ℝ) (coarseMultiplier * K) nominal b.side.val,
    let r := torusMeshWidth b.side mesh.siteCount
    let u := v.scatteringLength
    let clearance := u ^ (1 / 16 : ℝ)
    let cap := ⌊r ^ 10⌋₊
    let k := ⌊t₀ * r ^ 2 / β⌋₊
    let α := warmRoundedRouteMarkRate η ⟨hη.1, hη.2.trans (by norm_num)⟩ k
    let quota := warmRoundedMarkQuota unmarked α r
    let q := roundedWarmSelectionProbability base nominal limit
    let ν := warmTransportClosedEnvironmentMeasure b τ k v r u clearance cap cap α q
    IsProbabilityMeasure ν ∧ 1 < quota ∧ ∀ x y : ℕ → Child base,
      let sampler := warmTransportRetainedPhysicalKernel b τ k r quota
        (depth := mesh.coarseLevel + mesh.fineLevel) hb x y
      (∫ z, 1 - warmTransportRouteAcceptance sampler (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) z ∂ν) ≤ tolerance

set_option maxHeartbeats 4500000 in
/-- Choose the test tolerance before the nominal width. The ordered
physical upper tests and short marked supply then give arbitrarily small
rejected mass under the same selected law used at the terminal cubes. -/
theorem exists_eventually_roundedWarmRouteRejectionBound_of_coarseMultiplier
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ tolerance : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2) (hTol : 0 < tolerance)
    (coarseMultiplier : ℝ) (hCoarse : 4 ≤ coarseMultiplier) :
    ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧ ∃ tMax > (0 : ℝ),
      ∀ {t₀ unmarked η limit : ℝ}, t₀ ∈ Ioo (0 : ℝ) tMax → unmarked ∈ Ioc (0 : ℝ) 1 →
      ∀ (hη : η ∈ Ioc (0 : ℝ) (1 / 8)), 0 < limit →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ (fun b w τ _ _ _ S ↦ WarmRoundedRouteUpperTests p b w τ S) coarseMultiplier →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ (fun b w τ K _ _ S ↦
        WarmRoundedCanonicalMarkShortage unmarked (t₀ * rescaledKineticCoefficient) η hη p b w τ K S) coarseMultiplier →
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        RoundedWarmRouteRejectionBoundAt (scaledBox (hρ i) box) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          (by omega : 4 ≤ base) (densityDilationHealingLength v (hρ i)) nominal t₀ unmarked η limit tolerance hη coarseMultiplier := by
  obtain ⟨p, hp, hp₁, hp₅, hp', hpSmall, hpTol⟩ := exists_warmTransportRouteTestTolerance base hTol
  have hb₁ : 1 < base := by omega
  have hb₀ : 0 < base := by omega
  obtain ⟨tMax, htMax, hSupport⟩ :=
    exists_eventually_roundedWarmWholePeriodSupportedMean_of_nominalBudget v ρ T hρ hρ₀ hθ hWarm hb₁
  refine ⟨p, hp, hp₁, tMax, htMax, ?_⟩
  intro t₀ unmarked η limit ht₀ hUnmarked hη hLimit hUpper hShort
  let error (nominal : ℝ) := (roundedWarmSelectionProbability base nominal limit) ^ (4 * (roundedWarmSelectionCap base nominal + 1))
  have hErr (nominal : ℝ) : 0 < error nominal := pow_pos (roundedWarmSelectionProbability_pos base nominal hLimit) _
  have hMean := hSupport t₀ ht₀ error fun nominal _ ↦ hErr nominal
  have hpChoice : 0 < goodSiteJointFailureBase 5 p := by
    unfold goodSiteJointFailureBase
    exact pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (ENNReal.rpow_pos hp (ne_of_lt (hp₁.trans_lt ENNReal.one_lt_top))).ne')
  have hQuotaLoss := eventually_roundedWarmRouteSelectionQuota_le hb₁ hLimit hpChoice
  have hPart := (eventually_volumeThenDilute ρ).1
    (eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀)
  have hRange := eventually_confinementRange_densityDilation_le v ρ hρ hρ₀
  have hHeal := tendsto_densityDilationHealingLength v ρ hρ hρ₀
  let W (i : ℕ) := v.densityDilation (hρ i)
  let β (i : ℕ) := scaledInverseTemperature (ρ i) (T i)
  let τ (i : ℕ) := densityDilationTemperature (hρ i) (T i)
  let β₀ := (4 * Real.pi) / (idealTemperature 1 * θ)
  let βlo := β₀ / 2
  let βhi := 2 * β₀
  have hβ₀ : 0 < β₀ := div_pos (by positivity) (mul_pos (idealTemperature_pos one_pos) hθ)
  have hβlo : 0 < βlo := half_pos hβ₀
  have hβlim : Tendsto β atTop (𝓝 β₀) := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
  have huLim : Tendsto (fun i ↦ (W i).scatteringLength) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ₀
    rw [Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] at h
    simpa only [W, Interaction.scatteringLength_densityDilation, Function.comp_apply, zero_mul] using
      h.mul_const v.scatteringLength
  unfold EventuallyColdRoundedWitnesses at hUpper hShort
  filter_upwards [hUpper, hShort, hMean, hQuotaLoss, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (βhi / t₀),
    eventually_gt_atTop (480 * t₀ / (η * unmarked * βlo))]
    with nominal hUpper hShort hMean hQuotaLoss hn₁ hnClock hnSupply
  let rMax := (base : ℝ) * nominal
  filter_upwards [hUpper, hShort, hMean, hPart, hRange, huLim.eventually_lt_const one_pos,
    hβlim.eventually_const_lt (show βlo < β₀ by dsimp [βlo]; linarith only [hβ₀]),
    hβlim.eventually_lt_const (show β₀ < βhi by dsimp [βhi]; linarith only [hβ₀]),
    hHeal.eventually_gt_atTop ((1 + Real.sqrt (3 * t₀)) * rMax)]
    with i hUpper hShort hMean hPart hRange hu hβLower hβUpper hHealLarge
  let bScale := scaledBox (hρ i)
  have hSide := ((tendsto_side_thermodynamic 1).comp (tendsto_scaledBox (hρ i))).eventually_gt_atTop 2
  filter_upwards [hUpper, hShort, hMean, hPart, hSide] with box hUpper hShort hMean hZ hSide
  let b := bScale box
  let K := densityDilationHealingLength v (hρ i)
  intro mesh r u clearance cap k α quota q ν
  obtain ⟨J, hJ, hm, hrBand, _, hPeriodFit⟩ := mesh.exists_subperiodRouteDepths hb₀
    hCoarse (zero_lt_one.trans_le hn₁) (show rMax < K from by
      have hMax : 0 < rMax := mul_pos (Nat.cast_pos.mpr hb₀) (zero_lt_one.trans_le hn₁)
      exact (le_mul_of_one_le_left hMax.le (by linarith only [Real.sqrt_nonneg (3 * t₀)])).trans_lt hHealLarge)
  have hr₁ := hn₁.trans hrBand.1
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hBox : 2 < b.side.val := hSide
  have hPow {a : ℝ} (ha : 0 ≤ a) : u ^ a ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (Interaction.scatteringLength_pos (W i)).le hu.le ha
  have hClear : clearance ≤ r := (hPow (by norm_num)).trans hr₁
  have hReg : ∀ j, goodSiteOscillationCutoff u j < b.side.val / 2 := by
    intro j
    cases j
    · change u ^ (1 / 16 : ℝ) / 10 < b.side.val / 2
      linarith only [hPow (a := 1 / 16) (by norm_num), hBox]
    · change u ^ (4 / 5 : ℝ) < b.side.val / 2
      linarith only [hPow (a := 4 / 5) (by norm_num), hBox]
  have hRng : confinementRange (W i) ≤ r := hRange.trans ((hPow (by norm_num)).trans hr₁)
  obtain ⟨hq, hq₁, hε, hScale, hSmall⟩ := roundedWarmSelectionScales base nominal limit r hLimit hr.le hrBand.2.le
  have hDiag : ∀ x : Torus b.side, WholePeriodCanonicalSupportedMean b (τ i) k (W i) r u clearance cap cap
      (error nominal) x x := fun x ↦ hMean (coarseMultiplier * K) mesh x x
  have hPart : IsProbabilityMeasure ν := isProbabilityMeasure_warmTransportClosedEnvironmentMeasure
    b (τ i) k (W i) r u clearance cap cap hZ hRng hr.le α.property.1 α.property.2 hε hq hq₁ hScale hSmall hDiag
  have hClock : β i ≤ t₀ * r ^ 2 := by
    have hWide : nominal ≤ r ^ 2 := hrBand.1.trans (by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hr₁)])
    exact hβUpper.le.trans (((div_le_iff₀ ht₀.1).mp hnClock).trans_eq (mul_comm _ _) |>.trans
      (mul_le_mul_of_nonneg_left hWide ht₀.1.le))
  have hHealTime : 3 * t₀ * r ^ 2 ≤ K ^ 2 := by
    have hLe := mul_le_mul_of_nonneg_left hrBand.2.le (Real.sqrt_nonneg (3 * t₀))
    have hK : Real.sqrt (3 * t₀) * r ≤ K := hLe.trans ((le_add_of_nonneg_left (show 0 ≤ rMax from hr.le.trans hrBand.2.le)).trans_eq
      (show rMax + Real.sqrt (3 * t₀) * rMax = (1 + Real.sqrt (3 * t₀)) * rMax by ring) |>.trans hHealLarge.le)
    have hSq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hr.le) hK 2
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) ht₀.1.le)] at hSq
  have hk : ⌊(t₀ * rescaledKineticCoefficient) * r ^ 2 / (τ i).val⁻¹⌋₊ = k := floor_warmNativeMarkClock_eq (hρ i) (T i) t₀ r
  have hk' : ⌊(t₀ * rescaledKineticCoefficient) * (torusMeshWidth b.side mesh.siteCount) ^ 2 / (τ i).val⁻¹⌋₊ = k := hk
  have hβNative : (τ i).val⁻¹ = β i * rescaledKineticCoefficient := inv_inv _
  have hTime : (halfPieces k : ℝ) * β i ≤ 3 * t₀ * r ^ 2 := by
    have hPeriod : (τ i).val⁻¹ ≤ (t₀ * rescaledKineticCoefficient) * r ^ 2 := by
      rw [hβNative, mul_right_comm t₀]
      exact mul_le_mul_of_nonneg_right hClock rescaledKineticCoefficient_pos.le
    have h := (wholePeriodSegmentDuration_floor_bounds (τ i) (mul_pos ht₀.1 rescaledKineticCoefficient_pos) hPeriod).2
    rw [wholePeriodSegmentDuration, hk, hβNative, ← mul_assoc] at h
    apply le_of_mul_le_mul_right _ rescaledKineticCoefficient_pos
    convert h using 1
    ring
  have hQuota : 1 < quota := by
    apply Nat.lt_ceil.mpr
    rw [Nat.cast_one]
    change (1 : ℝ) < η / (halfPieces k : ℝ) * (unmarked * r ^ 3) / 160
    have hN := (div_lt_iff₀ (mul_pos (mul_pos hη.1 hUnmarked.1) hβlo)).mp (hnSupply.trans_le hrBand.1)
    have hGrowth : 160 * (3 * t₀ * r ^ 2) < η * (unmarked * r ^ 3) * βlo := by
      have h := mul_lt_mul_of_pos_right hN (sq_pos_of_pos hr)
      nlinarith only [h]
    have hLabel : (0 : ℝ) < (halfPieces k : ℝ) := by exact_mod_cast WholePeriodBath.halfPieces_pos k
    have hB := mul_le_mul_of_nonneg_left hβLower.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 160) hLabel.le)
    have hC := mul_le_mul_of_nonneg_left hTime (by norm_num : (0 : ℝ) ≤ 160)
    have hD : (160 * (halfPieces k : ℝ)) * βlo < (η * (unmarked * r ^ 3)) * βlo := by
      nlinarith only [hB, hC, hGrowth]
    have hE := lt_of_mul_lt_mul_right hD hβlo.le
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 160), one_mul, div_mul_eq_mul_div, lt_div_iff₀ hLabel]
    exact hE
  refine ⟨hPart, hQuota, ?_⟩
  intro x y sampler
  ·
    have hQuotaCeil : quota ≤ ⌈r ^ 3⌉₊ := by
      apply Nat.ceil_mono
      have h₁ := mul_le_of_le_one_left (pow_nonneg hr.le 3) hUnmarked.2
      have h₂ := mul_le_of_le_one_left (mul_nonneg hUnmarked.1.le (pow_nonneg hr.le 3)) α.property.2
      exact (div_le_self (mul_nonneg α.property.1 (mul_nonneg hUnmarked.1.le (pow_nonneg hr.le 3))) (by norm_num)).trans
        (h₂.trans h₁)
    let Q := 2 * ⌊1 * K ^ 2 / β i⌋₊
    have hQ := warmRoundedMarkHealingCutoff_admissible (hρ i) (T i) ht₀.1 hClock
      (ξ := 1) zero_le_one (by norm_num) (by simpa only [one_mul] using hHealTime)
    change halfPieces k ≤ Q ∧ (Q : ℝ) * (τ i).val⁻¹ ≤ 4 * K ^ 2 at hQ
    have hDepth : 0 < mesh.coarseLevel + mesh.fineLevel := by omega
    have hm' : mesh.siteCount = base ^ (mesh.coarseLevel + mesh.fineLevel) := by rw [hm, hJ]
    have hFit : 4 * K / r ≤ (base : ℝ) ^ mesh.fineLevel := by rwa [hJ]
    refine le_trans ?_ hpTol.le
    have hResult := integral_one_sub_warmTransportRetainedPhysicalKernel_le_of_roundedTests b (W i) (τ i)
      hb hContract mesh.coarseLevel mesh.fineLevel hDepth hm' (K := K) (unmarked := unmarked)
      (t₀ := t₀ * rescaledKineticCoefficient) hFit hζ hζb hη Q hp₁ hp₅ hZ hε hq hq₁ x y hClear hReg hRng
      hScale hSmall (by simpa only [hk'] using hDiag) (by simpa only [hk'] using hQuotaLoss r hrBand quota hQuotaCeil)
      (by simpa only [hk'] using hQ.1) hQ.2 ?_ hp' hpSmall
    · let rejected (j : ℕ) : ℝ :=
        let mark := warmRoundedRouteMarkRate η ⟨hη.1, hη.2.trans (by norm_num)⟩ j
        let count := warmRoundedMarkQuota unmarked mark r
        let R := warmTransportRetainedPhysicalKernel b (τ i) j r count
          (depth := mesh.coarseLevel + mesh.fineLevel) (by omega : 4 ≤ base) x y
        let μ := warmTransportClosedEnvironmentMeasure b (τ i) j (W i) r u clearance cap cap mark q
        ∫ z, 1 - warmTransportRouteAcceptance R (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) z ∂μ
      change rejected k ≤ _
      change rejected ⌊(t₀ * rescaledKineticCoefficient) * (torusMeshWidth b.side mesh.siteCount) ^ 2 / (τ i).val⁻¹⌋₊ ≤ _ at hResult
      rwa [hk'] at hResult
    · intro V hV valid S
      obtain ⟨hP, hU⟩ := hUpper mesh V hV valid
      obtain ⟨hV', hI⟩ := hU α
      exact ⟨hP, by simpa only [hk'] using hV', by simpa only [hk'] using hI, hShort mesh V hV valid⟩

/-- At four healing lengths the selected rejection theorem gives the
original rounded-route interface. -/
theorem exists_eventually_roundedWarmRouteRejectionBound
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {base : ℕ} (hb : 30 < base) (hContract : Real.exp 1 * (12279600 / (base : ℝ)) < 1)
    {ζ tolerance : ℝ} (hζ : 0 ≤ ζ) (hζb : (base : ℝ) ^ ζ = 2) (hTol : 0 < tolerance) :
    ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧ ∃ tMax > (0 : ℝ),
      ∀ {t₀ unmarked η limit : ℝ}, t₀ ∈ Ioo (0 : ℝ) tMax → unmarked ∈ Ioc (0 : ℝ) 1 →
      ∀ (hη : η ∈ Ioc (0 : ℝ) (1 / 8)), 0 < limit →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ (fun b w τ _ _ _ S ↦ WarmRoundedRouteUpperTests p b w τ S) →
      EventuallyColdRoundedWitnesses v ρ T hρ base ζ (fun b w τ K _ _ S ↦
        WarmRoundedCanonicalMarkShortage unmarked (t₀ * rescaledKineticCoefficient) η hη p b w τ K S) →
      ∀ᶠ nominal : ℝ in atTop, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
        RoundedWarmRouteRejectionBoundAt (scaledBox (hρ i) box) (v.densityDilation (hρ i))
          (densityDilationTemperature (hρ i) (T i)) (scaledInverseTemperature (ρ i) (T i))
          (by omega : 4 ≤ base) (densityDilationHealingLength v (hρ i)) nominal t₀ unmarked η limit tolerance hη :=
  exists_eventually_roundedWarmRouteRejectionBound_of_coarseMultiplier v ρ T hρ hρ₀ hθ hWarm
    hb hContract hζ hζb hTol 4 le_rfl

end
end BoseEinstein
