import BoseEinstein.ExchangeFillingManyChartLowerAngularCollar

/-! Sharp lower rotational cost on the actual independent Gibbs product. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private gibbsInputCounts gibbsInputJets gibbsInputJets_bosonic gibbsInputJets_norm
  tsum_productWeights_oneCoordinate from BoseEinstein.ExchangeFillingManyChartLowerGibbsScreen

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "Ω" => GibbsProductIndex L M v input
local notation "X" => ExchangeFillingManyChartInputPoint C L M

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
private theorem lowerKineticChargeAt_le_screen_add_rotationCollar (A : ℝ)
    (hRot : ∀ (c : C) (j : Fin 3) {α β : ℝ}, α < β →
      F.angle c = canonicalExchangeRotationAngle (F.H c) α β → ∀ x,
      F.angularWeight c j x ≤ ENNReal.ofReal ((A / (β - α)) ^ 2) * F.collarIndicator c α β x)
    {H K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (n : ℕ) (U : Lp ℂ 2 (Measure.pi (fun _ : Fin n ↦ inputVolume C L M))) :
    let ν := Measure.pi (fun _ : Fin n ↦ inputVolume C L M)
    let θ := F.lowerScreenAngle H K r (ι := Fin n)
    F.nativeLowerKineticChargeAt H K r n U ≤
      (∫⁻ x, ENNReal.ofReal (manyChartScreenGradient θ x) * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν) +
      ENNReal.ofReal ((A / (2 * K)) ^ 2) * (3 * ∑ c, nativeCountMass ν U
        (inputRegionFeature L M (F.lowerRotationRegions K c))) := by
  cases n with
  | zero => simp only [nativeLowerKineticChargeAt, zero_le]
  | succ m =>
    exact F.sum_lintegral_lowerKineticWeight_le_screenGradient_add_rotationCollar A hRot hK hF hr hrL
      (fun x ↦ U x) (Lp.stronglyMeasurable U).measurable

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- Every lower rotation correction is paid by the measured original input
particles in the angular collar, independently of the large physical volume. -/
theorem exists_tsum_nativeGibbsLowerKineticCharge_le_screen_add_rotationCollar :
    ∃ A > (0 : ℝ), ∀ {H K r : ℝ}, 0 < K → F.IsCanonicalLower H K → 0 < r → 6 * r < L.val →
      (∑' x : Ω, ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s)) * F.nativeGibbsLowerKineticCharge v input H K r x) ≤
      (∑' x : Ω, ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s)) * F.nativeGibbsLowerScreenCharge v input H K r x) +
      ENNReal.ofReal ((A / (2 * K)) ^ 2) *
        (3 * ∑ c, ∑ s, ∫⁻ z, localExchangePositionCount (F.lowerRotationRegions K c s) z ∂(input s).exchangePositionMeasure) := by
  obtain ⟨A, hA, hRot⟩ := exists_uniform_angularWeight_canonical_le_collarIndicator
  refine ⟨A, hA, fun {H K r} hK hF hr hrL ↦ ?_⟩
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
    have h := F.lowerKineticChargeAt_le_screen_add_rotationCollar A (hRot F) hK hF hr hrL n U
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

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
