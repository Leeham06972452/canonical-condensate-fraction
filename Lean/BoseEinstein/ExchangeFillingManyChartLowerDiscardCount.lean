import BoseEinstein.ExchangeFillingNativeManyChartLowerDiscardProduct
import BoseEinstein.ExchangeFillingManyChartLowerGibbsScreen
import BoseEinstein.ExchangeFillingManyChartLowerPureArmKinetic

/-! The genuine lower discarded count has a cubic mixed-collision budget. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private ofReal_integral_exchange_count from BoseEinstein.ExchangeCoarseUpperNativePlateauReadout
open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private gibbsInputCounts gibbsInputJets gibbsInputJets_bosonic gibbsInputJets_norm
  lintegral_gibbsInputJet_pair tsum_productWeights_twoCoordinates FockSpectralTrial.lintegral_fullSpectralPositionLaw_prod
  from BoseEinstein.ExchangeFillingManyChartLowerGibbsScreen

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (v : Option C → Interaction)
variable (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "S" => Option (C × Bool)
local notation "Ω" => GibbsProductIndex L M v input
local notation "Src[" n "]" => NativeGibbsTotalIndex L M v input n
local instance lowerPureDiscardFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

/-- The true total discarded number in one original lower Gibbs sector. -/
def nativeGibbsLowerPureDiscardCountAtSector (H K r : ℝ) (n : ℕ) (x : Src[n]) : ℝ :=
  let W := F.nativeGibbsLowerOccupationsAtSector v input H K r n x
  ∑ k : ExchangeOccupations S (Fintype.card (Fin n)), (∑ c : C, (k.val (some (c, true)) : ℝ)) * ‖W k‖ ^ 2

/-- The true total discarded number of one original lower Gibbs label. -/
def nativeGibbsLowerPureDiscardCount (H K r : ℝ) (x : Ω) : ℝ :=
  let y := nativeGibbsTotalIndexEquiv L M v input x
  F.nativeGibbsLowerPureDiscardCountAtSector v input H K r y.1 y.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem ofReal_nativeGibbsLowerPureDiscardCountAtSector_eq (H K r : ℝ) (n : ℕ) (x : Src[n]) :
    ENNReal.ofReal (F.nativeGibbsLowerPureDiscardCountAtSector v input H K r n x) =
      ∫⁻ y, ENNReal.ofReal (∑ b : Fin n, Real.sin (F.lowerScreenAngle H K r b y) ^ 2) *
        ENNReal.ofReal (‖nativeGibbsTotalWave L M v input n x y‖ ^ 2) ∂Measure.pi (fun _ : Fin n ↦ inputVolume C L M) := by
  cases n with
  | zero =>
    unfold nativeGibbsLowerPureDiscardCountAtSector
    have hZero (k : ExchangeOccupations S (Fintype.card (Fin 0))) (c : C) : k.val (some (c, true)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa only [k.property, Fintype.card_fin] using
        Finset.single_le_sum (f := k.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (some (c, true)))
    simp only [hZero, Nat.cast_zero, Finset.sum_const_zero, Finset.sum_of_isEmpty, ENNReal.ofReal_zero,
      zero_mul, lintegral_zero]
  | succ m =>
    let N := m + 1
    let k := x.1.val
    let E := nativeGibbsLabelEquiv N x.1
    let U := nativeGibbsSectorJet L M v input k x.2
    change ENNReal.ofReal (F.nativeGibbsLowerPureDiscardCountAtSector v input H K r N x) =
        ∫⁻ y, ENNReal.ofReal (∑ b : Fin N, Real.sin (F.lowerScreenAngle H K r b y) ^ 2) *
          ENNReal.ofReal (‖(symmetricProductJetAt L M k E U).1 y‖ ^ 2) ∂Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
    let ν := Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
    let θ := F.lowerScreenAngle (ι := Fin N) H K r
    let Z := (symmetricProductJetAt L M k E U).1
    let Z₀ := symmetricProductInputRepresentative L M k E U
    let g (y : Fin N → ExchangeFillingManyChartInputPoint C L M) := ∑ b, Real.sin (θ b y) ^ 2
    have hg : Measurable g := Finset.measurable_fun_sum _ (fun b _ ↦
      (Real.continuous_sin.measurable.comp (F.measurable_lowerScreenAngle H K r b)).pow_const 2)
    have hg₀ (y) : 0 ≤ g y := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have hB (y) : g y ≤ (N : ℝ) := by
      calc
        _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun _ _ ↦ Real.sin_sq_le_one _)
        _ = _ := by simp
    have hRep : Z =ᵐ[ν] Z₀ := symmetricProductInputRepresentative_ae L M k E U
    have hCore : F.nativeGibbsLowerPureDiscardCountAtSector v input H K r N x = ∫ y, g y * ‖Z₀ y‖ ^ 2 ∂ν :=
      F.sum_jointOccupations_discardedNumber_eq θ (F.measurable_lowerScreenAngle H K r)
        (F.lowerScreenAngle_physical_zero H K r) (F.lowerScreenAngle_relabel H K r) Z Z₀
        (measurable_symmetricProductInputRepresentative L M k E U) hRep
        (symmetricProductInputRepresentative_symmetric L M k E U)
    rw [hCore, ofReal_integral_exchange_count Z hRep g hg hg₀ hB]
    apply lintegral_congr_ae
    filter_upwards [hRep] with y hy
    rw [← hy, mul_comm]

/-- The discarded pure occupation count is the exact lower screen loss. -/
theorem ofReal_nativeGibbsLowerPureDiscardCount_eq (H K r : ℝ) (x : Ω) :
    let N := nativeGibbsTotalCount L M v input x
    let k := gibbsInputCounts v input x
    let E := nativeGibbsLabelEquiv N ⟨k, rfl⟩
    let U := gibbsInputJets v input x
    ENNReal.ofReal (F.nativeGibbsLowerPureDiscardCount v input H K r x) =
      ∫⁻ y, ENNReal.ofReal (∑ b : Fin N, Real.sin (F.lowerScreenAngle H K r b y) ^ 2) *
        ENNReal.ofReal (‖(symmetricProductJetAt L M k E U).1 y‖ ^ 2) ∂Measure.pi (fun _ : Fin N ↦ inputVolume C L M) :=
  F.ofReal_nativeGibbsLowerPureDiscardCountAtSector_eq v input H K r
    (nativeGibbsTotalIndexEquiv L M v input x).1 (nativeGibbsTotalIndexEquiv L M v input x).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The expected discarded lower population is cubic in the radius against
the actual stationary interacting auxiliary intensities and physical collar. -/
theorem tsum_nativeGibbsLowerPureDiscardCount_le {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hSmall : 3 * r ≤ K / 8)
    (hStats : ∀ c, (input (some c)).translationInvariantSpatialMeans)
    (A : C → ℝ) (hDensity : ∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A c) :
    (∑' x : Ω, ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s)) *
      ENNReal.ofReal (F.nativeGibbsLowerPureDiscardCount v input H K r x)) ≤
    ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3) * ∑ c, ENNReal.ofReal (A c) *
      ∫⁻ z, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K) z
        ∂(input none).exchangePositionMeasure := by
  let P := input none
  let Q (c : C) := input (some c)
  let g (c : C) := F.lowerScreenCollision H K r c
  let J (c : C) (i : P.FullSpectralIndex) (b : (Q c).FullSpectralIndex) :=
    ∫⁻ z, g c z ∂((P.fullSpectralPositionLaw i).prod ((Q c).fullSpectralPositionLaw b))
  let W (x : Ω) := ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s))
  have hPure (x : Ω) : ENNReal.ofReal (F.nativeGibbsLowerPureDiscardCount v input H K r x) ≤
      ∑ c, J c (x none) (x (some c)) := by
    let N := nativeGibbsTotalCount L M v input x
    let k := gibbsInputCounts v input x
    let U := gibbsInputJets v input x
    let E := nativeGibbsLabelEquiv N ⟨k, rfl⟩
    rw [F.ofReal_nativeGibbsLowerPureDiscardCount_eq v input H K r x]
    refine (F.lintegral_symmetricProduct_lowerScreenLoss_le_collision k hK hr hF hSmall E U
      (gibbsInputJets_bosonic v input x) (gibbsInputJets_norm v input x)).trans_eq ?_
    exact Finset.sum_congr rfl (fun c _ ↦ lintegral_gibbsInputJet_pair v input x c (g c) (F.measurable_lowerScreenCollision H K r c))
  have hMix (c : C) : (∑' x : Ω, W x * J c (x none) (x (some c))) =
      ∫⁻ z, g c z ∂(P.exchangePositionMeasure.prod (Q c).exchangePositionMeasure) := by
    rw [tsum_productWeights_twoCoordinates (fun s ↦ (input s).fullSpectralWeight)
      (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
      none (some c) (by simp) (J c)]
    exact (FockSpectralTrial.lintegral_fullSpectralPositionLaw_prod P (Q c) (g c)).symm
  calc
    _ ≤ ∑' x : Ω, W x * ∑ c, J c (x none) (x (some c)) :=
      ENNReal.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (hPure x) zero_le)
    _ = ∑ c, ∫⁻ z, g c z ∂(P.exchangePositionMeasure.prod (Q c).exchangePositionMeasure) := by
      simp only [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      exact Finset.sum_congr rfl (fun c _ ↦ hMix c)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      refine (F.lintegral_lowerScreenCollision_le_stationary (H := H) (K := K) P.exchangePositionMeasure c
        (Q c) (hStats c) hr (hDensity c)).trans_eq ?_
      ac_rfl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

