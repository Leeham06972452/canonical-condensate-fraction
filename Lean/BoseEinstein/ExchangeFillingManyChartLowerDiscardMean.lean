import BoseEinstein.ExchangeFillingManyChartLowerDiscardCount
import BoseEinstein.ExchangeFillingManyChartLowerOutputNumber
import BoseEinstein.ExchangeFillingManyChartSelectedMean

/-! The actual outgoing discarded Fock mean reads the same native screen charge. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private auxiliaryPhysicalOccupationWave_apply_of_total
  from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "I" => GibbsProductIndex L M v input
local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "Rest[" t "]" => ({q : S // q ≠ t} → ℕ)
local instance lowerDiscardMeanFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The measured lower discarded particle mean is the Gibbs-weighted
occupation count of the original simultaneous outputs. -/
theorem hasSum_nativeGibbsLowerPureDiscardCount (H K r : ℝ) (vOut : C → Interaction)
    (out : ∀ c, FockSpectralTrial M (vOut c))
    (hCount : ∀ c n, (out c).numberWeight n =
      F.nativeGibbsLowerArmNumberMass v input H K r (some (c, true)) n) :
    HasSum (fun x : I ↦ (∏ s, (input s).fullSpectralWeight (x s)) * F.nativeGibbsLowerPureDiscardCount v input H K r x)
      (∑ c : C, (out c).meanParticles) := by
  let N := nativeGibbsTotalCount L M v input
  let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r
  let ψ := F.nativeGibbsPhysicalExchangeWave v input true H K r
  let P (x : I) := ∏ s, (input s).fullSpectralWeight (x s)
  let Occ (j : I) := ExchangeOccupations S (Fintype.card (Fin (N j)))
  let f (c : C) (j : I) := P j * ∑ k : Occ j, (k.val (some (c, true)) : ℝ) * ‖W j k‖ ^ 2
  have hP₀ (x : I) : 0 ≤ P x := Finset.prod_nonneg (fun z _ ↦ (input z).fullSpectralWeight_nonneg _)
  have hN : Summable (fun j ↦ P j * (N j : ℝ)) := (nativeGibbsTotalCount_hasSum v input).summable
  have hNorm (j : I) : ‖ψ j‖ = 1 := (F.orthonormal_nativeGibbsPhysicalExchangeWave v input true H K r).norm_eq_one j
  have hOutside (j : I) (k : S → ℕ) (hk : ∑ t, k t ≠ N j) : ψ j k = 0 :=
    F.nativeGibbsPhysicalExchangeWave_eq_zero_of_total_ne v input true H K r j k hk
  have hψ (j : I) (k : Occ j) : ψ j k.val = physicalOutputSectorWave k.val (W j k).val :=
    auxiliaryPhysicalOccupationWave_apply_of_total (N j) (W j) k
  have hEach (c : C) : HasSum (f c) (out c).meanParticles := by
    let t : S := some (c, true)
    let D (j : I) (k : S → ℕ) := P j * ‖ψ j k‖ ^ 2 * (k t : ℝ)
    have h := hasSum_exchangeFillingGradedArmMean side t (out c) ψ P hP₀ hNorm N hOutside hN (hCount c)
    refine (h.prod_fiberwise (fun j ↦ (h.summable.prod_factor j).hasSum)).congr_fun ?_
    intro j
    let A : Set (S → ℕ) := {k | ∑ t, k t = Fintype.card (Fin (N j))}
    have hEq : A.indicator (D j) = D j := by
      funext k
      by_cases hk : k ∈ A
      · exact indicator_of_mem hk _
      · have hNe : ∑ t, k t ≠ N j := by simpa only [A, Set.mem_ofPred_eq, Fintype.card_fin] using hk
        rw [indicator_of_notMem hk]
        simp only [D, hOutside j k hNe, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
    calc
      f c j = ∑ k : Occ j, D j k.val := by
        unfold f
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        unfold D
        rw [hψ j k, LinearIsometry.norm_map]
        change P j * ((k.val t : ℝ) * ‖W j k‖ ^ 2) = P j * ‖W j k‖ ^ 2 * (k.val t : ℝ)
        ring
      _ = ∑' k : Occ j, D j k.val := (tsum_fintype _).symm
      _ = ∑' k : S → ℕ, D j k := (tsum_subtype A (D j)).trans (congrArg tsum hEq)
  have hAll : Summable (fun j : I ↦ ∑ c : C, f c j) := summable_sum (s := Finset.univ) (fun c _ ↦ (hEach c).summable)
  have hEq (j : I) : (∑ c : C, f c j) = P j * F.nativeGibbsLowerPureDiscardCount v input H K r j := by
    unfold f nativeGibbsLowerPureDiscardCount nativeGibbsLowerPureDiscardCountAtSector
    rw [← Finset.mul_sum, Finset.sum_comm]
    apply congrArg (P j * ·)
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    rfl
  have hTS : (∑' j : I, ∑ c : C, f c j) = ∑ c : C, (out c).meanParticles :=
    (Summable.tsum_finsetSum (fun c _ ↦ (hEach c).summable)).trans
      (Finset.sum_congr rfl (fun c _ ↦ (hEach c).tsum_eq))
  exact hTS ▸ hAll.hasSum.congr_fun (fun j ↦ (hEq j).symm)

/-- Cubic discarded-number budget for the same lower Fock outputs used in
the exact centered free-energy bound. -/
theorem ofReal_sum_nativeGibbsLowerDiscardMean_le {H K r : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hSmall : 3 * r ≤ K / 8)
    (hStats : ∀ c, (input (some c)).translationInvariantSpatialMeans)
    (A : C → ℝ) (hDensity : ∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A c)
    (vOut : C → Interaction) (out : ∀ c, FockSpectralTrial M (vOut c))
    (hCount : ∀ c n, (out c).numberWeight n = F.nativeGibbsLowerArmNumberMass v input H K r (some (c, true)) n) :
    ENNReal.ofReal (∑ c, (out c).meanParticles) ≤
      ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3) * ∑ c, ENNReal.ofReal (A c) *
        ∫⁻ z, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K) z
          ∂(input none).exchangePositionMeasure := by
  let P (x : I) := ∏ s, (input s).fullSpectralWeight (x s)
  let D := F.nativeGibbsLowerPureDiscardCount v input H K r
  have hP (x : I) : 0 ≤ P x := Finset.prod_nonneg (fun z _ ↦ (input z).fullSpectralWeight_nonneg _)
  have hD (x : I) : 0 ≤ D x := Finset.sum_nonneg (fun _ _ ↦
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (sq_nonneg _))
  have h := F.hasSum_nativeGibbsLowerPureDiscardCount v input H K r vOut out hCount
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (hP x) (hD x)) h.summable]
  simp_rw [ENNReal.ofReal_mul (hP _)]
  exact F.tsum_nativeGibbsLowerPureDiscardCount_le v input hK hF hr hSmall hStats A hDensity

end
end ExchangeFillingNativeChartFamily
end BoseEinstein


