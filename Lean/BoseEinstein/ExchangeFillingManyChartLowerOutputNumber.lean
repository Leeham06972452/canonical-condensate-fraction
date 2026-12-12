import BoseEinstein.ExchangeFillingManyChartLowerFreeEnergy
import BoseEinstein.ExchangeFillingManyChartNumberConservation
import BoseEinstein.ExchangeFillingManyChartLowerNumberBudget

/-! The actual lower Gibbs occupation laws in the form used by the filling bounds. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private auxiliaryPhysicalOccupationWave_apply_of_total auxiliaryGradedProjection auxiliaryGradedProjection_counts
  auxiliaryGradedProjection_injective mem_range_auxiliaryGradedProjection_iff
  from BoseEinstein.ExchangeFillingManyChartAuxiliaryGradedProbe

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (v : Option C → Interaction)
variable (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (side s)))
local notation "Ω" => GibbsProductIndex L M v input
local notation "Rest[" s "]" => ({t : S // t ≠ s} → ℕ)

/-- The lower Gibbs number weight of a selected measured output sector. -/
def nativeGibbsLowerArmNumberMass (H K r : ℝ) (s : S) (n : ℕ) : ℝ :=
  ∑' xd : Ω × Rest[s], (∏ z, (input z).fullSpectralWeight (xd.1 z)) *
    ‖F.nativeGibbsPhysicalExchangeWave v input true H K r xd.1 (exchangeFillingGradedArmCounts s n xd.2)‖ ^ 2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The exact physical graded readout of number weights is the exact
occupation-fiber mass used by the lower collar comparison. -/
theorem nativeGibbsLowerArmNumberMass_eq_fiber (H K r : ℝ) (s : S) (n : ℕ) :
    F.nativeGibbsLowerArmNumberMass v input H K r s n = ∑' z :
      ExchangeMixedArmFiber (nativeGibbsTotalCount L M v input) s n,
      (∏ t, (input t).fullSpectralWeight (z.val.1 t)) *
        ‖F.nativeGibbsLowerOccupationsAtLabel v input H K r z.val.1 z.val.2‖ ^ 2 := by
  let ψ := F.nativeGibbsPhysicalExchangeWave v input true H K r
  let N := nativeGibbsTotalCount L M v input
  let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r
  let proj := auxiliaryGradedProjection N s n
  let R := range proj
  let e := Equiv.ofInjective proj (auxiliaryGradedProjection_injective N s n)
  let A (xd : Ω × Rest[s]) := (∏ z, (input z).fullSpectralWeight (xd.1 z)) *
    ‖ψ xd.1 (exchangeFillingGradedArmCounts s n xd.2)‖ ^ 2
  have hSupp : R.indicator A = A := by
    funext xd
    by_cases h : xd ∈ R
    · exact indicator_of_mem h _
    · have hOther : (∑ t, exchangeFillingGradedArmCounts s n xd.2 t) ≠ N xd.1 :=
        fun h₁ ↦ h ((mem_range_auxiliaryGradedProjection_iff N s n xd).2 h₁)
      rw [indicator_of_notMem h]
      simp only [A, F.nativeGibbsPhysicalExchangeWave_eq_zero_of_total_ne v input true H K r xd.1 _ hOther,
        ψ, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hAt (z : ExchangeMixedArmFiber N s n) :
      A (proj z) = (∏ t, (input t).fullSpectralWeight (z.val.1 t)) * ‖W z.val.1 z.val.2‖ ^ 2 := by
    unfold A
    rw [auxiliaryGradedProjection_counts]
    change (∏ t, (input t).fullSpectralWeight (z.val.1 t)) * ‖ψ z.val.1 z.val.2.val‖ ^ 2 =
      (∏ t, (input t).fullSpectralWeight (z.val.1 t)) * ‖W z.val.1 z.val.2‖ ^ 2
    have h : ψ z.val.1 z.val.2.val = physicalOutputSectorWave z.val.2.val (W z.val.1 z.val.2).val :=
      auxiliaryPhysicalOccupationWave_apply_of_total (N z.val.1) (W z.val.1) z.val.2
    rw [h, LinearIsometry.norm_map]
    rfl
  calc
    _ = ∑' xd, A xd := rfl
    _ = ∑' xd : R, A xd.val := ((tsum_subtype R A).trans (congrArg tsum hSupp)).symm
    _ = ∑' z, A (proj z) := (e.tsum_eq (fun xd : R ↦ A xd.val)).symm
    _ = _ := tsum_congr hAt

set_option maxHeartbeats 1300000 in
/-- The exact lower physical, retained and discarded means conserve the
total mean of the original fully interacting Gibbs ensemble. -/
theorem sum_nativeGibbsLower_outputMeanParticles_eq (H K r : ℝ) (w : S → Interaction)
    (out : ∀ s, FockSpectralTrial (side s) (w s))
    (hNumber : ∀ s n, (out s).numberWeight n = F.nativeGibbsLowerArmNumberMass v input H K r s n) :
    (out none).meanParticles + (∑ c, (out (some (c, false))).meanParticles) +
      (∑ c, (out (some (c, true))).meanParticles) = (input none).meanParticles + ∑ c, (input (some c)).meanParticles := by
  let ψ := F.nativeGibbsPhysicalExchangeWave v input true H K r
  let p (x : Ω) := ∏ z, (input z).fullSpectralWeight (x z)
  let N := nativeGibbsTotalCount L M v input
  have hp (x : Ω) : 0 ≤ p x := Finset.prod_nonneg (fun z _ ↦ (input z).fullSpectralWeight_nonneg _)
  have hψ (x : Ω) : ‖ψ x‖ = 1 := (F.orthonormal_nativeGibbsPhysicalExchangeWave v input true H K r).norm_eq_one x
  have hTotal (x : Ω) (k : S → ℕ) : (∑ t, k t) ≠ N x → ψ x k = 0 :=
    F.nativeGibbsPhysicalExchangeWave_eq_zero_of_total_ne v input true H K r x k
  have h := (sum_meanParticles_eq_exchangeFillingInputTotal side w out ψ p hp hψ N hTotal
    (nativeGibbsTotalCount_hasSum v input).summable hNumber).trans (nativeGibbsTotalCount_hasSum v input).tsum_eq
  simpa only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib,
    add_comm, add_left_comm, add_assoc] using h

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
