import BoseEinstein.ExchangeFillingNativeManyChartLowerPhysicalNumberDeviation
import BoseEinstein.ExchangeFillingManyChartUpperInputActiveCount
import BoseEinstein.ExchangeFillingManyChartUpperInputFixedNumber
import BoseEinstein.ExchangeFillingManyChartLowerPureArmKinetic

/-! Physical number deviation on the actual lower interacting Gibbs factors. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "S" => Option (C × Bool)
local notation "Src[" n "]" => NativeGibbsTotalIndex L M v input n
local instance lowerPureNumberDeviationOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1650000 in
/-- Lower physical number deviation is paid by the exact original
physical chart count and the original auxiliary population. -/
theorem ofReal_nativeGibbsLowerPurePhysicalNumberDeviation_le (H K r : ℝ) (n : ℕ) (j : Src[n]) :
    let q := j.1.val
    let U := nativeGibbsSectorJet L M v input q j.2
    let W := F.nativeGibbsLowerOccupationsAtSector v input H K r n j
    let Occ := ExchangeOccupations S (Fintype.card (Fin n))
    ENNReal.ofReal (∑ k : Occ, |(k.val none : ℝ) - q none| * ‖W k‖ ^ 2) ≤
      (∫⁻ X, localExchangePositionCount F.physicalChartUnion ⟨q none, X⟩
        ∂inputJetPositionLaw L M q none (U none)) + ∑ c : C, (q (some c) : ℝ≥0∞) := by
  cases n with
  | zero =>
    intro q U W Occ
    have hIn : q none = 0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ none)).trans_eq j.1.property)
    have hZero (k : Occ) : k.val none = 0 := Nat.eq_zero_of_le_zero (by
      simpa only [k.property, Fintype.card_fin] using
        Finset.single_le_sum (f := k.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ none))
    simp only [hIn, hZero, Nat.cast_zero, sub_zero, abs_zero, zero_mul, Finset.sum_const_zero, ENNReal.ofReal_zero, zero_le]
  | succ m =>
    intro q U W Occ
    let N := m + 1
    let e := nativeGibbsLabelEquiv N j.1
    let Z := (symmetricProductJetAt L M q e U).1
    let A := symmetricProductInputRepresentative L M q e U
    let θ := F.lowerScreenAngle H K r (ι := Fin N)
    let hθ := F.measurable_lowerScreenAngle H K r (ι := Fin N)
    let hz := F.lowerScreenAngle_physical_zero H K r (ι := Fin N)
    let ν := Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
    let μ := Measure.pi (fun _ : Fin N ↦ pointVolume C L M)
    let Y := F.jointIsometry θ hθ hz Z
    let G (z : Fin N → ExchangeFillingManyChartPoint C L M) :=
      |(localExchangePhysicalCount (inputPhysicalTag ∘ forgetRoute ∘ z) : ℝ) - q none|
    have hA := measurable_symmetricProductInputRepresentative L M q e U
    have hRep := symmetricProductInputRepresentative_ae L M q e U
    have hSym := symmetricProductInputRepresentative_symmetric L M q e U
    have hCount : q none ≤ N := by
      exact (Finset.single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ none)).trans_eq j.1.property
    have hNum : ∀ᵐ z ∂ν, A z = 0 ∨ localExchangePhysicalCount (inputPhysicalTag ∘ z) = q none :=
      Eventually.of_forall (fun z ↦ or_iff_not_imp_right.mpr
        (symmetricProductInputRepresentative_fixedPhysicalNumber (L := L) (M := M) q e U z))
    have hGroup : (∑ k : Occ, |(k.val none : ℝ) - q none| * ‖W k‖ ^ 2) =
        ∫ z, G z * ‖F.jointValue θ A z‖ ^ 2 ∂μ :=
      F.sum_lowerOccupations_physicalNumberDeviation_eq H K r (q none) hCount Z A hA hRep hSym
    have hG : Measurable G := by
      let H (x : Fin N → ExchangeFillingManyChartPoint C L M) := localExchangePhysicalCount (inputPhysicalTag ∘ forgetRoute ∘ x)
      have hTag : Measurable (inputPhysicalTag : ExchangeFillingManyChartInputPoint C L M → Bool) :=
        Measurable.sumElim measurable_const measurable_const
      have hh : Measurable H := Finset.measurable_sum _ (fun i _ ↦ (Measurable.of_discrete : Measurable (fun q : Bool ↦ if q = true then (0 : ℕ) else 1)).comp
        (hTag.comp (measurable_forgetRoute.comp (measurable_pi_apply i))))
      exact (((Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp hh).sub measurable_const).abs
    have hGN (z) : G z ≤ (N : ℝ) := by
      let p := localExchangePhysicalCount (inputPhysicalTag ∘ forgetRoute ∘ z)
      have hp : p ≤ N := by
        unfold p localExchangePhysicalCount
        calc
          _ ≤ ∑ _ : Fin N, (1 : ℕ) := Finset.sum_le_sum (fun i _ ↦ by split <;> decide)
          _ = _ := by simp
      have h₁ : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hp
      have h₂ : (q none : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hCount
      exact abs_le.mpr ⟨by linarith only [h₂, Nat.cast_nonneg (α := ℝ) p],
        by linarith only [h₁, Nat.cast_nonneg (α := ℝ) (q none)]⟩
    have hInt := integrable_weighted_norm_sq G hG (fun _ ↦ abs_nonneg _) hGN Y
    have hYr := F.jointIsometry_ae θ hθ hz Z A hA hRep
    have hGR : ENNReal.ofReal (∫ z, G z * ‖F.jointValue θ A z‖ ^ 2 ∂μ) =
        ∫⁻ z, ENNReal.ofReal (‖F.jointValue θ A z‖ ^ 2) * ENNReal.ofReal (G z) ∂μ := by
      have hSame : (∫ z, G z * ‖F.jointValue θ A z‖ ^ 2 ∂μ) = ∫ z, G z * ‖Y z‖ ^ 2 ∂μ :=
        integral_congr_ae (hYr.mono (fun z h ↦ congrArg (fun x : ℂ ↦ G z * ‖x‖ ^ 2) h.symm))
      rw [hSame, ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun z ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      apply lintegral_congr_ae
      filter_upwards [hYr] with z h
      rw [ENNReal.ofReal_mul (abs_nonneg _), show Y z = F.jointValue θ A z from h, mul_comm]
    rw [hGroup, hGR]
    exact (F.lintegral_lowerJoint_physicalNumberDeviation_le_active H K r (q none) hCount A hA hNum).trans_eq
      (F.lintegral_symmetricProduct_inputActiveNumber_eq q e U (fun s ↦ (nativeGibbsSectorJet_mem_formDomain L M v input q j.2 s).2)
        (fun s ↦ ((input s).sector (q s) (j.2 s).1).orthonormal_state.norm_eq_one (j.2 s).2))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein





