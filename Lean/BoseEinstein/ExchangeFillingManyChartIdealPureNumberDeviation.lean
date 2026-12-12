import BoseEinstein.ExchangeFillingNativeManyChartUpperOccupationNumber
import BoseEinstein.ExchangeFillingManyChartUpperInputActiveCount
import BoseEinstein.ExchangeFillingManyChartUpperInputFixedNumber
import BoseEinstein.ExchangeFillingManyChartIdealGibbsOutput

/-! Physical number deviation on the actual upper canonical and ideal Gibbs factors. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M : SideLength} {v : Interaction} (F : ExchangeFillingNativeChartFamily C b.side M)

local notation "S" => Option (C × Bool)
local instance idealPureNumberDeviationOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1550000 in
/-- On each original normalized Gibbs input, the exact physical occupation
deviation is paid by the original physical chart population and the
original ideal auxiliary population. -/
theorem manyChartIdealUpper_purePhysicalNumberDeviation_le (K r : ℝ)
    (s : SectorSpectralTrial b v) (w : BoundedRepulsion) (hb : 0 < b.particles) (j : ManyChartIdealInputLabel s C) :
    let N := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let q := manyChartIdealInputNumberBySpecies (b := b) j.2
    let U := manyChartIdealInputJet s M w j
    let W := manyChartIdealUpperOutput F K r s w hb j
    let Occ := ExchangeOccupations S (Fintype.card (Fin N))
    ENNReal.ofReal (∑ k : Occ, |(k.val none : ℝ) - b.particles| * ‖W k‖ ^ 2) ≤
      (∫⁻ X, localExchangePositionCount F.physicalChartUnion ⟨b.particles, X⟩
        ∂inputJetPositionLaw b.side M q none (U none)) + ∑ c : C, (q (some c) : ℝ≥0∞) := by
  intro N q U W Occ
  let e := manyChartIdealInputLabels hb j.2
  let Z := (symmetricProductJetAt b.side M q e U).1
  let A := symmetricProductInputRepresentative b.side M q e U
  let θ := F.upperScreenAngle K r (ι := Fin N)
  let hθ := F.measurable_upperScreenAngle K r (ι := Fin N)
  let hz := F.upperScreenAngle_physical_zero K r (m := manyChartIdealInputLastLabel (b := b) j.2)
  let ν := Measure.pi (fun _ : Fin N ↦ inputVolume C b.side M)
  let μ := Measure.pi (fun _ : Fin N ↦ pointVolume C b.side M)
  let Y := F.jointIsometry θ hθ hz Z
  let G (z : Fin N → ExchangeFillingManyChartPoint C b.side M) :=
    |(localExchangePhysicalCount (inputPhysicalTag ∘ forgetRoute ∘ z) : ℝ) - b.particles|
  have hA := measurable_symmetricProductInputRepresentative b.side M q e U
  have hRep := symmetricProductInputRepresentative_ae b.side M q e U
  have hSym := symmetricProductInputRepresentative_symmetric b.side M q e U
  have hCount : b.particles ≤ N := by
    rw [show N = _ from manyChartIdealInputLastLabel_add_one hb j.2, manyChartIdealInputTotalNumber_eq]
    omega
  have hNum : ∀ᵐ z ∂ν, A z = 0 ∨ localExchangePhysicalCount (inputPhysicalTag ∘ z) = b.particles :=
    Eventually.of_forall (fun z ↦ or_iff_not_imp_right.mpr
      (symmetricProductInputRepresentative_fixedPhysicalNumber (L := b.side) (M := M) q e U z))
  have hGroup : (∑ k : Occ, |(k.val none : ℝ) - b.particles| * ‖W k‖ ^ 2) =
      ∫ z, G z * ‖F.jointValue θ A z‖ ^ 2 ∂μ :=
    F.sum_upperOccupations_physicalNumberDeviation_eq K r b.particles hCount Z A hA hRep hSym
  have hG : Measurable G := by
    let H (x : Fin N → ExchangeFillingManyChartPoint C b.side M) := localExchangePhysicalCount (inputPhysicalTag ∘ forgetRoute ∘ x)
    have hTag : Measurable (inputPhysicalTag : ExchangeFillingManyChartInputPoint C b.side M → Bool) :=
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
    have h₂ : (b.particles : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hCount
    exact abs_le.mpr ⟨by linarith only [h₂, Nat.cast_nonneg (α := ℝ) p],
      by linarith only [h₁, Nat.cast_nonneg (α := ℝ) b.particles]⟩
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
  exact (F.lintegral_upperJoint_physicalNumberDeviation_le_active K r b.particles hCount A hA hNum).trans_eq
    (F.lintegral_symmetricProduct_inputActiveNumber_eq q e U (manyChartIdealInputJet_isBosonic s M w j)
      (norm_manyChartIdealInputJet_wave s M w j))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein



