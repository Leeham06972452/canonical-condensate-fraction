import BoseEinstein.ExchangeFillingNativeManyChartUpperRemoteNumber
import BoseEinstein.ExchangeFillingNativeManyChartLowerOccupations

/-! The actual physical number deviation costs only labels in the exchange region or auxiliary input. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private remotePhysicalFeature_destination from BoseEinstein.ExchangeFillingNativeManyChartUpperRemoteNumber

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Label" => Fin (m + 1)
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)

/-- Lower rotation and screening preserve the full remote physical law. -/
theorem lintegral_lowerJoint_remotePhysicalFeature (H K r : ℝ)
    (U : (Label → InputPoint) → ℂ) (hU : Measurable U)
    (G : (Label → ℕ) → ℝ) (hG : Measurable G) (hG₀ : ∀ z, 0 ≤ G z) :
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue (F.lowerScreenAngle H K r) U z‖ ^ 2) *
      ENNReal.ofReal (G (fun a ↦ F.outputRemotePhysicalFeature (z a))) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * ENNReal.ofReal (G (fun a ↦ F.remotePhysicalFeature (z a))) ∂ν :=
  F.lintegral_jointValue_feature F.remotePhysicalFeature F.outputRemotePhysicalFeature F.measurable_remotePhysicalFeature
    (remotePhysicalFeature_destination F) (F.lowerScreenAngle H K r) (F.measurable_lowerScreenAngle H K r)
    (F.lowerScreenAngle_physical_zero H K r) U hU G hG hG₀
set_option maxHeartbeats 1450000 in
/-- In the full native output position law, absolute deviation from the
incident physical number is bounded by the original expected number of
labels outside the remote physical region. -/
theorem lintegral_lowerJoint_physicalNumberDeviation_le_active (H K r : ℝ) (j : ℕ) (hj : j ≤ m + 1)
    (U : (Label → InputPoint) → ℂ) (hU : Measurable U)
    (hNum : ∀ᵐ z ∂ν, U z = 0 ∨ localExchangePhysicalCount (inputPhysicalTag ∘ z) = j) :
    let V := F.jointValue (F.lowerScreenAngle H K r) U
    (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) *
      ENNReal.ofReal (|(localExchangePhysicalCount (inputPhysicalTag ∘ forgetRoute ∘ z) : ℝ) - j|) ∂μ) ≤
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) *
        ENNReal.ofReal (((m + 1 : ℕ) : ℝ) - ∑ a, (F.remotePhysicalFeature (z a) : ℝ)) ∂ν := by
  intro V
  let N : ℝ := (m + 1 : ℕ)
  let count (f : Label → ℕ) : ℝ := ∑ a, (f a : ℝ)
  let G (f : Label → ℕ) : ℝ := max (N - count f) 0 + max (count f - j) 0
  have hCount : Measurable count := Finset.measurable_sum _ (fun a _ ↦
    (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_pi_apply a))
  have hG : Measurable G := ((measurable_const.sub hCount).max measurable_const).add
    ((hCount.sub measurable_const).max measurable_const)
  have hG₀ (f : Label → ℕ) : 0 ≤ G f := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hSub (z : Label → InputPoint) :
      count (fun a ↦ F.remotePhysicalFeature (z a)) ≤ (localExchangePhysicalCount (inputPhysicalTag ∘ z) : ℝ) := by
    rw [localExchangePhysicalCount, Nat.cast_sum]
    exact Finset.sum_le_sum (fun a _ ↦ Nat.cast_le.mpr (F.remotePhysicalFeature_le (z a)))
  have hTop (z : Label → InputPoint) : (localExchangePhysicalCount (inputPhysicalTag ∘ z) : ℝ) ≤ N := by
    rw [localExchangePhysicalCount, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Label, (1 : ℝ) := Finset.sum_le_sum (fun a _ ↦ by split <;> norm_num)
      _ = _ := by simp [N]
  have hj' : (j : ℝ) ≤ N := Nat.cast_le.mpr hj
  have hPoint (z : Label → Point) : |(localExchangePhysicalCount (inputPhysicalTag ∘ forgetRoute ∘ z) : ℝ) - j| ≤
      G (fun a ↦ F.outputRemotePhysicalFeature (z a)) := by
    let p : ℝ := localExchangePhysicalCount (inputPhysicalTag ∘ forgetRoute ∘ z)
    let q := count (fun a ↦ F.outputRemotePhysicalFeature (z a))
    have hp₀ : q ≤ p := hSub (forgetRoute ∘ z)
    have hp₁ : p ≤ N := hTop (forgetRoute ∘ z)
    change |p - j| ≤ max (N - q) 0 + max (q - j) 0
    have h₁ := le_max_left (N - q) (0 : ℝ)
    have h₂ := le_max_left (q - j) (0 : ℝ)
    have h₃ := le_max_right (q - j) (0 : ℝ)
    exact abs_le.mpr ⟨by linarith only [hj', hp₀, h₁, h₃], by linarith only [hp₁, h₁, h₂]⟩
  have hIn : (∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * ENNReal.ofReal (G (fun a ↦ F.remotePhysicalFeature (z a))) ∂ν) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * ENNReal.ofReal (N - count (fun a ↦ F.remotePhysicalFeature (z a))) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hNum] with z hz
    rcases hz with hz | hz
    · simp [hz]
    · have hQ := hSub z
      rw [hz] at hQ
      simp only [G, max_eq_left (sub_nonneg.mpr (hQ.trans hj')), max_eq_right (sub_nonpos.mpr hQ), add_zero]
  refine (lintegral_mono (fun z ↦ mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hPoint z)))).trans_eq ?_
  exact (F.lintegral_lowerJoint_remotePhysicalFeature H K r U hU G hG hG₀).trans hIn

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

