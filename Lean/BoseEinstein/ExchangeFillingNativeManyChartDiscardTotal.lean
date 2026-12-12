import BoseEinstein.ExchangeFillingNativeManyChartDiscardCount

/-! The actual total discarded mass reads the sum of all physical screening probabilities. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators

open private measurable_discardedChartFeature measurable_inputAuxiliaryChartFeature
  from BoseEinstein.ExchangeFillingNativeManyChartDiscardCount

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Label" => Fin (m + 1)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)

/-- The full outgoing mass of discarded particles, summed over every chart,
is exactly the original input mass weighted by the sum of its squared sine charges. -/
theorem lintegral_jointValue_discardedTotalNumber
    (θ : Label → (Label → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a y, x a = Sum.inl y → θ a x = 0)
    (U : (Label → InputPoint) → ℂ) (hU : Measurable U) :
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue θ U z‖ ^ 2) *
        (∑ c : C, ∑ a : Label, (discardedChartFeature c (z a) : ℝ≥0∞)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * (∑ a : Label, ENNReal.ofReal (Real.sin (θ a x) ^ 2)) ∂ν := by
  let V := F.jointValue θ U
  let g (c : C) (a : Label) (z : Label → Point) :=
    ENNReal.ofReal (‖V z‖ ^ 2) * (discardedChartFeature c (z a) : ℝ≥0∞)
  let f (c : C) (a : Label) (x : Label → InputPoint) := ENNReal.ofReal (‖U x‖ ^ 2) *
    (inputAuxiliaryChartFeature c (x a) : ℝ≥0∞) * ENNReal.ofReal (Real.sin (θ a x) ^ 2)
  have hV : Measurable V := (F.measurable_lintegral_norm_sq_rotate _ _ (measurable_routingValue θ hθ U hU)).1
  have hg (c : C) (a : Label) : Measurable (g c a) :=
    (ENNReal.measurable_ofReal.comp (hV.norm.pow_const 2)).mul
      ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp
        ((measurable_discardedChartFeature c).comp (measurable_pi_apply a)))
  have hf (c : C) (a : Label) : Measurable (f c a) :=
    ((ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)).mul
      ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp
        ((measurable_inputAuxiliaryChartFeature c).comp (measurable_pi_apply a)))).mul
      (ENNReal.measurable_ofReal.comp ((Real.continuous_sin.measurable.comp (hθ a)).pow_const 2))
  calc
    _ = ∑ c : C, ∑ a : Label, ∫⁻ z, g c a z ∂μ := by
      simp_rw [Finset.mul_sum]
      rw [lintegral_finsetSum _ (fun c _ ↦ Finset.measurable_sum _ (fun a _ ↦ hg c a))]
      exact Finset.sum_congr rfl (fun c _ ↦ lintegral_finsetSum _ (fun a _ ↦ hg c a))
    _ = ∑ c : C, ∑ a : Label, ∫⁻ x, f c a x ∂ν := by
      exact Finset.sum_congr rfl (fun c _ ↦ Finset.sum_congr rfl (fun a _ ↦
        F.lintegral_jointValue_discardedChartNumber θ hθ hPhysical U hU c a))
    _ = ∫⁻ x, ∑ a : Label, ∑ c : C, f c a x ∂ν := by
      rw [Finset.sum_comm, lintegral_finsetSum _ (fun a _ ↦ Finset.measurable_sum _ (fun c _ ↦ hf c a))]
      exact Finset.sum_congr rfl (fun a _ ↦ (lintegral_finsetSum _ (fun c _ ↦ hf c a)).symm)
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rcases h : x a with y | ⟨d, y⟩
      · rw [hPhysical x a y h]
        simp [f, inputAuxiliaryChartFeature, h]
      · rw [Finset.sum_eq_single d]
        · simp [f, inputAuxiliaryChartFeature, h]
        · intro c _ hc
          simp [f, inputAuxiliaryChartFeature, h, Ne.symm hc]
        · simp

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
