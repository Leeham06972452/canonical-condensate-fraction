import BoseEinstein.ExchangeFillingNativeManyChartUpperPairBalance
import BoseEinstein.ExchangeFillingNativeRoutingCounts

/-! The actual position law through simultaneous screening and exchange. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

open private routedVolume_pi routeBranch measurable_routeBranch from BoseEinstein.ExchangeFillingNativeManyChartRouting
open private exchangeFillingAmplitude_eq_zero_of_invalid from BoseEinstein.ExchangeFillingNativeRoutingWave
open private measurable_screeningAmplitude from BoseEinstein.ExchangeFillingScreeningIsometryWave

variable {C ι : Type*} [Fintype C] [DecidableEq ι] [Fintype ι] [MeasurableSpace C]
variable {L M : SideLength}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : ι ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : ι ↦ pointVolume C L M)

omit [Fintype C] [Fintype ι] [DecidableEq ι] in
theorem measurable_forgetRoute : Measurable (forgetRoute : Point → InputPoint) :=
  Measurable.sumElim measurable_inl (measurable_inr.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

set_option maxHeartbeats 1600000 in
/-- Forgetting only the discard tags recovers exactly every measurable
position observable of the simultaneous native input. -/
theorem lintegral_routingValue_forgetObservable
    (θ : ι → (ι → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → InputPoint) → ℂ) (hU : Measurable U) (W : (ι → InputPoint) → ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ z, ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) * W (fun i ↦ forgetRoute (z i)) ∂μ) =
       ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * W x ∂ν := by
  let f (z : ι → Point) := fun i ↦ forgetRoute (z i)
  let g (z : ι → Point) := ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) * W (f z)
  let K (d : ι → Bool) (x : ι → InputPoint) :=
    ENNReal.ofReal (exchangeScreenAssignmentAmplitude (fun i ↦ θ i x) d ^ 2) *
      (ENNReal.ofReal (‖U x‖ ^ 2) * W x)
  have hf : Measurable f := Measurable.of_eval (fun i ↦ measurable_forgetRoute.comp (measurable_pi_apply i))
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp ((measurable_routingValue θ hθ U hU).norm.pow_const 2)).mul
    (hW.comp hf)
  have hK (d : ι → Bool) : Measurable (K d) :=
    (ENNReal.measurable_ofReal.comp ((measurable_screeningAmplitude θ hθ d).pow_const 2)).mul
      ((ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)).mul hW)
  change (∫⁻ z, g z ∂μ) = _
  calc
    _ = ∑ d : ι → Bool, ∫⁻ x, K d x ∂ν := by
      rw [routedVolume_pi, lintegral_finsetSum_measure]
      apply Finset.sum_congr rfl
      intro d _
      rw [lintegral_map hg (measurable_routeBranch d), ← lintegral_indicator (measurableSet_exchangeFillingValidRoute d)]
      apply lintegral_congr
      intro x
      have hForget : f (routeBranch d x) = x := by
        funext i
        change forgetRoute (tagRoute (d i) (x i)) = x i
        rcases x i with (_ | ⟨_, _⟩) <;> rfl
      by_cases hd : x ∈ exchangeFillingValidRoute d
      · rw [indicator_of_mem hd]
        have hRead : (fun i ↦ readRoute (routeBranch d x i)) = d := by
          funext i
          change readRoute (tagRoute (d i) (x i)) = d i
          rcases hi : x i with (y | ⟨c, y⟩)
          · have h := hd i (mem_univ i)
            have hd' : d i = false := by
              cases hD : d i
              · rfl
              · simp [hD, hi] at h
            simp only [hd', tagRoute, readRoute]
          · rfl
        unfold g routingValue
        change ENNReal.ofReal (‖(exchangeScreenAssignmentAmplitude (fun i ↦ θ i (f (routeBranch d x)))
          (fun i ↦ readRoute (routeBranch d x i)) : ℂ) * U (f (routeBranch d x))‖ ^ 2) * W (f (routeBranch d x)) = K d x
        rw [hForget, hRead, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
      · rw [indicator_of_notMem hd]
        unfold K
        rw [exchangeFillingAmplitude_eq_zero_of_invalid θ hPhysical d hd]
        simp
    _ = _ := by
      rw [← lintegral_finsetSum _ (fun d _ ↦ hK d)]
      apply lintegral_congr
      intro x
      simp only [K, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
        sum_exchangeScreenAssignmentAmplitude_sq, ENNReal.ofReal_one, one_mul]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
