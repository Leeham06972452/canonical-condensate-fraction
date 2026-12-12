import BoseEinstein.ExchangeFillingNativeJointKinetic
import BoseEinstein.ExchangeFillingNativeScreenCount

/-! Measured particle observables of the actual routed position wave. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

open private measurable_exchangeFillingNativeRoutingValue exchangeFillingNativeRoutingValue_tag
  exchangeFillingAmplitude_eq_zero_of_invalid from BoseEinstein.ExchangeFillingNativeRoutingWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength}

local notation "InputPoint" => Torus L ⊕ Torus M
local notation "OutputPoint" => ExchangeFillingChartPoint L M M
local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

set_option maxHeartbeats 1100000 in
/-- Route-resolved readout of a nonnegative input observable. Invalid
discard assignments contribute zero under the actual output measure. -/
theorem lintegral_exchangeFillingNativeRouting_observable
    (θ : ι → (ι → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → InputPoint) → ℂ) (hU : Measurable U)
    (W : (ι → InputPoint) → (ι → Bool) → ℝ≥0∞) (hW : Measurable (Function.uncurry W)) :
    (∫⁻ z : ι → OutputPoint,
      ENNReal.ofReal (‖exchangeFillingNativeRoutingValue θ U z‖ ^ 2) *
        W (fun i ↦ exchangeFillingForgetRoute (z i)) (fun i ↦ exchangeFillingReadRoute (z i)) ∂outputVolume) =
      ∑ d : ι → Bool, ∫⁻ x, ENNReal.ofReal (exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) d ^ 2) *
        ENNReal.ofReal (‖U x‖ ^ 2) * W x d ∂inputVolume := by
  let F (z : ι → OutputPoint) := fun i ↦ exchangeFillingForgetRoute (z i)
  let D (z : ι → OutputPoint) := fun i ↦ exchangeFillingReadRoute (z i)
  let K (z : ι → OutputPoint) := ENNReal.ofReal (‖exchangeFillingNativeRoutingValue θ U z‖ ^ 2) * W (F z) (D z)
  let T (d : ι → Bool) (x : ι → InputPoint) := fun i ↦ exchangeFillingTagRoute (d i) (x i)
  have hF : Measurable F := Measurable.of_eval fun i ↦ measurable_exchangeFillingForgetRoute.comp (measurable_pi_apply i)
  have hD : Measurable D := Measurable.of_eval fun i ↦ measurable_exchangeFillingReadRoute.comp (measurable_pi_apply i)
  have hK : Measurable K :=
    (ENNReal.measurable_ofReal.comp ((measurable_exchangeFillingNativeRoutingValue θ hθ hU).norm.pow_const 2)).mul
      (hW.comp (hF.prodMk hD))
  have hT d : Measurable (T d) := Measurable.of_eval
    fun i ↦ (measurable_exchangeFillingTagRoute (d i)).comp (measurable_pi_apply i)
  have hVol : outputVolume = ∑ d : ι → Bool, ((inputVolume).restrict (exchangeFillingValidRoute d)).map (T d) :=
    exchangeFillingRoutedVolume_pi (volume : Measure (Torus L)) (volume : Measure (Torus M))
  change (∫⁻ z, K z ∂outputVolume) = _
  rw [hVol, lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro d _
  rw [lintegral_map hK (hT d)]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) d ^ 2) *
        ENNReal.ofReal (‖U x‖ ^ 2) * W x d ∂((inputVolume).restrict (exchangeFillingValidRoute d)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_exchangeFillingValidRoute d)] with x hx
      have hForget : F (T d x) = x :=
        funext fun i ↦ exchangeFillingForgetRoute_tag (d i) (x i)
      have hRead : D (T d x) = d := exchangeFillingReadRoute_tag_valid hx
      unfold K
      rw [hForget, hRead, exchangeFillingNativeRoutingValue_tag θ d U hx,
        norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
    _ = _ := by
      rw [← lintegral_indicator (measurableSet_exchangeFillingValidRoute d)]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ exchangeFillingValidRoute d
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, exchangeFillingAmplitude_eq_zero_of_invalid θ hPhysical d hx]
        simp

open private measurable_screeningAmplitude from BoseEinstein.ExchangeFillingScreeningIsometryWave

set_option maxHeartbeats 1250000 in
/-- A living label contributes its weighted physical or auxiliary
position observable with exactly its squared cosine survival factor. -/
theorem lintegral_exchangeFillingNativeRouting_retainedObservable
    (θ : ι → (ι → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → InputPoint) → ℂ) (hU : Measurable U) (a : ι)
    (w : (ι → InputPoint) → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ z : ι → OutputPoint, ENNReal.ofReal (‖exchangeFillingNativeRoutingValue θ U z‖ ^ 2) *
      (if exchangeFillingReadRoute (z a) then 0 else w (fun i ↦ exchangeFillingForgetRoute (z i)))
      ∂outputVolume) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * w x * ENNReal.ofReal (Real.cos (θ a x) ^ 2) ∂inputVolume := by
  let W (x : ι → InputPoint) (d : ι → Bool) := if d a then 0 else w x
  have hDa : Measurable (fun xd : (ι → InputPoint) × (ι → Bool) ↦ xd.2 a) :=
    (measurable_pi_apply a).comp measurable_snd
  have hW : Measurable (Function.uncurry W) := Measurable.ite
    (hDa (measurableSet_singleton true))
    measurable_const (hw.comp measurable_fst)
  rw [lintegral_exchangeFillingNativeRouting_observable θ hθ hPhysical U hU W hW]
  have hTerm (d : ι → Bool) : Measurable (fun x ↦
      ENNReal.ofReal (exchangeScreenAssignmentAmplitude (fun b ↦ θ b x) d ^ 2) *
        ENNReal.ofReal (‖U x‖ ^ 2) * W x d) := by
    apply (ENNReal.measurable_ofReal.comp ((measurable_screeningAmplitude θ hθ d).pow_const 2)).mul
      (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)) |>.mul
    exact hW.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ι → InputPoint ↦ d)))
  rw [← lintegral_finsetSum _ (fun d _ ↦ hTerm d)]
  apply lintegral_congr
  intro x
  calc
    _ = ∑ d : ι → Bool, (ENNReal.ofReal (‖U x‖ ^ 2) * w x) *
        ENNReal.ofReal (if d a then 0 else exchangeScreenAssignmentAmplitude (fun b ↦ θ b x) d ^ 2) := by
      apply Finset.sum_congr rfl
      intro d _
      cases hd : d a <;> simp [hd, W, mul_assoc, mul_comm, mul_left_comm]
    _ = _ := by
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split <;> positivity),
        sum_exchangeScreenAssignmentAmplitude_retained]

end
end BoseEinstein
