import BoseEinstein.ExchangeFillingNativeOneLabelIntegral
import BoseEinstein.ExchangeFillingNativeRoutingKinetic

/-! Global kinetic identity for native screening, integrated on the original product measures. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

open private exchangeFillingNativeRoutingValue_tag exchangeFillingAmplitude_eq_zero_of_invalid
  from BoseEinstein.ExchangeFillingNativeRoutingWave

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "InputPoint" => Torus L ⊕ Torus M
local notation "OutputPoint" => ExchangeFillingChartPoint L M M
local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦
  exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M) (volume : Measure (Torus M))

/-- Cartesian shift in the original species of one labelled input. -/
def exchangeFillingInputShiftAt (a : ι) (j : Fin 3) (t : ℝ) (x : ι → InputPoint) : ι → InputPoint :=
  Function.update x a (Sum.map (fun y ↦ y + exchangeTorusShift L j t)
    (fun y ↦ y + exchangeTorusShift M j t) (x a))

/-- Directional derivative of an input position wave on its native
Cartesian torus coordinate. -/
def exchangeFillingInputDirectionalDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι) (j : Fin 3) (U : (ι → InputPoint) → E) (x : ι → InputPoint) : E :=
  deriv (fun t ↦ U (exchangeFillingInputShiftAt a j t x)) 0

omit [Fintype ι] in
private theorem exchangeFillingInputShiftAt_valid (a : ι) (j : Fin 3) (t : ℝ)
    (x : ι → InputPoint) (d : ι → Bool) :
    exchangeFillingInputShiftAt a j t x ∈ exchangeFillingValidRoute d ↔ x ∈ exchangeFillingValidRoute d := by
  unfold exchangeFillingValidRoute
  rw [mem_univ_pi, mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i = a
  · subst i
    cases d a
    · simp
    · cases hx : x a <;> simp [exchangeFillingInputShiftAt, hx]
  · simp only [exchangeFillingInputShiftAt, Function.update_of_ne hi]

omit [Fintype ι] in
private theorem exchangeFillingTagRoute_shiftAt (a : ι) (j : Fin 3) (t : ℝ)
    (x : ι → InputPoint) (d : ι → Bool) :
    exchangeFillingShiftAt a j t (fun i ↦ exchangeFillingTagRoute (d i) (x i)) =
      fun i ↦ exchangeFillingTagRoute (d i) (exchangeFillingInputShiftAt a j t x i) := by
  funext i
  by_cases hi : i = a
  · subst i
    cases hd : d a <;> cases hx : x a <;> simp [exchangeFillingShiftAt, exchangeFillingInputShiftAt,
      exchangeFillingShiftPoint, exchangeFillingTagRoute, hd, hx]
  · simp only [exchangeFillingShiftAt, exchangeFillingInputShiftAt, Function.update_of_ne hi]

omit [DecidableEq ι] in
private theorem exists_exchangeFillingInputProject_lift (x : InputPoint) :
    ∃ (s : Bool) (z : Fin 3 → ℝ), exchangeFillingInputProject o p s z = x := by
  cases x with
  | inl x => exact ⟨false, localExchangeLift L o x, by simp [exchangeFillingInputProject]⟩
  | inr y => exact ⟨true, localExchangeLift M p y, by simp [exchangeFillingInputProject]⟩

private theorem exchangeFillingInputDirectionalDerivative_hasDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ι) (j : Fin 3) (U : (ι → InputPoint) → E)
    (hU : ∀ s : ι → Bool, ContDiff ℝ smoothOrder
      (fun Z : ι → Fin 3 → ℝ ↦ U (fun i ↦ exchangeFillingInputProject o p (s i) (Z i))))
    (x : ι → InputPoint) :
    HasDerivAt (fun t ↦ U (exchangeFillingInputShiftAt a j t x))
      (exchangeFillingInputDirectionalDerivative a j U x) 0 := by
  choose s z h using fun i : ι ↦ exists_exchangeFillingInputProject_lift o p (x i)
  let Z (t : ℝ) (i : ι) := Function.update z a (z a + t • (Pi.single j 1 : Fin 3 → ℝ)) i
  have hZ : ContDiff ℝ smoothOrder Z := by
    apply contDiff_pi.2
    intro i
    by_cases hi : i = a
    · subst i
      simp only [Z, Function.update_self]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    · simp only [Z, Function.update_of_ne hi]
      exact contDiff_const
  have hEq : (fun t ↦ U (exchangeFillingInputShiftAt a j t x)) =
      (fun t ↦ U (fun i ↦ exchangeFillingInputProject o p (s i) (Z t i))) := by
    funext t
    apply congrArg U
    funext i
    by_cases hi : i = a
    · subst i
      simp only [exchangeFillingInputShiftAt, Function.update_self, Z]
      rw [← h a]
      cases s a <;> simp [exchangeFillingInputProject, exchangeTorusShift, localExchangeProject,
        localTorusPositionProject_add, add_right_comm]
    · simp only [exchangeFillingInputShiftAt, Function.update_of_ne hi, Z, h]
  have hComp : ContDiff ℝ smoothOrder (fun t ↦ U (fun i ↦ exchangeFillingInputProject o p (s i) (Z t i))) :=
    (hU s).comp hZ
  rw [← hEq] at hComp
  exact (hComp.differentiable (by simp) 0).hasDerivAt

private def exchangeFillingRouteScalar (θ : ι → (ι → InputPoint) → ℝ) (U : (ι → InputPoint) → ℂ)
    (d : ι → Bool) (x : ι → InputPoint) : ℂ :=
  exchangeScreenAssignmentAmplitude (fun b ↦ θ b x) d • U x

private theorem exchangeFillingNativeRouteDeriv_eq (θ : ι → (ι → InputPoint) → ℝ)
    (U : (ι → InputPoint) → ℂ) (a : ι) (j : Fin 3) (d : ι → Bool)
    {x : ι → InputPoint} (hx : x ∈ exchangeFillingValidRoute d) :
    exchangeFillingDirectionalDerivative a j (exchangeFillingNativeRoutingValue θ U)
      (fun i ↦ exchangeFillingTagRoute (d i) (x i)) =
      exchangeFillingInputDirectionalDerivative a j (exchangeFillingRouteScalar θ U d) x := by
  unfold exchangeFillingDirectionalDerivative exchangeFillingInputDirectionalDerivative
  congr 1
  funext t
  rw [exchangeFillingTagRoute_shiftAt a j t x d,
    exchangeFillingNativeRoutingValue_tag θ d U ((exchangeFillingInputShiftAt_valid a j t x d).mpr hx)]
  exact Complex.real_smul.symm

private theorem exchangeFillingRouteDeriv_eq_zero_of_invalid (θ : ι → (ι → InputPoint) → ℝ)
    (U : (ι → InputPoint) → ℂ) (a : ι) (j : Fin 3) (d : ι → Bool)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    {x : ι → InputPoint} (hx : x ∉ exchangeFillingValidRoute d) :
    exchangeFillingInputDirectionalDerivative a j (exchangeFillingRouteScalar θ U d) x = 0 := by
  unfold exchangeFillingInputDirectionalDerivative
  have hEq : (fun t ↦ exchangeFillingRouteScalar θ U d (exchangeFillingInputShiftAt a j t x)) = fun _ ↦ 0 := by
    funext t
    have hBad := fun h ↦ hx ((exchangeFillingInputShiftAt_valid a j t x d).mp h)
    unfold exchangeFillingRouteScalar
    rw [exchangeFillingAmplitude_eq_zero_of_invalid θ hPhysical d hBad, zero_smul]
  rw [hEq, deriv_const]

set_option maxHeartbeats 1250000 in
/-- The full native screening derivative energy is input kinetic energy
plus the exact screening-angle cost on the actual input product measure. -/
theorem lintegral_exchangeFillingNativeRoutingKinetic
    (θ : ι → (ι → InputPoint) → ℝ) (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → InputPoint) → ℂ) (hU : ExchangeFillingInputSmooth o p U) (a : ι) (j : Fin 3) :
    (∫⁻ z, ENNReal.ofReal (‖exchangeFillingDirectionalDerivative a j
      (exchangeFillingNativeRoutingValue θ U) z‖ ^ 2) ∂outputVolume) =
      ∫⁻ x, ENNReal.ofReal (‖exchangeFillingInputDirectionalDerivative a j U x‖ ^ 2 +
        (∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2) * ‖U x‖ ^ 2) ∂inputVolume := by
  let D := exchangeFillingNativeRoutingValue θ U
  let K (z : ι → OutputPoint) := ENNReal.ofReal (‖exchangeFillingDirectionalDerivative a j D z‖ ^ 2)
  let J (d : ι → Bool) (x : ι → InputPoint) := ENNReal.ofReal
    (‖exchangeFillingInputDirectionalDerivative a j (exchangeFillingRouteScalar θ U d) x‖ ^ 2)
  have hD : ExchangeFillingChartSmooth o p p D := exchangeFillingNativeRoutingValue_smooth o p hθ hU
  have hK : Measurable K :=
    ENNReal.measurable_ofReal.comp ((measurable_exchangeFillingDirectionalDerivative o p hD a j).norm.pow_const 2)
  let T (d : ι → Bool) (x : ι → InputPoint) := fun i ↦ exchangeFillingTagRoute (d i) (x i)
  have hT (d : ι → Bool) : Measurable (T d) := Measurable.of_eval fun i ↦
    (measurable_exchangeFillingTagRoute (d i)).comp (measurable_pi_apply i)
  have hBranch (d : ι → Bool) (x : ι → InputPoint) : J d x =
      (exchangeFillingValidRoute d).indicator (fun x ↦ K (T d x)) x := by
    by_cases h : x ∈ exchangeFillingValidRoute d
    · rw [indicator_of_mem h]
      exact congrArg (fun w ↦ ENNReal.ofReal (‖w‖ ^ 2))
        (exchangeFillingNativeRouteDeriv_eq θ U a j d h).symm
    · rw [indicator_of_notMem h]
      simp only [J, exchangeFillingRouteDeriv_eq_zero_of_invalid θ U a j d hPhysical h, norm_zero,
        zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]
  have hJ (d : ι → Bool) : Measurable (J d) := by
    rw [show J d = (exchangeFillingValidRoute d).indicator (fun x ↦ K (T d x)) from funext (hBranch d)]
    exact (hK.comp (hT d)).indicator (measurableSet_exchangeFillingValidRoute d)
  have hMap (d : ι → Bool) :
      (∫⁻ z, K z ∂((inputVolume).restrict (exchangeFillingValidRoute d)).map (T d)) =
        ∫⁻ x, J d x ∂inputVolume := by
    rw [lintegral_map hK (hT d), ← lintegral_indicator (measurableSet_exchangeFillingValidRoute d)]
    exact lintegral_congr (fun x ↦ (hBranch d x).symm)
  have hPoint (x : ι → InputPoint) :
      (∑ d, J d x) = ENNReal.ofReal (‖exchangeFillingInputDirectionalDerivative a j U x‖ ^ 2 +
        (∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2) * ‖U x‖ ^ 2) := by
    have hU' := exchangeFillingInputDirectionalDerivative_hasDeriv o p a j U hU x
    have hθ' b := exchangeFillingInputDirectionalDerivative_hasDeriv o p a j (θ b) (fun s ↦ hθ s b) x
    have h := sum_deriv_exchangeScreenRoutedWave_norm_sq
      (fun b t ↦ θ b (exchangeFillingInputShiftAt a j t x))
      (fun b ↦ exchangeFillingInputDirectionalDerivative a j (θ b) x)
      (fun t ↦ U (exchangeFillingInputShiftAt a j t x)) 0
      (exchangeFillingInputDirectionalDerivative a j U x) hU' hθ'
    have h0 : exchangeFillingInputShiftAt a j 0 x = x := by
      unfold exchangeFillingInputShiftAt
      cases hx : x a <;> simp [hx]
    rw [h0] at h
    unfold J
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    exact congrArg ENNReal.ofReal h
  change (∫⁻ z, K z ∂outputVolume) = _
  have hVol : outputVolume = ∑ d : ι → Bool, ((inputVolume).restrict (exchangeFillingValidRoute d)).map (T d) :=
    exchangeFillingRoutedVolume_pi (volume : Measure (Torus L)) (volume : Measure (Torus M))
  rw [hVol, lintegral_finsetSum_measure]
  simp_rw [hMap]
  rw [← lintegral_finsetSum _ (fun d _ ↦ hJ d)]
  exact lintegral_congr hPoint

end
end BoseEinstein
