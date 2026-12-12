import BoseEinstein.ExchangeFillingNativeAuxGradient

/-! The actual Stage B rotation preserves the discarded position observables. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

open private swapAt measurePreserving_swapAt involutive_swapAt
  from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private exchangeFillingChartSwap exchangeFillingChartCos exchangeFillingChartSin
  from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private exchangeOneBodyCoefficients from BoseEinstein.ExchangeFillingOneBodyWave
open private measurePreserving_exchangeFillingSpectatorSwap involutive_exchangeFillingSpectatorSwap
  from BoseEinstein.ExchangeFillingSpectatorRotationWave
open private measurable_exchangeFillingNativeRoutingValue from BoseEinstein.ExchangeFillingNativeRoutingWave
open private measurable_screeningAmplitude from BoseEinstein.ExchangeFillingScreeningIsometryWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "InputPoint" => Torus L ⊕ Torus M
local notation "Point" => ExchangeFillingChartPoint L M M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))
local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦ pointVolume

private theorem norm_sq_twoCyclePair (c d : ℝ) (hUnit : c ^ 2 + d ^ 2 = 1) (u v : ℂ) :
    ‖(c : ℂ) * u + (d : ℂ) * v‖ ^ 2 + ‖(c : ℂ) * v - (d : ℂ) * u‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (u.re ^ 2 + u.im ^ 2 + v.re ^ 2 + v.im ^ 2) * hUnit

private theorem lintegral_twoCyclePair_weighted {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (S : X → X) (hS : MeasurePreserving S μ μ) (hInv : Function.Involutive S)
    (c d : X → ℝ) (hc : Measurable c) (hd : Measurable d)
    (hEven : ∀ x, c (S x) = c x) (hOdd : ∀ x, d (S x) = -d x)
    (hUnit : ∀ x, c x ^ 2 + d x ^ 2 = 1)
    (U : X → ℂ) (hU : Measurable U) (w : X → ℝ≥0∞) (hw : Measurable w) (hW : ∀ x, w (S x) = w x) :
    (∫⁻ x, ENNReal.ofReal (‖(c x : ℂ) * U x + (d x : ℂ) * U (S x)‖ ^ 2) * w x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * w x ∂μ := by
  let V (x : X) := (c x : ℂ) * U x + (d x : ℂ) * U (S x)
  let A (x : X) := ENNReal.ofReal (‖V x‖ ^ 2) * w x
  let B (x : X) := ENNReal.ofReal (‖U x‖ ^ 2) * w x
  have hV : Measurable V := ((Complex.measurable_ofReal.comp hc).mul hU).add
    ((Complex.measurable_ofReal.comp hd).mul (hU.comp hS.measurable))
  have hA : Measurable A := (ENNReal.measurable_ofReal.comp (hV.norm.pow_const 2)).mul hw
  have hB : Measurable B := (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)).mul hw
  have hPt (x : X) : A x + A (S x) = B x + B (S x) := by
    have h : ‖V x‖ ^ 2 + ‖V (S x)‖ ^ 2 = ‖U x‖ ^ 2 + ‖U (S x)‖ ^ 2 := by
      unfold V
      rw [hEven, hOdd, hInv, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
      exact norm_sq_twoCyclePair (c x) (d x) (hUnit x) (U x) (U (S x))
    unfold A B
    rw [hW, ← add_mul, ← add_mul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), h]
  have hInt := lintegral_congr hPt (μ := μ)
  rw [lintegral_add_left hA, lintegral_add_left hB, hS.lintegral_comp hA, hS.lintegral_comp hB] at hInt
  change (∫⁻ x, A x ∂μ) = ∫⁻ x, B x ∂μ
  rw [← two_mul, ← two_mul] at hInt
  exact ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) |>.mp hInt

private theorem exchangeFillingNativeChartStep_coefficients {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ) (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H) :
    let S := exchangeFillingChartSwap (D := M) o p H
    let c := exchangeFillingChartCos (D := M) o p φ
    let d := exchangeFillingChartSin (D := M) o p φ
    MeasurePreserving S pointVolume pointVolume ∧ Function.Involutive S ∧
      Measurable c ∧ Measurable d ∧ (∀ x, c (S x) = c x) ∧ (∀ x, d (S x) = -d x) ∧
      (∀ x, c x ^ 2 + d x ^ 2 = 1) := by
  dsimp only
  have h := exchangeOneBodyCoefficients L M o p hL hM φ hφ hSupport
  refine ⟨measurePreserving_exchangeFillingSpectatorSwap volume _
    (measurePreserving_localExchangeSwap L M o p hL hM),
    involutive_exchangeFillingSpectatorSwap _ (localExchangeSwap_involutive L M o p hL hM),
    h.1.sumElim measurable_const, h.2.1.sumElim measurable_const, ?_, ?_, ?_⟩
  · intro x
    cases x
    · exact h.2.2.1 _
    · rfl
  · intro x
    cases x
    · exact h.2.2.2.1 _
    · exact (neg_zero).symm
  · intro x
    cases x
    · exact h.2.2.2.2 _
    · change (1 : ℝ) ^ 2 + 0 ^ 2 = 1
      norm_num

set_option maxHeartbeats 1100000 in
/-- Any measurable position observable unchanged by the chart swaps
has exactly the same expectation after Stage B. -/
theorem lintegral_exchangeFillingNativeRotation_weighted_of_order {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : List ι) (U : (ι → Point) → ℂ) (hU : Measurable U)
    (w : (ι → Point) → ℝ≥0∞) (hw : Measurable w)
    (hW : ∀ a ∈ order, ∀ z, w (swapAt (exchangeFillingChartSwap o p H) a z) = w z) :
    (∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ order U z‖ ^ 2) * w z ∂outputVolume) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * w z ∂outputVolume := by
  let S := exchangeFillingChartSwap (D := M) o p H
  let c := exchangeFillingChartCos (D := M) o p φ
  let d := exchangeFillingChartSin (D := M) o p φ
  have h := exchangeFillingNativeChartStep_coefficients o p hL hM φ hφ hSupport
  let _ : IsFiniteMeasure (localExchangeSumVolume L M) := by unfold localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure pointVolume := by unfold exchangeFillingWithSpectatorMeasure; infer_instance
  have hStep (a : ι) (V : (ι → Point) → ℂ) (hV : Measurable V)
      (hAw : ∀ z, w (swapAt S a z) = w z) :
      Measurable (exchangeFillingPointwiseChartStep o p H φ a V) ∧
      (∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartStep o p H φ a V z‖ ^ 2) * w z ∂outputVolume) =
        ∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * w z ∂outputVolume := by
    let T := swapAt S a
    have hT := measurePreserving_swapAt S h.1 a
    have hc : Measurable (fun z : ι → Point ↦ c (z a)) := h.2.2.1.comp (measurable_pi_apply a)
    have hd : Measurable (fun z : ι → Point ↦ d (z a)) := h.2.2.2.1.comp (measurable_pi_apply a)
    have hAt (z : ι → Point) : T z a = S (z a) := by simp [T, swapAt]
    refine ⟨((Complex.measurable_ofReal.comp hc).mul hV).add
      ((Complex.measurable_ofReal.comp hd).mul (hV.comp hT.measurable)), ?_⟩
    exact lintegral_twoCyclePair_weighted T hT (involutive_swapAt S h.2.1 a) _ _ hc hd
      (fun z ↦ (hAt z).symm ▸ h.2.2.2.2.1 (z a)) (fun z ↦ (hAt z).symm ▸ h.2.2.2.2.2.1 (z a))
      (fun z ↦ h.2.2.2.2.2.2 (z a)) V hV w hw hAw
  have hAll (order : List ι) (hOrder : ∀ a ∈ order, ∀ z, w (swapAt S a z) = w z) :
      Measurable (exchangeFillingPointwiseChartRotation o p H φ order U) ∧
      (∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ order U z‖ ^ 2) * w z ∂outputVolume) =
        ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * w z ∂outputVolume := by
    induction order with
    | nil => exact ⟨hU, rfl⟩
    | cons a rest ih =>
      have hRest := ih (fun b hb ↦ hOrder b (List.mem_cons_of_mem a hb))
      have hC := hStep a (exchangeFillingPointwiseChartRotation o p H φ rest U) hRest.1
        (hOrder a List.mem_cons_self)
      exact ⟨hC.1, hC.2.trans hRest.2⟩
  exact (hAll order hW).2

/-- An observable invariant under every coordinate swap has exactly the
same expectation after a native rotation of any list of labels. -/
theorem lintegral_exchangeFillingNativeRotation_weighted {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : List ι) (U : (ι → Point) → ℂ) (hU : Measurable U)
    (w : (ι → Point) → ℝ≥0∞) (hw : Measurable w)
    (hW : ∀ a z, w (swapAt (exchangeFillingChartSwap o p H) a z) = w z) :
    (∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ order U z‖ ^ 2) * w z ∂outputVolume) =
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * w z ∂outputVolume :=
  lintegral_exchangeFillingNativeRotation_weighted_of_order o p hL hM φ hφ hSupport order U hU w hw
    (fun a _ ↦ hW a)

set_option maxHeartbeats 1250000 in
/-- A routed label contributes the weighted discarded observable with
exactly its squared sine probability. -/
theorem lintegral_exchangeFillingNativeRouting_discardedObservable
    (θ : ι → (ι → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → InputPoint) → ℂ) (hU : Measurable U) (a : ι)
    (w : (ι → InputPoint) → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ z : ι → Point, ENNReal.ofReal (‖exchangeFillingNativeRoutingValue θ U z‖ ^ 2) *
      (if exchangeFillingReadRoute (z a) then w (fun i ↦ exchangeFillingForgetRoute (z i)) else 0)
      ∂outputVolume) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * w x * ENNReal.ofReal (Real.sin (θ a x) ^ 2) ∂inputVolume := by
  let W (x : ι → InputPoint) (d : ι → Bool) := if d a then w x else 0
  have hDa : Measurable (fun xd : (ι → InputPoint) × (ι → Bool) ↦ xd.2 a) :=
    (measurable_pi_apply a).comp measurable_snd
  have hW : Measurable (Function.uncurry W) := Measurable.ite
    (hDa (measurableSet_singleton true)) (hw.comp measurable_fst) measurable_const
  rw [lintegral_exchangeFillingNativeRouting_observable θ hθ hPhysical U hU W hW]
  have hTerm (d : ι → Bool) : Measurable (fun x ↦
      ENNReal.ofReal (exchangeScreenAssignmentAmplitude (fun b ↦ θ b x) d ^ 2) *
        ENNReal.ofReal (‖U x‖ ^ 2) * W x d) :=
    (((ENNReal.measurable_ofReal.comp ((measurable_screeningAmplitude θ hθ d).pow_const 2)).mul
      (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2))).mul
      (hW.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ι → InputPoint ↦ d)))))
  rw [← lintegral_finsetSum _ (fun d _ ↦ hTerm d)]
  apply lintegral_congr
  intro x
  calc
    _ = ∑ d : ι → Bool, (ENNReal.ofReal (‖U x‖ ^ 2) * w x) *
        ENNReal.ofReal (if d a then exchangeScreenAssignmentAmplitude (fun b ↦ θ b x) d ^ 2 else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      cases hd : d a <;> simp [hd, W, mul_assoc, mul_comm, mul_left_comm]
    _ = _ := by
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split <;> positivity)]
      simp_rw [exchangeScreenAssignmentAmplitude_sq, sum_cuttingLabelProbability_fixed]

set_option maxHeartbeats 1200000 in
/-- After the actual native L² rotation, a bounded or unbounded
nonnegative weight on one discarded position still reads exactly the
original sine-squared probability of discarding it. -/
theorem lintegral_exchangeFillingNativeJointDiscardedObservable
    {H : ℝ} (hL : H ≤ L.val) (hM : H ≤ M.val) (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H) (order : List ι)
    (θ : ι → (ι → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (u : Lp ℂ 2 inputVolume) (U : (ι → InputPoint) → ℂ)
    (hU : Measurable U) (hu : u =ᵐ[inputVolume] U) (a : ι)
    (w : Torus M → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ z : ι → Point,
      ENNReal.ofReal (‖exchangeFillingNativeJointRotation o p hL hM θ hθ hPhysical φ hφ hSupport order u z‖ ^ 2) *
        Sum.elim (fun _ ↦ 0) w (z a) ∂outputVolume) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * Sum.elim (fun _ ↦ 0) w (x a) *
        ENNReal.ofReal (Real.sin (θ a x) ^ 2) ∂inputVolume := by
  let V := exchangeFillingNativeRoutingValue θ U
  let W (z : ι → Point) := Sum.elim (fun _ ↦ 0) w (z a)
  let W' (x : ι → InputPoint) := Sum.elim (fun _ ↦ 0) w (x a)
  have hWM : Measurable W := (measurable_const.sumElim hw).comp (measurable_pi_apply a)
  have hWM' : Measurable W' := (measurable_const.sumElim hw).comp (measurable_pi_apply a)
  have hW b (z : ι → Point) : W (swapAt (exchangeFillingChartSwap o p H) b z) = W z := by
    by_cases hb : a = b
    · subst b
      simp only [W, swapAt, ite_true]
      cases z a <;> rfl
    · simp only [W, swapAt, hb, ite_false]
  have hTag (z : ι → Point) : W z =
      if exchangeFillingReadRoute (z a) then W' (fun i ↦ exchangeFillingForgetRoute (z i)) else 0 := by
    cases hz : z a <;> simp [W, W', hz, exchangeFillingReadRoute, exchangeFillingForgetRoute]
  have hNative := exchangeFillingNativeJointRotation_ae o p hL hM θ hθ hPhysical φ hφ hSupport order u U hu
  calc
    _ = ∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ order V z‖ ^ 2) * W z ∂outputVolume := by
      exact lintegral_congr_ae (hNative.mono fun z h ↦ congrArg (fun q : ℂ ↦ ENNReal.ofReal (‖q‖ ^ 2) * W z) h)
    _ = ∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * W z ∂outputVolume :=
      lintegral_exchangeFillingNativeRotation_weighted o p hL hM φ hφ hSupport order V
        (measurable_exchangeFillingNativeRoutingValue θ hθ hU) W hWM hW
    _ = _ := by
      simp_rw [hTag]
      exact lintegral_exchangeFillingNativeRouting_discardedObservable θ hθ hPhysical U hU a W' hWM'

end
end BoseEinstein
