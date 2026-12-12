import BoseEinstein.ExchangeFillingNativeManyChartPlateauFeatures

/-! Exact discarded particle counts of the actual simultaneous native exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private routedVolume_pi routeBranch measurable_routeBranch
  from BoseEinstein.ExchangeFillingNativeManyChartRouting
open private exchangeFillingAmplitude_eq_zero_of_invalid from BoseEinstein.ExchangeFillingNativeRoutingWave
open private measurable_screeningAmplitude from BoseEinstein.ExchangeFillingScreeningIsometryWave
open private measurable_readRoute' from BoseEinstein.ExchangeFillingNativeManyChartJointKinetic
open private coefficient destination sineCoefficient partner from BoseEinstein.ExchangeFillingNativeManyChartLabelled

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Label" => Fin (m + 1)
local notation "μ" => Measure.pi (fun _ : Label ↦ pointVolume C L M)
local notation "ν" => Measure.pi (fun _ : Label ↦ inputVolume C L M)

omit [DecidableEq C] [MeasurableSingletonClass C] in
set_option maxHeartbeats 1350000 in
/-- The exact Stage A discarded observable of a label is the original input
square magnitude weighted by the true sine-squared discard probability. -/
theorem lintegral_routingValue_discardedObservable
    (θ : Label → (Label → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a t, x a = Sum.inl t → θ a x = 0)
    (U : (Label → InputPoint) → ℂ) (hU : Measurable U) (a : Label)
    (w : (Label → InputPoint) → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ z, ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) *
      (if readRoute (z a) then w (fun i ↦ forgetRoute (z i)) else 0) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * w x * ENNReal.ofReal (Real.sin (θ a x) ^ 2) ∂ν := by
  let f (z : Label → Point) := fun i ↦ forgetRoute (z i)
  let g (z : Label → Point) := ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) * (if readRoute (z a) then w (f z) else 0)
  let K (d : Label → Bool) (x : Label → InputPoint) := (ENNReal.ofReal (‖U x‖ ^ 2) * w x) *
    ENNReal.ofReal (if d a then exchangeScreenAssignmentAmplitude (fun i ↦ θ i x) d ^ 2 else 0)
  have hf : Measurable f := Measurable.of_eval fun i ↦ measurable_forgetRoute.comp (measurable_pi_apply i)
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp ((measurable_routingValue θ hθ U hU).norm.pow_const 2)).mul
    (Measurable.ite ((measurable_readRoute'.comp (measurable_pi_apply a)) (measurableSet_singleton true))
      (hw.comp hf) measurable_const)
  have hK (d : Label → Bool) : Measurable (K d) := by
    cases hd : d a
    · simp [K, hd]
    · have hm : Measurable (fun x : Label → InputPoint ↦ ENNReal.ofReal (‖U x‖ ^ 2) * w x *
          ENNReal.ofReal (exchangeScreenAssignmentAmplitude (fun i ↦ θ i x) d ^ 2)) :=
        ((ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)).mul hw).mul
          (ENNReal.measurable_ofReal.comp ((measurable_screeningAmplitude θ hθ d).pow_const 2))
      simpa only [K, hd, ite_true] using hm
  change (∫⁻ z, g z ∂μ) = _
  calc
    _ = ∑ d : Label → Bool, ∫⁻ x, K d x ∂ν := by
      rw [routedVolume_pi, lintegral_finsetSum_measure]
      apply Finset.sum_congr rfl
      intro d _
      rw [lintegral_map hg (measurable_routeBranch d), ← lintegral_indicator (measurableSet_exchangeFillingValidRoute d)]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ exchangeFillingValidRoute d
      · rw [indicator_of_mem hx]
        have hForget : f (routeBranch d x) = x := by
          funext i
          change forgetRoute (tagRoute (d i) (x i)) = x i
          rcases x i with (_ | ⟨_, _⟩) <;> rfl
        have hRead : readRoute (routeBranch d x a) = d a := by
          change readRoute (tagRoute (d a) (x a)) = d a
          rcases ha : x a with (_ | ⟨_, _⟩)
          · have h := hx a (mem_univ a)
            cases hd : d a
            · rfl
            · simp [hd, ha] at h
          · rfl
        unfold g
        rw [hForget, hRead, routingValue_tagRoute θ U d hx, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
        cases hd : d a <;> simp [K, hd, mul_assoc, mul_comm]
      · rw [indicator_of_notMem hx]
        simp [K, exchangeFillingAmplitude_eq_zero_of_invalid θ hPhysical d hx]
    _ = _ := by
      rw [← lintegral_finsetSum _ (fun d _ ↦ hK d)]
      apply lintegral_congr
      intro x
      simp only [K, ← Finset.mul_sum]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split <;> positivity)]
      simp_rw [exchangeScreenAssignmentAmplitude_sq, sum_cuttingLabelProbability_fixed]

/-- The indicator of a discarded label in a particular actual chart. -/
def discardedChartFeature (c : C) : Point → ℕ
  | .inl _ => 0
  | .inr (d, b, _) => if d = c ∧ b = true then 1 else 0

/-- Membership in one independently tagged input auxiliary torus. -/
def inputAuxiliaryChartFeature (c : C) : InputPoint → ℕ
  | .inl _ => 0
  | .inr (d, _) => if d = c then 1 else 0

omit [Fintype C] in
private theorem measurable_discardedChartFeature (c : C) : Measurable (discardedChartFeature (L := L) (M := M) c) :=
  Measurable.sumElim measurable_const (Measurable.ite ((measurable_fst (measurableSet_singleton c)).inter
    ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))) measurable_const measurable_const)

omit [Fintype C] in
private theorem measurable_inputAuxiliaryChartFeature (c : C) : Measurable (inputAuxiliaryChartFeature (L := L) (M := M) c) :=
  Measurable.sumElim measurable_const (Measurable.ite (measurable_fst (measurableSet_singleton c)) measurable_const measurable_const)

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem discardedChartFeature_transition (c : C) (y : Point) (k : Option C) (hk : coefficient F k y ≠ 0) :
    discardedChartFeature c (destination F k y) = discardedChartFeature c y := by
  cases k with
  | none => rfl
  | some e =>
    rcases y with x | ⟨d, b, x⟩
    · simp [destination, partner, discardedChartFeature]
    · cases b
      · simp [destination, partner, discardedChartFeature]
      · exact (hk (by simp [coefficient, sineCoefficient])).elim

set_option maxHeartbeats 1600000 in
/-- Actual discarded number at each chart after both stages equals the
input label expectation of the squared sine probability in that chart. -/
theorem lintegral_jointValue_discardedChartNumber
    (θ : Label → (Label → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a y, x a = Sum.inl y → θ a x = 0)
    (U : (Label → InputPoint) → ℂ) (hU : Measurable U) (c : C) (a : Label) :
    (∫⁻ z, ENNReal.ofReal (‖F.jointValue θ U z‖ ^ 2) *
      (discardedChartFeature c (z a) : ℝ≥0∞) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * (inputAuxiliaryChartFeature c (x a) : ℝ≥0∞) *
        ENNReal.ofReal (Real.sin (θ a x) ^ 2) ∂ν := by
  let G (x : Label → ℕ) : ℝ := x a
  let w (x : Label → InputPoint) : ℝ≥0∞ := inputAuxiliaryChartFeature c (x a)
  have hW : Measurable w := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp
    ((measurable_inputAuxiliaryChartFeature c).comp (measurable_pi_apply a))
  have hRot := F.lintegral_rotate_feature (discardedChartFeature c) (discardedChartFeature c)
    (measurable_discardedChartFeature c) (F.discardedChartFeature_transition c) (routingValue θ U)
    (measurable_routingValue θ hθ U hU) G (measurable_of_countable G) (fun _ ↦ Nat.cast_nonneg _)
  have h : (∫⁻ z, ENNReal.ofReal (‖F.jointValue θ U z‖ ^ 2) * (discardedChartFeature c (z a) : ℝ≥0∞) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) * (discardedChartFeature c (z a) : ℝ≥0∞) ∂μ := by
    simpa only [G, ENNReal.ofReal_natCast, jointValue] using hRot
  refine h.trans ((lintegral_congr (fun z ↦ ?_)).trans (lintegral_routingValue_discardedObservable θ hθ hPhysical U hU a w hW))
  have hFeature (y : Point) : (discardedChartFeature c y : ℝ≥0∞) =
      if readRoute y then (inputAuxiliaryChartFeature c (forgetRoute y) : ℝ≥0∞) else 0 := by
    rcases y with x | ⟨d, b, x⟩
    · simp [discardedChartFeature, readRoute]
    · cases b <;> simp [discardedChartFeature, inputAuxiliaryChartFeature, readRoute, forgetRoute]
  rw [hFeature]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
