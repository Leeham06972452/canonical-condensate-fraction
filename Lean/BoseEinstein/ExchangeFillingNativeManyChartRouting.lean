import BoseEinstein.ExchangeFillingNativeManyChartCharge
import BoseEinstein.ExchangeFillingNativeRoutingIntegral

/-! Native screening with an independent retained and discarded copy for each auxiliary torus. -/

namespace BoseEinstein

/-- The physical torus and the independently indexed auxiliary input tori. -/
abbrev ExchangeFillingManyChartInputPoint (C : Type*) (L M : SideLength) :=
  Torus L ⊕ (C × Torus M)

namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology
noncomputable section

open private measurable_exchangeFillingNativeRoutingValue exchangeFillingNativeRoutingValue_tag
  exchangeFillingAmplitude_eq_zero_of_invalid exchangeFillingRouteBranch measurable_exchangeFillingRouteBranch
  from BoseEinstein.ExchangeFillingNativeRoutingWave
open private hasDerivAt_exchangeScreenAssignmentAmplitude from BoseEinstein.LocalExchangeScreeningKinetic

variable {C ι : Type*} {L M : SideLength}

local notation "InPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "RoutePoint" => InPoint ⊕ (C × Torus M)

/-- Forget only the discard flag, keeping the auxiliary torus index. -/
def forgetRoute : Point → InPoint
  | .inl x => .inl x
  | .inr (c, _, y) => .inr (c, y)

/-- The flag in the native position is true exactly on a discarded auxiliary coordinate. -/
def readRoute : Point → Bool
  | .inl _ => false
  | .inr (_, d, _) => d

/-- Insert a routing flag on an auxiliary position. Physical coordinates stay fixed. -/
def tagRoute (d : Bool) : InPoint → Point
  | .inl x => .inl x
  | .inr (c, y) => .inr (c, d, y)

/-- Physical number on the input ignores the identities of the auxiliary tori. -/
def inputPhysicalTag : InPoint → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

variable [Fintype ι]

/-- The actual screened wave on the independently tagged retained and discarded species. -/
def routingValue (θ : ι → (ι → InPoint) → ℝ) (U : (ι → InPoint) → ℂ) (z : ι → Point) : ℂ :=
  let x := fun i ↦ forgetRoute (z i)
  let d := fun i ↦ readRoute (z i)
  (exchangeScreenAssignmentAmplitude (fun a ↦ θ a x) d : ℂ) * U x

/-- The screen preserves fixed total physical particle number. -/
theorem routingValue_fixedPhysicalNumber (n : ℕ)
    (θ : ι → (ι → InPoint) → ℝ) (U : (ι → InPoint) → ℂ)
    (hNum : ∀ x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U x = 0)
    (z : ι → Point) (hz : localExchangePhysicalCount (physicalTag ∘ z) ≠ n) :
    routingValue θ U z = 0 := by
  have hTag : inputPhysicalTag ∘ (fun i ↦ forgetRoute (z i)) = physicalTag ∘ z := by
    funext i
    rcases h : z i with x | ⟨c, d, y⟩ <;>
      simp only [Function.comp_apply, h, inputPhysicalTag, physicalTag, forgetRoute, Sum.elim_inl, Sum.elim_inr]
  have h0 := hNum (fun i ↦ forgetRoute (z i)) (hTag ▸ hz)
  simp only [routingValue, h0, mul_zero]

section Volume

variable [MeasurableSpace C] [Fintype C]

/-- The sum of the position volumes of the independent auxiliary tori. -/
def auxiliaryVolume (C : Type*) [MeasurableSpace C] [Fintype C] (M : SideLength) : Measure (C × Torus M) :=
  ∑ c : C, (volume : Measure (Torus M)).map (fun y ↦ (c, y))

instance : IsFiniteMeasure (auxiliaryVolume C M) := by
  unfold auxiliaryVolume
  infer_instance

/-- The native one-label input volume. -/
def inputVolume (C : Type*) [MeasurableSpace C] [Fintype C] (L M : SideLength) :
    Measure (ExchangeFillingManyChartInputPoint C L M) :=
  exchangeFillingWithSpectatorMeasure (volume : Measure (Torus L)) (auxiliaryVolume C M)

instance : IsFiniteMeasure (inputVolume C L M) := by
  unfold inputVolume exchangeFillingWithSpectatorMeasure
  infer_instance

private def routingCoordinatesFun : Point → RoutePoint
  | .inl x => .inl (.inl x)
  | .inr (c, false, y) => .inl (.inr (c, y))
  | .inr (c, true, y) => .inr (c, y)

private def routingCoordinatesInv : RoutePoint → Point
  | .inl (.inl x) => .inl x
  | .inl (.inr (c, y)) => .inr (c, false, y)
  | .inr (c, y) => .inr (c, true, y)

private def routingCoordinates : Point ≃ᵐ RoutePoint where
  toFun := routingCoordinatesFun
  invFun := routingCoordinatesInv
  left_inv := by
    rintro (x | ⟨c, d, y⟩)
    · rfl
    · cases d <;> rfl
  right_inv := by
    rintro ((x | ⟨c, y⟩) | ⟨c, y⟩) <;> rfl
  measurable_toFun := by
    apply Measurable.sumElim (measurable_inl.comp measurable_inl)
    have hPair : Measurable (fun x : C × Bool × Torus M ↦ (x.1, x.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hFlag : MeasurableSet {x : C × Bool × Torus M | x.2.1 = true} :=
      (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
    have hMeas :
        Measurable (fun x : C × Bool × Torus M ↦
          if x.2.1 = true then (.inr (x.1, x.2.2) : RoutePoint) else .inl (.inr (x.1, x.2.2))) :=
      Measurable.ite hFlag (measurable_inr.comp hPair)
        ((measurable_inl.comp measurable_inr).comp hPair)
    convert hMeas using 1
    funext x
    rcases x with ⟨c, d, y⟩
    cases d <;> rfl
  measurable_invFun := Measurable.sumElim
    (Measurable.sumElim measurable_inl
      (measurable_inr.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))
    (measurable_inr.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))

local notation "routedVolume" =>
  exchangeFillingWithSpectatorMeasure (inputVolume C L M) (auxiliaryVolume C M)

set_option maxHeartbeats 1200000 in
private theorem measurePreserving_routingCoordinates :
    MeasurePreserving (routingCoordinates : Point ≃ᵐ RoutePoint) (pointVolume C L M) routedVolume := by
  let e : Point ≃ᵐ RoutePoint := routingCoordinates
  refine ⟨e.measurable, ?_⟩
  have hP : Measurable (Sum.inl : Torus L → Point) := measurable_inl
  have hA (c : C) : Measurable (fun y : Torus M ↦ (c, y)) := measurable_const.prodMk measurable_id
  have he₁ : e ∘ (Sum.inl : Torus L → Point) = Sum.inl ∘ Sum.inl := rfl
  have he₂ (c : C) : e ∘ auxiliaryPoint c false = Sum.inl ∘ Sum.inr ∘ (fun y ↦ (c, y)) := rfl
  have he₃ (c : C) : e ∘ auxiliaryPoint c true = Sum.inr ∘ (fun y ↦ (c, y)) := rfl
  change (pointVolume C L M).map e = routedVolume
  unfold pointVolume inputVolume exchangeFillingWithSpectatorMeasure auxiliaryVolume
  rw [Measure.map_add _ _ e.measurable, Measure.map_map e.measurable hP, he₁,
    Measure.map_finset_sum' e.measurable.aemeasurable]
  rw [Measure.map_add _ _ measurable_inl, Measure.map_map measurable_inl measurable_inl,
    Measure.map_finset_sum' measurable_inr.aemeasurable,
    Measure.map_finset_sum' measurable_inl.aemeasurable,
    Measure.map_finset_sum' measurable_inr.aemeasurable]
  simp_rw [Measure.map_add _ _ e.measurable,
    Measure.map_map e.measurable (measurable_auxiliaryPoint _ false),
    Measure.map_map e.measurable (measurable_auxiliaryPoint _ true), he₂, he₃,
    Measure.map_map measurable_inr (hA _),
    Measure.map_map measurable_inl (measurable_inr.comp (hA _)), Finset.sum_add_distrib]
  abel

omit [Fintype C] in
private theorem routingValue_eq_routingCoordinates
    (θ : ι → (ι → InPoint) → ℝ) (U : (ι → InPoint) → ℂ) (z : ι → Point) :
    routingValue θ U z = exchangeFillingNativeRoutingValue θ U
      (fun i ↦ (routingCoordinates : Point ≃ᵐ RoutePoint) (z i)) := by
  have hF : (fun i ↦ exchangeFillingForgetRoute ((routingCoordinates : Point ≃ᵐ RoutePoint) (z i))) =
      (fun i ↦ forgetRoute (z i)) := by
    funext i
    rcases h : z i with x | ⟨c, d, y⟩
    · rfl
    · cases d <;> rfl
  have hT : (fun i ↦ exchangeFillingReadRoute ((routingCoordinates : Point ≃ᵐ RoutePoint) (z i))) =
      (fun i ↦ readRoute (z i)) := by
    funext i
    rcases h : z i with x | ⟨c, d, y⟩
    · rfl
    · cases d <;> rfl
  unfold routingValue exchangeFillingNativeRoutingValue
  rw [hF, hT]

omit [Fintype C] in
theorem measurable_routingValue (θ : ι → (ι → InPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (U : (ι → InPoint) → ℂ) (hU : Measurable U) :
    Measurable (routingValue θ U) := by
  rw [show routingValue θ U = _ from funext (routingValue_eq_routingCoordinates θ U)]
  exact (measurable_exchangeFillingNativeRoutingValue θ hθ hU).comp
    (Measurable.of_eval fun i ↦ (routingCoordinates : Point ≃ᵐ RoutePoint).measurable.comp (measurable_pi_apply i))

private def routeBranch (d : ι → Bool) (x : ι → InPoint) : ι → Point :=
  fun i ↦ tagRoute (d i) (x i)

omit [Fintype ι] [Fintype C] in
private theorem measurable_routeBranch (d : ι → Bool) : Measurable (routeBranch d : (ι → InPoint) → (ι → Point)) := by
  apply Measurable.of_eval
  intro i
  have hTag : Measurable (tagRoute (C := C) (L := L) (M := M) (d i)) := by
    change Measurable (Sum.elim Sum.inl (fun y : C × Torus M ↦ (Sum.inr (y.1, d i, y.2) : Point)))
    exact Measurable.sumElim measurable_inl (measurable_inr.comp
      (measurable_fst.prodMk ((measurable_const : Measurable (fun _ : C × Torus M ↦ d i)).prodMk measurable_snd)))
  exact hTag.comp (measurable_pi_apply i)

local notation "ν" => Measure.pi (fun _ : ι ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : ι ↦ pointVolume C L M)

omit [Fintype C] [MeasurableSpace C] [Fintype ι] in
private theorem genericTag_eq (d : Bool) (x : InPoint) :
    routingCoordinatesInv (exchangeFillingTagRoute d x) = tagRoute d x := by
  cases x with
  | inl x => cases d <;> rfl
  | inr y => rcases y with ⟨c, y⟩; cases d <;> rfl

set_option maxHeartbeats 1100000 in
private theorem routedVolume_pi [DecidableEq ι] :
    μ = ∑ d : ι → Bool, (Measure.restrict ν (exchangeFillingValidRoute d)).map (routeBranch d) := by
  classical
  let e : Point ≃ᵐ RoutePoint := routingCoordinates
  let f (z : ι → RoutePoint) : ι → Point := fun i ↦ e.symm (z i)
  have hf : MeasurePreserving f (Measure.pi (fun _ : ι ↦ routedVolume)) μ :=
    measurePreserving_pi _ _ (fun _ ↦ (measurePreserving_routingCoordinates (C := C) (L := L) (M := M)).symm _)
  have hV : Measure.pi (fun _ : ι ↦ routedVolume) =
      ∑ d : ι → Bool, (Measure.restrict ν (exchangeFillingValidRoute d)).map (exchangeFillingRouteBranch d) :=
    exchangeFillingRoutedVolume_pi (volume : Measure (Torus L)) (auxiliaryVolume C M)
  rw [← hf.map_eq, hV, Measure.map_finset_sum' hf.measurable.aemeasurable]
  apply Finset.sum_congr rfl
  intro d _
  rw [Measure.map_map hf.measurable (measurable_exchangeFillingRouteBranch d)]
  congr 2
  funext x i
  exact genericTag_eq (d i) (x i)

end Volume

/-- Shift one Cartesian component of an input point within its own torus. -/
def inputShiftPoint (j : Fin 3) (t : ℝ) : InPoint → InPoint
  | .inl x => .inl (x + exchangeTorusShift L j t)
  | .inr (c, y) => .inr (c, y + exchangeTorusShift M j t)

variable [DecidableEq ι]

/-- Shift one labelled input coordinate and keep all species tags. -/
def inputShiftAt (a : ι) (j : Fin 3) (t : ℝ) (x : ι → InPoint) : ι → InPoint :=
  Function.update x a (inputShiftPoint j t (x a))

/-- Directional differentiability on the input Cartesian covers of the independent tori. -/
def InputDirectionallyDifferentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι) (j : Fin 3) (U : (ι → InPoint) → E) : Prop :=
  ∀ x, DifferentiableAt ℝ (fun t ↦ U (inputShiftAt a j t x)) 0

/-- The genuine directional derivative on the input labels, used for amplitudes and angles. -/
def inputDirectionalDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι) (j : Fin 3) (U : (ι → InPoint) → E) (x : ι → InPoint) : E :=
  deriv (fun t ↦ U (inputShiftAt a j t x)) 0

omit [Fintype ι] in
private theorem inputShiftAt_zero (a : ι) (j : Fin 3) (x : ι → InPoint) :
    inputShiftAt a j 0 x = x := by
  unfold inputShiftAt
  cases h : x a <;> simp [h, inputShiftPoint]

omit [Fintype ι] in
theorem measurable_inputDirectionalDerivative [MeasurableSpace C] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (a : ι) (j : Fin 3) {U : (ι → InPoint) → E} (hU : Measurable U)
    (hDiff : InputDirectionallyDifferentiable a j U) :
    Measurable (inputDirectionalDerivative a j U) := by
  let f (t : ℝ) (x : ι → InPoint) := U (inputShiftAt a j t x)
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ))
    (f := fun t x ↦ t⁻¹ • (f t x - f 0 x))
  · intro t
    have hf (r : ℝ) : Measurable (f r) := by
      apply hU.comp
      apply Measurable.of_eval
      intro i
      by_cases hi : i = a
      · subst i
        simp only [inputShiftAt, Function.update_self]
        have hShift : Measurable (inputShiftPoint (C := C) (L := L) (M := M) j r) :=
          Measurable.sumElim (measurable_inl.comp (measurable_id.add_const _))
            (measurable_inr.comp (measurable_fst.prodMk (measurable_snd.add_const _)))
        exact hShift.comp (measurable_pi_apply a)
      · simp only [inputShiftAt, Function.update_of_ne hi]
        exact measurable_pi_apply i
    exact (measurable_const : Measurable (fun _ : ι → InPoint ↦ t⁻¹)).smul ((hf t).sub (hf 0))
  · rw [tendsto_pi_nhds]
    intro x
    simpa only [f, zero_add, inputDirectionalDerivative] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hDiff x).hasDerivAt

omit [Fintype ι] in
private theorem inputShiftAt_forgetRoute (a : ι) (j : Fin 3) (t : ℝ) (z : ι → Point) :
    (fun i ↦ forgetRoute (Function.update z a (shiftPoint j t (z a)) i)) =
      inputShiftAt a j t (fun i ↦ forgetRoute (z i)) := by
  funext i
  by_cases hi : i = a
  · subst i
    simp only [Function.update_self, inputShiftAt]
    rcases h : z a with x | ⟨c, d, y⟩ <;> rfl
  · simp only [inputShiftAt, Function.update_of_ne hi]

omit [Fintype ι] in
private theorem readRoute_shift (a : ι) (j : Fin 3) (t : ℝ) (z : ι → Point) :
    (fun i ↦ readRoute (Function.update z a (shiftPoint j t (z a)) i)) = fun i ↦ readRoute (z i) := by
  funext i
  by_cases hi : i = a
  · subst i
    simp only [Function.update_self]
    rcases h : z a with x | ⟨c, d, y⟩ <;> rfl
  · simp only [Function.update_of_ne hi]

private theorem routingValue_shift (θ : ι → (ι → InPoint) → ℝ) (U : (ι → InPoint) → ℂ)
    (a : ι) (j : Fin 3) (z : ι → Point) (t : ℝ) :
    routingValue θ U (Function.update z a (shiftPoint j t (z a))) =
      (exchangeScreenAssignmentAmplitude
        (fun b ↦ θ b (inputShiftAt a j t (fun i ↦ forgetRoute (z i)))) (fun i ↦ readRoute (z i)) : ℂ) *
        U (inputShiftAt a j t (fun i ↦ forgetRoute (z i))) := by
  unfold routingValue
  rw [inputShiftAt_forgetRoute, readRoute_shift]

/-- The native screening wave has genuine torus derivatives in each input direction. -/
theorem directionallyDifferentiable_routingValue (θ : ι → (ι → InPoint) → ℝ) (U : (ι → InPoint) → ℂ)
    (a : ι) (j : Fin 3) (hθ : ∀ b, InputDirectionallyDifferentiable a j (θ b))
    (hU : InputDirectionallyDifferentiable a j U) :
    DirectionallyDifferentiable a j (routingValue θ U) := by
  intro z
  let x := fun i ↦ forgetRoute (z i)
  let d := fun i ↦ readRoute (z i)
  simp only [routingValue_shift]
  have hA := hasDerivAt_exchangeScreenAssignmentAmplitude
    (fun b t ↦ θ b (inputShiftAt a j t x)) (fun b ↦ inputDirectionalDerivative a j (θ b) x)
    0 (fun b ↦ (hθ b x).hasDerivAt) d
  exact ((Complex.ofRealCLM.differentiableAt.comp 0 hA.differentiableAt).mul (hU x))

omit [Fintype ι] in
private theorem inputShiftAt_valid (a : ι) (j : Fin 3) (t : ℝ)
    (x : ι → InPoint) (d : ι → Bool) :
    inputShiftAt a j t x ∈ exchangeFillingValidRoute d ↔ x ∈ exchangeFillingValidRoute d := by
  unfold exchangeFillingValidRoute
  rw [mem_univ_pi, mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i = a
  · subst i
    cases d a
    · simp
    · rcases h : x a with y | ⟨c, y⟩ <;> simp [inputShiftAt, inputShiftPoint, h]
  · simp only [inputShiftAt, Function.update_of_ne hi]

omit [Fintype ι] in
private theorem routeBranch_shift (a : ι) (j : Fin 3) (t : ℝ) (x : ι → InPoint) (d : ι → Bool) :
    Function.update (routeBranch d x) a (shiftPoint j t (routeBranch d x a)) =
      routeBranch d (inputShiftAt a j t x) := by
  funext i
  by_cases hi : i = a
  · subst i
    rcases hx : x a with y | ⟨c, y⟩ <;> simp [routeBranch, inputShiftAt, shiftPoint, inputShiftPoint, tagRoute, hx]
  · simp only [inputShiftAt, routeBranch, Function.update_of_ne hi]

section ScreeningKinetic

variable [MeasurableSpace C] [Fintype C]

local notation "ν" => Measure.pi (fun _ : ι ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : ι ↦ pointVolume C L M)

omit [Fintype C] [DecidableEq ι] in
theorem routingValue_tagRoute (θ : ι → (ι → InPoint) → ℝ) (U : (ι → InPoint) → ℂ)
    (d : ι → Bool) {x : ι → InPoint} (hx : x ∈ exchangeFillingValidRoute d) :
    routingValue θ U (routeBranch d x) = (exchangeScreenAssignmentAmplitude (fun b ↦ θ b x) d : ℂ) * U x := by
  let e : Point ≃ᵐ RoutePoint := routingCoordinates
  rw [routingValue_eq_routingCoordinates]
  have hE : (fun i ↦ e (routeBranch d x i)) = exchangeFillingRouteBranch d x := by
    funext i
    change e (tagRoute (d i) (x i)) = exchangeFillingTagRoute (d i) (x i)
    rw [← genericTag_eq, show routingCoordinatesInv = e.symm from rfl, e.apply_symm_apply]
  change exchangeFillingNativeRoutingValue θ U (fun i ↦ e (routeBranch d x i)) = _
  rw [hE, exchangeFillingNativeRoutingValue_tag θ d U hx]

private def routeScalar (θ : ι → (ι → InPoint) → ℝ) (U : (ι → InPoint) → ℂ)
    (d : ι → Bool) (x : ι → InPoint) : ℂ :=
  exchangeScreenAssignmentAmplitude (fun b ↦ θ b x) d • U x

omit [Fintype C] in
private theorem routingDeriv_eq_valid (θ : ι → (ι → InPoint) → ℝ) (U : (ι → InPoint) → ℂ)
    (a : ι) (j : Fin 3) (d : ι → Bool) {x : ι → InPoint} (hx : x ∈ exchangeFillingValidRoute d) :
    directionalDerivative a j (routingValue θ U) (routeBranch d x) =
      inputDirectionalDerivative a j (routeScalar θ U d) x := by
  unfold directionalDerivative inputDirectionalDerivative
  apply congrArg (fun f : ℝ → ℂ ↦ deriv f 0)
  funext t
  rw [routeBranch_shift a j t x d, routingValue_tagRoute θ U d ((inputShiftAt_valid a j t x d).mpr hx)]
  exact Complex.real_smul.symm

omit [Fintype C] [MeasurableSpace C] in
private theorem routingDeriv_eq_zero_of_invalid (θ : ι → (ι → InPoint) → ℝ) (U : (ι → InPoint) → ℂ)
    (a : ι) (j : Fin 3) (d : ι → Bool)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    {x : ι → InPoint} (hx : x ∉ exchangeFillingValidRoute d) :
    inputDirectionalDerivative a j (routeScalar θ U d) x = 0 := by
  unfold inputDirectionalDerivative
  have he : (fun t ↦ routeScalar θ U d (inputShiftAt a j t x)) = fun _ ↦ 0 := by
    funext t
    have hBad := fun h ↦ hx ((inputShiftAt_valid a j t x d).mp h)
    simp only [routeScalar, exchangeFillingAmplitude_eq_zero_of_invalid θ hPhysical d hBad, zero_smul]
  rw [he, deriv_const]

set_option maxHeartbeats 1500000 in
/-- The actual native screening increases each directional kinetic energy by exactly
the input expectation of the squared derivatives of the screening angles. -/
theorem lintegral_directionalKinetic_routing
    (θ : ι → (ι → InPoint) → ℝ) (hθ : ∀ b, Measurable (θ b))
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (ι → InPoint) → ℂ) (hU : Measurable U)
    (a : ι) (j : Fin 3) (hDiffθ : ∀ b, InputDirectionallyDifferentiable a j (θ b))
    (hDiffU : InputDirectionallyDifferentiable a j U) :
    (∫⁻ z, ENNReal.ofReal (‖directionalDerivative a j (routingValue θ U) z‖ ^ 2) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (‖inputDirectionalDerivative a j U x‖ ^ 2 +
        (∑ b, inputDirectionalDerivative a j (θ b) x ^ 2) * ‖U x‖ ^ 2) ∂ν := by
  let K (z : ι → Point) := ENNReal.ofReal (‖directionalDerivative a j (routingValue θ U) z‖ ^ 2)
  let J (d : ι → Bool) (x : ι → InPoint) :=
    ENNReal.ofReal (‖inputDirectionalDerivative a j (routeScalar θ U d) x‖ ^ 2)
  have hK : Measurable K := ENNReal.measurable_ofReal.comp ((measurable_directionalDerivative a j
    (measurable_routingValue θ hθ U hU) (directionallyDifferentiable_routingValue θ U a j hDiffθ hDiffU)).norm.pow_const 2)
  have hBranch (d : ι → Bool) (x : ι → InPoint) :
      J d x = (exchangeFillingValidRoute d).indicator (fun x ↦ K (routeBranch d x)) x := by
    by_cases hx : x ∈ exchangeFillingValidRoute d
    · rw [indicator_of_mem hx, show K (routeBranch d x) = J d x from
        congrArg (fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ 2)) (routingDeriv_eq_valid θ U a j d hx)]
    · simp [J, indicator_of_notMem hx, routingDeriv_eq_zero_of_invalid θ U a j d hPhysical hx]
  have hJ (d : ι → Bool) : Measurable (J d) := by
    rw [show J d = _ from funext (hBranch d)]
    exact (hK.comp (measurable_routeBranch d)).indicator (measurableSet_exchangeFillingValidRoute d)
  have hMap (d : ι → Bool) : (∫⁻ z, K z ∂(Measure.restrict ν (exchangeFillingValidRoute d)).map (routeBranch d)) =
      ∫⁻ x, J d x ∂ν := by
    rw [lintegral_map hK (measurable_routeBranch d), ← lintegral_indicator (measurableSet_exchangeFillingValidRoute d)]
    exact lintegral_congr (fun x ↦ (hBranch d x).symm)
  have hPoint (x : ι → InPoint) : (∑ d, J d x) = ENNReal.ofReal (‖inputDirectionalDerivative a j U x‖ ^ 2 +
        (∑ b, inputDirectionalDerivative a j (θ b) x ^ 2) * ‖U x‖ ^ 2) := by
    have h := sum_deriv_exchangeScreenRoutedWave_norm_sq
      (fun b t ↦ θ b (inputShiftAt a j t x)) (fun b ↦ inputDirectionalDerivative a j (θ b) x)
      (fun t ↦ U (inputShiftAt a j t x)) 0 (inputDirectionalDerivative a j U x)
      (hDiffU x).hasDerivAt (fun b ↦ (hDiffθ b x).hasDerivAt)
    rw [inputShiftAt_zero] at h
    unfold J
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    exact congrArg ENNReal.ofReal h
  change (∫⁻ z, K z ∂μ) = _
  rw [routedVolume_pi, lintegral_finsetSum_measure]
  simp_rw [hMap]
  rw [← lintegral_finsetSum _ (fun d _ ↦ hJ d)]
  exact lintegral_congr hPoint

end ScreeningKinetic
end
end ExchangeFillingNativeChartFamily
end BoseEinstein
