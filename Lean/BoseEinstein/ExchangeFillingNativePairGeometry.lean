import BoseEinstein.ExchangeFillingNativePairReadout
import BoseEinstein.ExchangeFillingBoundedInteractionWave

/-! Native pair potential and mixed-screen cancellation on actual routed positions. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

open private exchangeFillingChartSwap exchangeFillingChartCos exchangeFillingChartSin
  from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private exchangeOneBodyCosine exchangeOneBodySignedSine from BoseEinstein.ExchangeFillingOneBodyWave
open private swapAt from BoseEinstein.ExchangeFillingCoordinateRotationWave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "InputPoint" => Torus L ⊕ Torus M
local notation "Point" => ExchangeFillingChartPoint L M M

/-- The same-species bounded interaction measured at the actual output
positions. Discarded positions carry no potential. -/
def exchangeFillingNativePairPotential (v : BoundedRepulsion) : Point → Point → ℝ
  | .inl (.inl x), .inl (.inl y) => v.periodize L (x - y)
  | .inl (.inr x), .inl (.inr y) => v.periodize M (x - y)
  | _, _ => 0

theorem exchangeFillingNativePairPotential_nonneg (v : BoundedRepulsion) (x y : Point) :
    0 ≤ exchangeFillingNativePairPotential v x y := by
  cases x with
  | inl x =>
    cases y with
    | inl y => cases x <;> cases y <;> simp [exchangeFillingNativePairPotential, v.periodize_nonneg]
    | inr _ => cases x <;> exact (le_rfl : (0 : ℝ) ≤ 0)
  | inr _ => exact (le_rfl : (0 : ℝ) ≤ 0)

private theorem measurable_exchangeFillingNativePairPotential (v : BoundedRepulsion) :
    Measurable (Function.uncurry (exchangeFillingNativePairPotential (L := L) (M := M) v)) := by
  let isL : Point → Bool := Sum.elim (Sum.elim (fun _ ↦ true) (fun _ ↦ false)) (fun _ ↦ false)
  let isM : Point → Bool := Sum.elim (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) (fun _ ↦ false)
  let zL : Point → Torus L := Sum.elim (Sum.elim id (fun _ ↦ 0)) (fun _ ↦ 0)
  let zM : Point → Torus M := Sum.elim (Sum.elim (fun _ ↦ 0) id) (fun _ ↦ 0)
  have hL : Measurable isL := (measurable_const.sumElim measurable_const).sumElim measurable_const
  have hM : Measurable isM := (measurable_const.sumElim measurable_const).sumElim measurable_const
  have hzL : Measurable zL := (measurable_id.sumElim measurable_const).sumElim measurable_const
  have hzM : Measurable zM := (measurable_const.sumElim measurable_id).sumElim measurable_const
  let f (z : Point × Point) :=
    if isL z.1 = true ∧ isL z.2 = true then v.periodize L (zL z.1 - zL z.2)
    else if isM z.1 = true ∧ isM z.2 = true then v.periodize M (zM z.1 - zM z.2) else 0
  have hPred {b : Point → Bool} (hb : Measurable b) :
      MeasurableSet {z : Point × Point | b z.1 = true ∧ b z.2 = true} :=
    (measurable_fst (hb (measurableSet_singleton true))).inter
      (measurable_snd (hb (measurableSet_singleton true)))
  have hf : Measurable f := Measurable.ite (hPred hL)
    ((v.measurable_periodize L).comp ((hzL.comp measurable_fst).sub (hzL.comp measurable_snd)))
    (Measurable.ite (hPred hM)
      ((v.measurable_periodize M).comp ((hzM.comp measurable_fst).sub (hzM.comp measurable_snd))) measurable_const)
  suffices hEq : f = Function.uncurry (exchangeFillingNativePairPotential v) from hEq ▸ hf
  funext z
  obtain ⟨x, y⟩ := z
  cases x with
  | inl x => cases x <;> cases y with
      | inl y => cases y <;> simp [f, isL, isM, zL, zM, Function.uncurry, exchangeFillingNativePairPotential]
      | inr y => simp [f, isL, isM, zL, zM, Function.uncurry, exchangeFillingNativePairPotential]
  | inr x => simp [f, isL, isM, Function.uncurry, exchangeFillingNativePairPotential]

/-- A completed native mixed or same-auxiliary test annihilates the
entire actual routed component with that auxiliary label retained. -/
theorem exchangeFillingNativeRoutedScreen_zero_of_complete
    (ζ : (Fin 3 → ℝ) → ℝ) (r : ℝ) (screenAux : Bool) (U : (ι → InputPoint) → ℂ)
    (z : ι → Point) (a i : ι) {y : Torus M} (ha : z a = Sum.inl (Sum.inr y)) (hi : i ≠ a)
    (hComplete : exchangeFillingNativePairScreen o p ζ r screenAux y (exchangeFillingForgetRoute (z i)) = 1) :
    exchangeFillingNativeRoutingValue (exchangeFillingNativeScreenAngle o p ζ r screenAux) U z = 0 := by
  let x (j : ι) := exchangeFillingForgetRoute (z j)
  let d (j : ι) := exchangeFillingReadRoute (z j)
  let θ := exchangeFillingNativeScreenAngle (ι := ι) o p ζ r screenAux
  have hxa : x a = Sum.inr y := by rw [show x a = exchangeFillingForgetRoute (z a) from rfl, ha]; rfl
  have hda : d a = false := by rw [show d a = exchangeFillingReadRoute (z a) from rfl, ha]; rfl
  have hCos := cos_exchangeFillingNativeScreenAngle_eq_zero o p hxa hi hComplete
  have hz := exchangeScreenAssignmentAmplitude_eq_zero (fun j ↦ θ j x) d a hda hCos
  change (exchangeScreenAssignmentAmplitude (fun j ↦ θ j x) d : ℂ) * U x = 0
  rw [hz, Complex.ofReal_zero, zero_mul]

/-- The bounded output pair energy is a genuine two-coordinate
expectation of the fully rotated native wave. One may evaluate it after
only the two rotations of those labels. -/
theorem lintegral_exchangeFillingNativeBoundedPair_eq_twoLabels {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupp : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : List ι) (hOrder : order.Nodup) {a b : ι} (hab : a ≠ b) (ha : a ∈ order) (hb : b ∈ order)
    (U : (ι → Point) → ℂ) (hU : Measurable U) (v : BoundedRepulsion) :
    let μ := Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure
      (localExchangeSumVolume L M) (volume : Measure (Torus M))
    (∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ order U z‖ ^ 2) *
      ENNReal.ofReal (exchangeFillingNativePairPotential v (z a) (z b)) ∂μ) =
      ∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ [a, b] U z‖ ^ 2) *
        ENNReal.ofReal (exchangeFillingNativePairPotential v (z a) (z b)) ∂μ :=
  lintegral_exchangeFillingNativeRotation_pair_of_nodup o p hL hM φ hφ hSupp order hOrder hab ha hb U hU
    (fun z ↦ ENNReal.ofReal (exchangeFillingNativePairPotential v z.1 z.2))
    (ENNReal.measurable_ofReal.comp (measurable_exchangeFillingNativePairPotential v))

end
end BoseEinstein
