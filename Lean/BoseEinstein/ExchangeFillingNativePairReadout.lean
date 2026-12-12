import BoseEinstein.ExchangeFillingNativeDiscardReadout

/-! Two-label reduction of the native pair interaction readout. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

open private swapAt measurePreserving_swapAt from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private exchangeFillingChartSwap exchangeFillingChartCos exchangeFillingChartSin
  from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private exchangeFillingNativeChartStep_coefficients from BoseEinstein.ExchangeFillingNativeDiscardReadout

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))
local notation "outputVolume" => Measure.pi fun _ : ι ↦ pointVolume

/-- The actual pointwise chart transform is measurable for measurable
joint input representatives. -/
theorem measurable_exchangeFillingPointwiseChartRotation {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : List ι) {U : (ι → Point) → ℂ} (hU : Measurable U) :
    Measurable (exchangeFillingPointwiseChartRotation o p H φ order U) := by
  let _ : IsFiniteMeasure (localExchangeSumVolume L M) := by unfold localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure pointVolume := by unfold exchangeFillingWithSpectatorMeasure; infer_instance
  have h := exchangeFillingNativeChartStep_coefficients o p hL hM φ hφ hSupport
  induction order with
  | nil => exact hU
  | cons a rest ih =>
    have hC : Measurable (fun z : ι → Point ↦ (exchangeFillingChartCos o p φ (z a) : ℂ)) :=
      Complex.measurable_ofReal.comp (h.2.2.1.comp (measurable_pi_apply a))
    have hD : Measurable (fun z : ι → Point ↦ (exchangeFillingChartSin o p φ (z a) : ℂ)) :=
      Complex.measurable_ofReal.comp (h.2.2.2.1.comp (measurable_pi_apply a))
    have hSwap := (measurePreserving_swapAt _ h.1 a).measurable
    exact (hC.mul ih).add (hD.mul (ih.comp hSwap))

set_option maxHeartbeats 1100000 in
/-- The physical readout of any nonnegative pair observable sees only
the two named coordinate rotations. Every spectator rotation is an
isometry for that weighted position expectation. -/
theorem lintegral_exchangeFillingNativeRotation_pair {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order other : List ι) (a b : ι)
    (hOrder : order.Perm (other ++ [a, b])) (ha : a ∉ other) (hb : b ∉ other)
    (U : (ι → Point) → ℂ) (hU : Measurable U)
    (w : Point × Point → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ order U z‖ ^ 2) *
      w (z a, z b) ∂outputVolume) =
      ∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ [a, b] U z‖ ^ 2) *
        w (z a, z b) ∂outputVolume := by
  let W (z : ι → Point) := w (z a, z b)
  let V := exchangeFillingPointwiseChartRotation o p H φ [a, b] U
  have hW : Measurable W := hw.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
  have hV : Measurable V := measurable_exchangeFillingPointwiseChartRotation o p hL hM φ hφ hSupport [a, b] hU
  have hInv (i : ι) (hi : i ∈ other) (z : ι → Point) :
      W (swapAt (exchangeFillingChartSwap o p H) i z) = W z := by
    have hIA : a ≠ i := fun h ↦ ha (h ▸ hi)
    have hIB : b ≠ i := fun h ↦ hb (h ▸ hi)
    simp only [W, swapAt, hIA, hIB, ite_false]
  have h := lintegral_exchangeFillingNativeRotation_weighted_of_order o p hL hM φ hφ hSupport
    other V hV W hW hInv
  rw [exchangeFillingPointwiseChartRotation_eq_of_perm o p H φ hOrder U, exchangeFillingPointwiseChartRotation,
    List.foldr_append]
  exact h

/-- Fixed total-number pair readout after the complete native rotation.
The two indicated labels may be moved first in the rotation order. -/
theorem lintegral_exchangeFillingNativeRotation_pair_of_nodup {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupport : Function.support φ ⊆ localHalfOpenCube 0 H)
    (order : List ι) (hOrder : order.Nodup) {a b : ι} (hab : a ≠ b) (ha : a ∈ order) (hb : b ∈ order)
    (U : (ι → Point) → ℂ) (hU : Measurable U)
    (w : Point × Point → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ order U z‖ ^ 2) *
      w (z a, z b) ∂outputVolume) =
      ∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ [a, b] U z‖ ^ 2) *
        w (z a, z b) ∂outputVolume := by
  let other := (order.erase a).erase b
  have hb' : b ∈ order.erase a := List.mem_erase_of_ne hab.symm |>.mpr hb
  have hApp : ([a, b] ++ other).Perm (other ++ [a, b]) := List.perm_append_comm
  have hPerm : order.Perm (other ++ [a, b]) :=
    (List.perm_cons_erase ha).trans (((List.perm_cons_erase hb').cons a).trans hApp)
  have hOutA : a ∉ other := fun h ↦ hOrder.not_mem_erase (List.mem_of_mem_erase h)
  have hOutB : b ∉ other := (hOrder.erase a).not_mem_erase
  exact lintegral_exchangeFillingNativeRotation_pair o p hL hM φ hφ hSupport order other a b
    hPerm hOutA hOutB U hU w hw

end
end BoseEinstein
