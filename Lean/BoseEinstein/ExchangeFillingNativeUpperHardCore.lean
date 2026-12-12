import BoseEinstein.ExchangeFillingNativeHardCoreOccupation
import BoseEinstein.ExchangeFillingNativeUpperInteraction

/-! Global physical hard-core support of the upper ideal exchange. -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "InputPoint" => Torus L ⊕ Torus M
local notation "inputVolume" => Measure.pi fun _ : ι ↦ localExchangeSumVolume L M
local notation "outputVolume" => Measure.pi fun _ : ι ↦ exchangeFillingWithSpectatorMeasure
  (localExchangeSumVolume L M) (volume : Measure (Torus M))

/-- The forbidden-distance indicator only on physical pairs. -/
def exchangeFillingPhysicalHardCorePair (d : ℝ) : Point → Point → ℝ≥0∞ :=
  exchangeFillingRetainedPairWeight (fun x y ↦ if torusDistance L x y ≤ d then 1 else 0) (fun _ _ ↦ 0)

set_option maxHeartbeats 1800000 in
/-- Ideal auxiliary inputs create no forbidden physical hard-core pairs
in the actual upper output. The physical input is the only support premise. -/
theorem exchangeFillingCanonicalUpperIdealJoint_physicalHardCore_ae {K d r : ℝ}
    (hK : 0 < K) (hL : 5 * K ≤ L.val) (hM : 5 * K ≤ M.val) (hr : 0 < r)
    (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (hRange : 3 * r ≤ K / 4) (hdr : d ≤ 2 * r)
    (order : List ι) (hOrder : order.Nodup) (hAll : ∀ a, a ∈ order)
    (u : Lp ℂ 2 inputVolume) (U : (ι → InputPoint) → ℂ) (hU : Measurable U) (hu : u =ᵐ[inputVolume] U)
    (hCore : ∀ᵐ x ∂inputVolume, ∀ a b, a ≠ b →
      exchangeFillingPhysicalHardCorePair d (.inl (x a)) (.inl (x b)) ≠ 0 → u x = 0) :
    let V := exchangeFillingCanonicalUpperIdealJoint o p hK hL hM hr hrL hrM order u
    ∀ᵐ z ∂outputVolume, ∀ a b, a ≠ b → exchangeFillingPhysicalHardCorePair d (z a) (z b) ≠ 0 → V z = 0 := by
  intro V
  let w (x y : Torus L) := if torusDistance L x y ≤ d then (1 : ℝ≥0∞) else 0
  have hw : Measurable (Function.uncurry w) :=
    Measurable.ite (measurableSet_le (continuous_torusDistance L).measurable measurable_const)
      measurable_const measurable_const
  have hNear (x y : Torus L) (h : w x y ≠ 0) : torusDistance L x y ≤ d := by
    by_contra hFar
    exact h (by simp [w, hFar])
  refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ ?_
  by_cases hab : a = b
  · exact ae_of_all _ fun _ h ↦ (h hab).elim
  have hEq := lintegral_exchangeFillingCanonicalUpperIdealJoint_physicalPair_eq o p hK hL hM hr hrL hrM
    hRange hdr w hw hNear order hOrder hab (hAll a) (hAll b) u U hU hu
  let c (x : Torus L) := Real.cos (localExchangeAngle L o (canonicalExchangeRotationAngle (5 * K) (K / 2) (3 * K / 2)) x)
  let s (x y : Torus L) := ENNReal.ofReal ((c x * c y) ^ 2) * w x y
  have hIn : (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) * exchangeFillingRetainedPairWeight s (fun _ _ ↦ 0)
      (.inl (x a)) (.inl (x b)) ∂inputVolume) = 0 := by
    trans (∫⁻ _ : ι → InputPoint, (0 : ℝ≥0∞) ∂inputVolume)
    swap
    · exact lintegral_zero
    apply lintegral_congr_ae
    filter_upwards [hCore] with x hx
    by_cases hOut : exchangeFillingPhysicalHardCorePair d (.inl (x a)) (.inl (x b)) = 0
    · have h0 : exchangeFillingRetainedPairWeight s (fun _ _ ↦ 0) (.inl (x a)) (.inl (x b)) = 0 := by
        rcases hA : x a with (y | y) <;> rcases hB : x b with (z | z) <;>
          try rfl
        try rw [hA] at hOut
        try rw [hB] at hOut
        change w y z = 0 at hOut
        change s y z = 0
        simp [s, hOut]
      rw [h0, mul_zero]
    · simp [hx a b hab hOut]
  have hOut : (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * exchangeFillingPhysicalHardCorePair d (z a) (z b) ∂outputVolume) = 0 :=
    hEq.trans hIn
  have hEval : Measurable (fun z : ι → Point ↦ (z a, z b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hM : Measurable (fun z : ι → Point ↦ exchangeFillingPhysicalHardCorePair d (z a) (z b)) :=
    (measurable_exchangeFillingRetainedPairWeight w (fun _ _ ↦ 0) hw measurable_const).comp hEval
  have hMeas : AEMeasurable (fun z ↦ ENNReal.ofReal (‖V z‖ ^ 2) *
      exchangeFillingPhysicalHardCorePair d (z a) (z b)) outputVolume :=
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((Lp.aestronglyMeasurable V).aemeasurable.norm.pow_const 2)).mul
      hM.aemeasurable
  filter_upwards [(lintegral_eq_zero_iff' hMeas).mp hOut] with z hz _ hBad
  have hZero := (mul_eq_zero.mp hz).resolve_right hBad
  have hN : ‖V z‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hZero
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (V z)])

end
end BoseEinstein
