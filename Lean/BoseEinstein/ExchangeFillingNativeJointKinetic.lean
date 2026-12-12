import BoseEinstein.ExchangeFillingNativeRoutingIntegral

/-! Full native kinetic balance for screening followed by the chart rotation. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "InputPoint" => Torus L ⊕ Torus M
local notation "OutputPoint" => ExchangeFillingChartPoint L M M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))

/-- Physical labels are (false), auxiliary ones are (true). -/
def exchangeFillingInputPhysicalTag : InputPoint → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

/-- Creating discarded tags preserves total physical number in every
position component of the actual routed wave. -/
theorem exchangeFillingNativeRoutingValue_fixedPhysicalNumber
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (θ : ι → (ι → InputPoint) → ℝ) (U : (ι → InputPoint) → ℂ)
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n → U x = 0)
    (z : ι → OutputPoint)
    (hz : localExchangePhysicalCount (exchangeFillingPhysicalTag ∘ z) ≠ n) :
    exchangeFillingNativeRoutingValue θ U z = 0 := by
  let x (i : ι) := exchangeFillingForgetRoute (z i)
  have hTag : exchangeFillingInputPhysicalTag ∘ x = exchangeFillingPhysicalTag ∘ z := by
    funext i
    cases hi : z i with
    | inl y => cases y <;> simp [x, hi, Function.comp_apply, exchangeFillingInputPhysicalTag,
        exchangeFillingPhysicalTag, exchangeFillingForgetRoute]
    | inr y => simp [x, hi, Function.comp_apply, exchangeFillingInputPhysicalTag,
        exchangeFillingPhysicalTag, exchangeFillingForgetRoute]
  have h0 := hNum x (hTag ▸ hz)
  unfold exchangeFillingNativeRoutingValue
  change _ * U x = 0
  rw [h0, mul_zero]

/-- The joint native output has exact kinetic balance against the true
labelled product volumes. Screening charges every changed angle, and
rotation charges only the living amplitudes at the common coordinate. -/
theorem lintegral_exchangeFillingNativeJointKinetic {H δ : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val) (hδ : 0 < δ)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    {m : ℕ} (a : Fin (m + 1)) (j : Fin 3)
    (θ : Fin (m + 1) → (Fin (m + 1) → InputPoint) → ℝ)
    (hθ : ExchangeFillingScreenAnglesSmooth o p θ)
    (hPhysical : ∀ x a u, x a = Sum.inl u → θ a x = 0)
    (U : (Fin (m + 1) → InputPoint) → ℂ) (hU : ExchangeFillingInputSmooth o p U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (exchangeFillingInputPhysicalTag ∘ x) ≠ n → U x = 0)
    (order : List (Fin (m + 1))) (hOrder : order.Nodup) (ha : a ∈ order) :
    let μ := Measure.pi fun _ : Fin (m + 1) ↦ pointVolume
    let μ' := Measure.pi fun _ : Fin m ↦ pointVolume
    let μin := Measure.pi fun _ : Fin (m + 1) ↦ localExchangeSumVolume L M
    let V := exchangeFillingNativeRoutingValue θ U
    (∫⁻ x, ENNReal.ofReal (‖exchangeFillingDirectionalDerivative a j
      (exchangeFillingPointwiseChartRotation o p H φ order V) x‖ ^ 2) ∂μ) =
      (∫⁻ x, ENNReal.ofReal (‖exchangeFillingInputDirectionalDerivative a j U x‖ ^ 2 +
        (∑ b, exchangeFillingInputDirectionalDerivative a j (θ b) x ^ 2) * ‖U x‖ ^ 2) ∂μin) +
      ∫⁻ y, ∫⁻ z, exchangeFillingNativeAngularDensity o p φ a j V (a.insertNth (.inr 0) y) z
        ∂((volume : Measure (Fin 3 → ℝ)).restrict (localHalfOpenCube 0 H)) ∂μ' := by
  let V := exchangeFillingNativeRoutingValue θ U
  have hV : ExchangeFillingChartSmooth o p p V := exchangeFillingNativeRoutingValue_smooth o p hθ hU
  have hNumV := exchangeFillingNativeRoutingValue_fixedPhysicalNumber n θ U hNum
  have hRot := lintegral_exchangeFillingNativeRotationKinetic o p hL hM hδ hφ hSupport a j V hV n hNumV
    order hOrder ha
  dsimp only at hRot ⊢
  rw [hRot, lintegral_exchangeFillingNativeRoutingKinetic o p θ hθ hPhysical U hU a j]

end
end BoseEinstein
