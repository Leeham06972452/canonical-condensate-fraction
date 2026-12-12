import BoseEinstein.ExchangeFillingParametricChartWave
import BoseEinstein.ExchangeFillingOneBodyWave
import BoseEinstein.CanonicalExchangeCollarGeometry

/-! The native one-coordinate chart formula preserves jointly smooth waves. -/

namespace BoseEinstein

open Set
noncomputable section

open private exchangeOneBodyCosine exchangeOneBodySignedSine
  from BoseEinstein.ExchangeFillingOneBodyWave

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiff_exchangeFilling_chartTransfer (L M : SideLength)
    (o : Torus L) (p : Torus M) {H δ : ℝ} (hδ : 0 < δ) (hH : H ≤ L.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (V : E → Torus M → ℂ)
    (hV : ContDiff ℝ smoothOrder (fun z : E × (Fin 3 → ℝ) ↦
      V z.1 (localExchangeProject M p z.2))) :
    ContDiff ℝ smoothOrder (fun z : E × (Fin 3 → ℝ) ↦
      (Real.sin (localExchangeAngle L o φ (localExchangeProject L o z.2)) : ℂ) *
        V z.1 (localExchangeTransport L M o p (localExchangeProject L o z.2))) := by
  let χ (x : Fin 3 → ℝ) : ℂ := Real.sin (φ x)
  have hχ : ContDiff ℝ smoothOrder χ := Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hφ)
  have hχSupport : Function.support χ ⊆ localExchangeInset H δ := by
    intro x hx
    apply hSupport
    intro hzero
    apply hx
    simp [χ, hzero]
  exact contDiff_exchangeFilling_chartPayload L o hδ hH hχ hχSupport hV

set_option maxHeartbeats 800000 in
/-- On the physical branch, the native exchange formula is smooth in the
position and all lifted spectator coordinates. -/
theorem contDiff_exchangeFilling_chartRotation_inl (L M : SideLength)
    (o : Torus L) (p : Torus M) {H δ : ℝ} (hδ : 0 < δ) (hH : H ≤ L.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (U : E → Torus L ⊕ Torus M → ℂ)
    (hUL : ContDiff ℝ smoothOrder (fun z : E × (Fin 3 → ℝ) ↦
      U z.1 (Sum.inl (localExchangeProject L o z.2))))
    (hUM : ContDiff ℝ smoothOrder (fun z : E × (Fin 3 → ℝ) ↦
      U z.1 (Sum.inr (localExchangeProject M p z.2)))) :
    ContDiff ℝ smoothOrder (fun z : E × (Fin 3 → ℝ) ↦
      let x : Torus L ⊕ Torus M := Sum.inl (localExchangeProject L o z.2)
      (exchangeOneBodyCosine L M o p φ x : ℂ) * U z.1 x +
        (exchangeOneBodySignedSine L M o p φ x : ℂ) * U z.1 (localExchangeSwap L M o p H x)) := by
  have hAngle := contDiff_localExchangeAngle_project L o hδ hH hφ hSupport
  have hc := Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (hAngle.comp
    (contDiff_snd : ContDiff ℝ smoothOrder (Prod.snd : E × (Fin 3 → ℝ) → _))))
  have h := (hc.mul hUL).add
    (contDiff_exchangeFilling_chartTransfer L M o p hδ hH hφ hSupport
      (fun y x ↦ U y (Sum.inr x)) hUM)
  convert h using 1
  funext z
  dsimp [exchangeOneBodyCosine, exchangeOneBodySignedSine, Function.comp_def]
  by_cases hz : localExchangeProject L o z.2 ∈ localExchangeCell L o H
  · rw [localExchangeSwap_inl_of_mem L M o p hz]
  · have h0 := localExchangeAngle_eq_zero_of_notMem L o hδ hSupport hz
    simp [h0]

set_option maxHeartbeats 800000 in
/-- On the auxiliary branch the same regularity holds with the negative
sign of the sine term in the native exchange formula. -/
theorem contDiff_exchangeFilling_chartRotation_inr (L M : SideLength)
    (o : Torus L) (p : Torus M) {H δ : ℝ} (hδ : 0 < δ) (hH : H ≤ M.val)
    {φ : (Fin 3 → ℝ) → ℝ} (hφ : ContDiff ℝ smoothOrder φ)
    (hSupport : Function.support φ ⊆ localExchangeInset H δ)
    (U : E → Torus L ⊕ Torus M → ℂ)
    (hUL : ContDiff ℝ smoothOrder (fun z : E × (Fin 3 → ℝ) ↦
      U z.1 (Sum.inl (localExchangeProject L o z.2))))
    (hUM : ContDiff ℝ smoothOrder (fun z : E × (Fin 3 → ℝ) ↦
      U z.1 (Sum.inr (localExchangeProject M p z.2)))) :
    ContDiff ℝ smoothOrder (fun z : E × (Fin 3 → ℝ) ↦
      let x : Torus L ⊕ Torus M := Sum.inr (localExchangeProject M p z.2)
      (exchangeOneBodyCosine L M o p φ x : ℂ) * U z.1 x +
        (exchangeOneBodySignedSine L M o p φ x : ℂ) * U z.1 (localExchangeSwap L M o p H x)) := by
  have hAngle := contDiff_localExchangeAngle_project M p hδ hH hφ hSupport
  have hc := Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (hAngle.comp
    (contDiff_snd : ContDiff ℝ smoothOrder (Prod.snd : E × (Fin 3 → ℝ) → _))))
  have h := (hc.mul hUM).sub
    (contDiff_exchangeFilling_chartTransfer M L p o hδ hH hφ hSupport
      (fun y x ↦ U y (Sum.inl x)) hUL)
  convert h using 1
  funext z
  dsimp [exchangeOneBodyCosine, exchangeOneBodySignedSine, Function.comp_def]
  by_cases hz : localExchangeProject M p z.2 ∈ localExchangeCell M p H
  · rw [localExchangeSwap_inr_of_mem L M o p hz, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  · have h0 := localExchangeAngle_eq_zero_of_notMem M p hδ hSupport hz
    simp [h0]

end
end BoseEinstein
