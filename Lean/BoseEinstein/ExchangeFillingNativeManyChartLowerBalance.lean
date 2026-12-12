import BoseEinstein.ExchangeFillingNativeManyChartLowerMeasurable

/-! The physical and interacting auxiliary pair balance of simultaneous lower exchange. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal
noncomputable section

open private livePairWeight_comm from BoseEinstein.ExchangeFillingNativeManyChartLowerPairGeometry

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "I" => Fin (m + 1)
local notation "ν" => Measure.pi (fun _ : I ↦ inputVolume C L M)
local notation "μ" => Measure.pi (fun _ : I ↦ pointVolume C L M)

/-- Input pair weights ignore discard tags that are absent before screening. -/
def inputLivePairWeight (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (x y : InputPoint) : ℝ≥0∞ :=
  livePairWeight wL wM (tagRoute false x) (tagRoute false y)

/-- Stage A only attenuates true two-live-endpoint interactions. -/
theorem lintegral_routingValue_livePair_le
    (θ : I → (I → InputPoint) → ℝ) (hθ : ∀ a, Measurable (θ a))
    (hPhysical : ∀ x a y, x a = Sum.inl y → θ a x = 0)
    (U : (I → InputPoint) → ℂ) (hU : Measurable U) (a b : I)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hwL : Measurable (Function.uncurry wL)) (hwM : Measurable (Function.uncurry wM)) :
    (∫⁻ z, ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) * livePairWeight wL wM (z a) (z b) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * inputLivePairWeight wL wM (x a) (x b) ∂ν := by
  let W (x : I → InputPoint) := inputLivePairWeight wL wM (x a) (x b)
  have hTag : Measurable (tagRoute false : InputPoint → Point) := Measurable.sumElim measurable_inl
    (measurable_inr.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hPair : Measurable (fun x : I → InputPoint ↦ (tagRoute false (x a), tagRoute false (x b))) :=
    (hTag.comp (measurable_pi_apply a)).prodMk (hTag.comp (measurable_pi_apply b))
  have hW : Measurable W := (measurable_livePairWeight wL wM hwL hwM).comp hPair
  change _ ≤ ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * W x ∂ν
  rw [← lintegral_routingValue_forgetObservable θ hθ hPhysical U hU W hW]
  apply lintegral_mono
  intro z
  change ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) * livePairWeight wL wM (z a) (z b) ≤
    ENNReal.ofReal (‖routingValue θ U z‖ ^ 2) * inputLivePairWeight wL wM (forgetRoute (z a)) (forgetRoute (z b))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases z a with (x | ⟨c, (_ | _), x⟩) <;> rcases z b with (y | ⟨e, (_ | _), y⟩) <;>
    first | exact le_rfl | exact zero_le

set_option maxHeartbeats 1600000 in
/-- The full simultaneous native lower exchange decreases the combined
physical and all auxiliary short-range pair energies. -/
theorem lintegral_canonicalLower_joint_livePair_le {H K d r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalLower H K) (hd : d ≤ K / 2) (hdr : d ≤ 2 * r)
    {a b : I} (hab : a ≠ b) (order : List I) (hOrder : order.Nodup) (ha : a ∈ order) (hb : b ∈ order)
    (U : (I → InputPoint) → ℂ) (hU : Measurable U) (n : ℕ)
    (hNum : ∀ x, localExchangePhysicalCount (inputPhysicalTag ∘ x) ≠ n → U x = 0)
    (wL : Torus L → Torus L → ℝ≥0∞) (wM : Torus M → Torus M → ℝ≥0∞)
    (hwL : Measurable (Function.uncurry wL)) (hwM : Measurable (Function.uncurry wM))
    (hcL : ∀ x y, wL x y = wL y x) (hcM : ∀ x y, wM x y = wM y x)
    (hNearL : ∀ x y, wL x y ≠ 0 → torusDistance L x y ≤ d)
    (hNearM : ∀ x y, wM x y ≠ 0 → torusDistance M x y ≤ d)
    (hTransferL : ∀ (c : C) (x y : Torus L), localExchangeLift L (F.physicalOrigin c) x ∈ localExchangeInset H K →
      localExchangeLift L (F.physicalOrigin c) y ∈ localExchangeInset H K →
      wM (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) x)
        (localExchangeTransport L M (F.physicalOrigin c) (F.auxiliaryOrigin c) y) = wL x y)
    (hTransferM : ∀ (c : C) (x y : Torus M), localExchangeLift M (F.auxiliaryOrigin c) x ∈ localExchangeInset H K →
      localExchangeLift M (F.auxiliaryOrigin c) y ∈ localExchangeInset H K →
      wL (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) x)
        (localExchangeTransport M L (F.auxiliaryOrigin c) (F.physicalOrigin c) y) = wM x y) :
    let V := routingValue (F.lowerScreenAngle H K r) U
    (∫⁻ z, ENNReal.ofReal (‖F.rotate order V z‖ ^ 2) * livePairWeight wL wM (z a) (z b) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) * inputLivePairWeight wL wM (x a) (x b) ∂ν := by
  intro V
  let θ := F.lowerScreenAngle H K r (ι := I)
  have hθ (i : I) : Measurable (θ i) := F.measurable_lowerScreenAngle H K r i
  have hPhysical : ∀ x i y, x i = Sum.inl y → θ i x = 0 := fun x i y hy ↦ by unfold θ; rw [lowerScreenAngle, hy]
  have hV : Measurable V := measurable_routingValue θ hθ U hU
  refine (F.lintegral_pair_rotate_le hab order hOrder ha hb V hV (Function.uncurry (livePairWeight wL wM))
    (measurable_livePairWeight wL wM hwL hwM) ?_ ?_ ?_ ?_ ?_).trans
      (lintegral_routingValue_livePair_le θ hθ hPhysical U hU a b wL wM hwL hwM)
  · exact F.canonicalLower_livePair_cross_zero hK hr hF hd hdr wL wM hNearL hNearM U hab
  · intro z c hw hCoeff
    exact F.canonicalLower_livePair_cross_zero hK hr hF hd hdr wL wM hNearL hNearM U hab.symm z c
      (by rwa [livePairWeight_comm wL wM hcL hcM (z b) (z a)]) (by rwa [mul_comm])
  · exact F.canonicalLower_livePair_sameChart hK hF (by linarith) wL wM hNearL
  · exact F.canonicalLower_livePair_bothMove_pure hK hF wL wM V n (routingValue_fixedPhysicalNumber n θ U hNum) hab
  · exact F.canonicalLower_livePair_bothMove_weight hK hF wL wM hTransferL hTransferM

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
