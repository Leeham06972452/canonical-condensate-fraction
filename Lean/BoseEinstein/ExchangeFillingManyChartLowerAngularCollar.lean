import BoseEinstein.ExchangeFillingManyChartUniformDerivatives
import BoseEinstein.ExchangeFillingManyChartLowerCanonicalCount
import BoseEinstein.ExchangeFillingManyChartLowerScreenCover
import BoseEinstein.ExchangeFillingManyChartInputRegionNumber
import BoseEinstein.ExchangeFillingNativeManyChartLowerCountGap

/-! The actual lower rotation cost is localized to the healing collar. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)

local notation "X" => ExchangeFillingManyChartInputPoint C L M

/-- Exact input supports of the one-chart lower angular derivative. -/
def lowerRotationRegions (K : ℝ) (c : C) : ∀ s : Option C, Set (Torus (inputSpeciesSide L M s))
  | none => localExchangeLift L (F.physicalOrigin c) ⁻¹' canonicalExchangeCollar (F.H c) K (3 * K)
  | some d => if d = c then localExchangeLift M (F.auxiliaryOrigin c) ⁻¹' canonicalExchangeCollar (F.H c) K (3 * K) else ∅

omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem measurableSet_lowerRotationRegions (K : ℝ) (c : C) (s : Option C) :
    MeasurableSet (F.lowerRotationRegions K c s) := by
  cases s with
  | none =>
    exact (measurePreserving_localExchangeLift L (F.physicalOrigin c)).measurable
      (isClosed_canonicalExchangeCollar (F.H c) K (3 * K)).measurableSet
  | some d =>
    change MeasurableSet (if d = c then localExchangeLift M (F.auxiliaryOrigin c) ⁻¹'
      canonicalExchangeCollar (F.H c) K (3 * K) else ∅)
    split
    · exact (measurePreserving_localExchangeLift M (F.auxiliaryOrigin c)).measurable
        (isClosed_canonicalExchangeCollar (F.H c) K (3 * K)).measurableSet
    · exact MeasurableSet.empty

set_option backward.isDefEq.respectTransparency false in
omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem collarIndicator_lowerRotationRegions (K : ℝ) (c : C) (x : X) :
    F.collarIndicator c K (3 * K) (tagRoute false x) = (inputRegionFeature L M (F.lowerRotationRegions K c) x : ℝ≥0∞) := by
  rcases x with x | ⟨d, y⟩
  · by_cases h : x ∈ localExchangeLift L (F.physicalOrigin c) ⁻¹' canonicalExchangeCollar (F.H c) K (3 * K)
    · have hx : localExchangeLift L (F.physicalOrigin c) x ∈ canonicalExchangeCollar (F.H c) K (3 * K) := h
      simp [lowerRotationRegions, inputRegionFeature, collarIndicator, livingFeature, tagRoute,
        exchangeFillingNativeRotationCollarIndicator, Set.indicator, hx]
    · have hx : localExchangeLift L (F.physicalOrigin c) x ∉ canonicalExchangeCollar (F.H c) K (3 * K) := h
      simp [lowerRotationRegions, inputRegionFeature, collarIndicator, livingFeature, tagRoute,
        exchangeFillingNativeRotationCollarIndicator, Set.indicator, hx]
  · by_cases h : d = c <;> by_cases hy : localExchangeLift M (F.auxiliaryOrigin c) y ∈ canonicalExchangeCollar (F.H c) K (3 * K) <;>
      simp [lowerRotationRegions, inputRegionFeature, collarIndicator, livingFeature, tagRoute,
        exchangeFillingNativeRotationCollarIndicator, Set.indicator, h, hy]

set_option maxHeartbeats 1650000 in
/-- The simultaneous screen increment has only a genuine angular
collar correction, at the inverse square of the lower transition width. -/
theorem sum_lintegral_lowerKineticWeight_le_screenGradient_add_rotationCollar
    (A : ℝ) (hRot : ∀ (c : C) (j : Fin 3) {α β : ℝ}, α < β →
      F.angle c = canonicalExchangeRotationAngle (F.H c) α β → ∀ x,
      F.angularWeight c j x ≤ ENNReal.ofReal ((A / (β - α)) ^ 2) * F.collarIndicator c α β x)
    {m : ℕ} {H K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (U : (Fin (m + 1) → X) → ℂ) (hU : Measurable U) :
    let ν := Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)
    let θ := F.lowerScreenAngle H K r (ι := Fin (m + 1))
    (∑ q : Fin (m + 1) × Fin 3, ∫⁻ x, F.kineticWeight θ q x * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν) ≤
      (∫⁻ x, ENNReal.ofReal (manyChartScreenGradient θ x) * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν) +
      ENNReal.ofReal ((A / (2 * K)) ^ 2) * (3 * ∑ c, nativeCountMass ν U
        (inputRegionFeature L M (F.lowerRotationRegions K c))) := by
  intro ν θ
  let G (x : Fin (m + 1) → X) := ENNReal.ofReal (‖U x‖ ^ 2)
  let V := ENNReal.ofReal ((A / (2 * K)) ^ 2)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)
  have hθ := F.measurable_lowerScreenAngle H K r (ι := Fin (m + 1))
  have hDer (a i : Fin (m + 1)) (j : Fin 3) := F.inputDirectionallyDifferentiable_lowerScreenAngle hK hF hr hrL i a j
  rw [F.sum_lintegral_kineticWeight_eq_screenGradient_add_angular θ U hU hθ hDer]
  apply add_le_add le_rfl
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  let f := inputRegionFeature L M (F.lowerRotationRegions K c)
  have hf : Measurable f := measurable_inputRegionFeature L M _ (F.measurableSet_lowerRotationRegions K c)
  let fQ (q : Fin (m + 1) × Fin 3) (x : Fin (m + 1) → X) := (f (x q.1) : ℝ≥0∞) * G x
  have hfQ (q : Fin (m + 1) × Fin 3) : Measurable (fQ q) :=
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞))).comp (hf.comp (measurable_pi_apply q.1))).mul hG
  have hRead : (∑ q : Fin (m + 1) × Fin 3, ∫⁻ x, fQ q x ∂ν) = 3 * nativeCountMass ν U f := by
    rw [Fintype.sum_prod_type]
    simp only [fQ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← Finset.mul_sum, ← lintegral_finsetSum _ (fun i _ ↦ hfQ (i, 0))]
    apply congrArg (3 * ·)
    exact lintegral_congr (fun x ↦ by
      change (∑ i, (f (x i) : ℝ≥0∞) * G x) = G x * ∑ i, (f (x i) : ℝ≥0∞)
      rw [← Finset.sum_mul, mul_comm])
  rw [← hRead, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  rw [← lintegral_const_mul _ (hfQ q)]
  apply lintegral_mono
  intro x
  have hφ : F.angle c = canonicalExchangeRotationAngle (F.H c) K (3 * K) := by rw [hF.1 c]; exact hF.2 c
  have hW := hRot c q.2 (by linarith : K < 3 * K) hφ (tagRoute false (x q.1))
  rw [show 3 * K - K = 2 * K by ring, collarIndicator_lowerRotationRegions] at hW
  have hCos : ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [Real.sin_sq_add_cos_sq (θ q.1 x), sq_nonneg (Real.sin (θ q.1 x))])
  change F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2) * G x ≤
    V * ((f (x q.1) : ℝ≥0∞) * G x)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hCos zero_le).trans (by rwa [mul_one])) zero_le

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
