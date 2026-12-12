import BoseEinstein.ExchangeFillingNativePairGeometry

/-! A two-label weighted balance for the actual native chart rotation. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

open private swapAt measurePreserving_swapAt involutive_swapAt
  from BoseEinstein.ExchangeFillingCoordinateRotationWave
open private exchangeFillingNativeChartStep_coefficients from BoseEinstein.ExchangeFillingNativeDiscardReadout
open private exchangeFillingChartSwap exchangeFillingChartCos exchangeFillingChartSin
  from BoseEinstein.ExchangeFillingLabelledSmoothWave
open private measurable_exchangeFillingNativePairPotential from BoseEinstein.ExchangeFillingNativePairGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L M : SideLength} (o : Torus L) (p : Torus M)

local notation "Point" => ExchangeFillingChartPoint L M M
local notation "pointVolume" => exchangeFillingWithSpectatorMeasure (localExchangeSumVolume L M)
  (volume : Measure (Torus M))
local notation "outputVolume" => Measure.pi fun _ : ι ↦ pointVolume

omit [Fintype ι] in
/-- The product of the two native coordinate rotations has exactly its
four possible sending branches, with other positions fixed. -/
theorem exchangeFillingPointwiseChartPair_expand {a b : ι} (hab : a ≠ b)
    (H : ℝ) (φ : (Fin 3 → ℝ) → ℝ) (U : (ι → Point) → ℂ) (x : ι → Point) :
    let S := exchangeFillingChartSwap o p H
    let c := exchangeFillingChartCos o p φ
    let d := exchangeFillingChartSin o p φ
    exchangeFillingPointwiseChartRotation o p H φ [a, b] U x =
      ((c (x a) * c (x b) : ℝ) : ℂ) * U x +
      ((c (x a) * d (x b) : ℝ) : ℂ) * U (swapAt S b x) +
      ((d (x a) * c (x b) : ℝ) : ℂ) * U (swapAt S a x) +
      ((d (x a) * d (x b) : ℝ) : ℂ) * U (swapAt S b (swapAt S a x)) := by
  dsimp only [exchangeFillingPointwiseChartRotation, List.foldr_cons, List.foldr_nil]
  unfold exchangeFillingPointwiseChartStep
  simp only [swapAt, hab.symm, ite_false, Complex.ofReal_mul]
  ring

private theorem mul_norm_sq_le_one {c d C D : ℝ}
    (hc : c ^ 2 + d ^ 2 = 1) (hC : C ^ 2 + D ^ 2 = 1) :
    (c * C) ^ 2 + (d * D) ^ 2 ≤ 1 := by
  have hC' : C ^ 2 ≤ 1 := by linarith [sq_nonneg D]
  have hD' : D ^ 2 ≤ 1 := by linarith [sq_nonneg C]
  rw [mul_pow, mul_pow, ← hc]
  exact add_le_add (mul_le_of_le_one_right (sq_nonneg c) hC') (mul_le_of_le_one_right (sq_nonneg d) hD')

set_option maxHeartbeats 1700000 in
/-- The actual two-coordinate weighted pair expectation is nonincreasing
when the crossed inputs vanish, the two remaining inputs are disjoint,
and moving both endpoints preserves the pair potential. -/
theorem lintegral_exchangeFillingNativePairRotation_le {H : ℝ}
    (hL : H ≤ L.val) (hM : H ≤ M.val)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Measurable φ)
    (hSupp : Function.support φ ⊆ localHalfOpenCube 0 H)
    {a b : ι} (hab : a ≠ b) (U : (ι → Point) → ℂ) (hU : Measurable U)
    (w : Point × Point → ℝ≥0∞) (hw : Measurable w)
    (hMixA : ∀ z, w (z a, z b) ≠ 0 →
      exchangeFillingChartSin o p φ (z a) * exchangeFillingChartCos o p φ (z b) ≠ 0 →
        U (swapAt (exchangeFillingChartSwap o p H) a z) = 0)
    (hMixB : ∀ z, w (z a, z b) ≠ 0 →
      exchangeFillingChartCos o p φ (z a) * exchangeFillingChartSin o p φ (z b) ≠ 0 →
        U (swapAt (exchangeFillingChartSwap o p H) b z) = 0)
    (hPure : ∀ z, w (z a, z b) ≠ 0 →
      exchangeFillingChartSin o p φ (z a) * exchangeFillingChartSin o p φ (z b) ≠ 0 →
      U z = 0 ∨ U (swapAt (exchangeFillingChartSwap o p H) b (swapAt (exchangeFillingChartSwap o p H) a z)) = 0)
    (hMove : ∀ x y : Point, exchangeFillingChartSin o p φ x * exchangeFillingChartSin o p φ y ≠ 0 →
      w (exchangeFillingChartSwap o p H x, exchangeFillingChartSwap o p H y) = w (x, y)) :
    (∫⁻ z, ENNReal.ofReal (‖exchangeFillingPointwiseChartRotation o p H φ [a, b] U z‖ ^ 2) *
      w (z a, z b) ∂outputVolume) ≤
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * w (z a, z b) ∂outputVolume := by
  let S := exchangeFillingChartSwap (D := M) o p H
  let Sa := swapAt S a
  let Sb := swapAt S b
  let T := Sb ∘ Sa
  let c := exchangeFillingChartCos (D := M) o p φ
  let d := exchangeFillingChartSin (D := M) o p φ
  let C (z : ι → Point) := c (z a) * c (z b)
  let D (z : ι → Point) := d (z a) * d (z b)
  let W (z : ι → Point) := w (z a, z b)
  let V := exchangeFillingPointwiseChartRotation o p H φ [a, b] U
  let P (z : ι → Point) := (ENNReal.ofReal (C z ^ 2) * ENNReal.ofReal (‖U z‖ ^ 2)) * W z
  let Q (z : ι → Point) := (ENNReal.ofReal (D z ^ 2) * ENNReal.ofReal (‖U z‖ ^ 2)) * W z
  have h := exchangeFillingNativeChartStep_coefficients o p hL hM φ hφ hSupp
  let _ : IsFiniteMeasure (localExchangeSumVolume L M) := by unfold localExchangeSumVolume; infer_instance
  let _ : IsFiniteMeasure pointVolume := by unfold exchangeFillingWithSpectatorMeasure; infer_instance
  have hT : MeasurePreserving T outputVolume outputVolume :=
    (measurePreserving_swapAt S h.1 b).comp (measurePreserving_swapAt S h.1 a)
  have hTa (z : ι → Point) : T z a = S (z a) := by simp [T, Sa, Sb, swapAt, hab]
  have hTb (z : ι → Point) : T z b = S (z b) := by simp [T, Sa, Sb, swapAt, hab.symm]
  have hW : Measurable W := hw.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
  have hC : Measurable C := (h.2.2.1.comp (measurable_pi_apply a)).mul
    (h.2.2.1.comp (measurable_pi_apply b))
  have hD : Measurable D := (h.2.2.2.1.comp (measurable_pi_apply a)).mul
    (h.2.2.2.1.comp (measurable_pi_apply b))
  have hU' := ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)
  have hP : Measurable P := ((ENNReal.measurable_ofReal.comp (hC.pow_const 2)).mul hU').mul hW
  have hQ : Measurable Q := ((ENNReal.measurable_ofReal.comp (hD.pow_const 2)).mul hU').mul hW
  have hOdd (z : Point) : d (S z) = -d z := h.2.2.2.2.2.1 z
  have hPoint (z : ι → Point) : ENNReal.ofReal (‖V z‖ ^ 2) * W z = P z + Q (T z) := by
    have hDD : D (T z) = D z := by
      unfold D
      rw [hTa, hTb, hOdd, hOdd, neg_mul_neg]
    have hFold : (ENNReal.ofReal (D z ^ 2) * ENNReal.ofReal (‖U (T z)‖ ^ 2)) * W z = Q (T z) := by
      unfold Q
      rw [hDD]
      by_cases hd : D z = 0
      · simp [hd]
      · have hm := hMove (z a) (z b) hd
        unfold W
        rw [hTa, hTb, hm]
    by_cases hz : W z = 0
    · rw [← hFold, hz]
      simp [P, hz]
    · have hA : ((d (z a) * c (z b) : ℝ) : ℂ) * U (Sa z) = 0 := by
        by_cases hA : d (z a) * c (z b) = 0
        · simp [hA]
        · rw [hMixA z hz hA, mul_zero]
      have hB : ((c (z a) * d (z b) : ℝ) : ℂ) * U (Sb z) = 0 := by
        by_cases hB : c (z a) * d (z b) = 0
        · simp [hB]
        · rw [hMixB z hz hB, mul_zero]
      have hV : V z = (C z : ℂ) * U z + (D z : ℂ) * U (T z) := by
        have hE := exchangeFillingPointwiseChartPair_expand o p hab H φ U z
        change V z = (C z : ℂ) * U z + ((c (z a) * d (z b) : ℝ) : ℂ) * U (Sb z) +
          ((d (z a) * c (z b) : ℝ) : ℂ) * U (Sa z) + (D z : ℂ) * U (T z) at hE
        rwa [hA, hB, add_zero, add_zero] at hE
      have hPure' : (C z : ℂ) * U z = 0 ∨ (D z : ℂ) * U (T z) = 0 := by
        by_cases hd : D z = 0
        · exact Or.inr (by simp [hd])
        · exact (hPure z hz hd).imp (fun h0 ↦ by rw [h0, mul_zero])
            (fun h0 ↦ by
              have hh : U (T z) = 0 := h0
              rw [hh, mul_zero])
      have hS : ‖V z‖ ^ 2 = ‖(C z : ℂ) * U z‖ ^ 2 + ‖(D z : ℂ) * U (T z)‖ ^ 2 := by
        rw [hV]
        rcases hPure' with h0 | h0 <;> simp [h0]
      rw [hS, ← hFold, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), add_mul]
      simp only [P, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg _)]
  have hInt := lintegral_congr (μ := outputVolume) hPoint
  rw [lintegral_add_left hP, hT.lintegral_comp hQ, ← lintegral_add_left hP] at hInt
  change (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * W z ∂outputVolume) ≤ _
  rw [hInt]
  apply lintegral_mono
  intro z
  unfold P Q
  dsimp only
  rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hOne : C z ^ 2 + D z ^ 2 ≤ 1 :=
    mul_norm_sq_le_one (h.2.2.2.2.2.2 (z a)) (h.2.2.2.2.2.2 (z b))
  have hOne' := ENNReal.ofReal_le_ofReal hOne
  rw [ENNReal.ofReal_one] at hOne'
  calc
    _ ≤ (1 * ENNReal.ofReal (‖U z‖ ^ 2)) * W z := by gcongr
    _ = _ := by rw [one_mul]

end
end BoseEinstein
