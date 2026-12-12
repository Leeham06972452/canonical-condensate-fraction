import BoseEinstein.ExchangeFillingNativeManyChartPairReadout
import BoseEinstein.ExchangeFillingNativeManyChartCoefficients

/-! Two-label weighted contraction of the simultaneous native lower rotation. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

open private coefficient destination measurable_coefficient from BoseEinstein.ExchangeFillingNativeManyChartLabelled
open private swapAt measurePreserving_swapAt from BoseEinstein.ExchangeFillingCoordinateRotationWave

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable {m : ℕ}

local notation "Point" => ExchangeFillingManyChartPoint C L M
local notation "I" => Fin (m + 1)
local notation "μ" => Measure.pi (fun _ : I ↦ pointVolume C L M)

private def swapLabel (c : C) (a : I) (z : I → Point) : I → Point := Function.update z a (F.chartSwap c (z a))

private theorem measurePreserving_swapLabel (c : C) (a : I) : MeasurePreserving (F.swapLabel c a) μ μ := by
  have h : F.swapLabel c a = swapAt (F.chartSwap c) a := by
    funext z j
    by_cases h : j = a <;> simp [swapLabel, swapAt, h]
  rw [h]
  exact measurePreserving_swapAt (F.chartSwap c) (F.measurePreserving_chartSwap c) a

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem coefficient_pair_budget (x y : Point) :
    ‖coefficient F none x * coefficient F none y‖ ^ 2 +
      ∑ c, ‖coefficient F (some c) x * coefficient F (some c) y‖ ^ 2 ≤ 1 := by
  let h (k : Option C) := ‖coefficient F k x‖ ^ 2 * ‖coefficient F k y‖ ^ 2
  have hy (k : Option C) : ‖coefficient F k y‖ ^ 2 ≤ 1 := by
    rw [← F.sum_norm_sq_coefficient y]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖coefficient F j y‖) (Finset.mem_univ k)
  have hSum : ∑ k, h k ≤ 1 := by
    rw [← F.sum_norm_sq_coefficient x]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (sq_nonneg _) (hy k)
  simp only [h, Fintype.sum_option] at hSum
  simp only [norm_mul, mul_pow]
  exact hSum

set_option maxHeartbeats 2100000 in
/-- The simultaneous lower rotation decreases a measured pair expectation
once screened mixed entries vanish, nonzero double transfers use one chart,
and both endpoints of a same-species pair carry the original pair cost. -/
theorem lintegral_pair_rotate_le {a b : I} (hab : a ≠ b)
    (order : List I) (hOrder : order.Nodup) (ha : a ∈ order) (hb : b ∈ order)
    (U : (I → Point) → ℂ) (hU : Measurable U) (w : Point × Point → ℝ≥0∞) (hw : Measurable w)
    (hMixedA : ∀ z c, w (z a, z b) ≠ 0 →
      coefficient F (some c) (z a) * coefficient F none (z b) ≠ 0 → U (F.swapLabel c a z) = 0)
    (hMixedB : ∀ z c, w (z a, z b) ≠ 0 →
      coefficient F none (z a) * coefficient F (some c) (z b) ≠ 0 → U (F.swapLabel c b z) = 0)
    (hChart : ∀ x y c e, w (x, y) ≠ 0 → coefficient F (some c) x ≠ 0 →
      coefficient F (some e) y ≠ 0 → c = e)
    (hPure : ∀ z c, w (z a, z b) ≠ 0 →
      coefficient F (some c) (z a) * coefficient F (some c) (z b) ≠ 0 →
      U z = 0 ∨ U (F.swapLabel c b (F.swapLabel c a z)) = 0)
    (hMove : ∀ x y c, coefficient F (some c) x * coefficient F (some c) y ≠ 0 →
      w (F.chartSwap c x, F.chartSwap c y) = w (x, y)) :
    (∫⁻ z, ENNReal.ofReal (‖F.rotate order U z‖ ^ 2) * w (z a, z b) ∂μ) ≤
      ∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) * w (z a, z b) ∂μ := by
  classical
  rw [F.lintegral_pair_rotate_eq_twoLabels order hOrder hab ha hb U hU w hw]
  let T (c : C) := F.swapLabel c b ∘ F.swapLabel c a
  let A (z : I → Point) := coefficient F none (z a) * coefficient F none (z b)
  let B (c : C) (z : I → Point) := coefficient F (some c) (z a) * coefficient F (some c) (z b)
  let W (z : I → Point) := w (z a, z b)
  let V := F.rotate [a, b] U
  let P (z : I → Point) := ENNReal.ofReal (‖A z‖ ^ 2) * ENNReal.ofReal (‖U z‖ ^ 2) * W z
  let Q (c : C) (z : I → Point) := ENNReal.ofReal (‖B c z‖ ^ 2) * ENNReal.ofReal (‖U z‖ ^ 2) * W z
  have hT (c : C) : MeasurePreserving (T c) μ μ := (F.measurePreserving_swapLabel c b).comp (F.measurePreserving_swapLabel c a)
  have hTa (c : C) (z : I → Point) : T c z a = F.chartSwap c (z a) := by simp [T, swapLabel, hab]
  have hTb (c : C) (z : I → Point) : T c z b = F.chartSwap c (z b) := by simp [T, swapLabel, hab.symm]
  have hW : Measurable W := hw.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
  have hA : Measurable A := ((measurable_coefficient F none).comp (measurable_pi_apply a)).mul
    ((measurable_coefficient F none).comp (measurable_pi_apply b))
  have hB (c : C) : Measurable (B c) := ((measurable_coefficient F (some c)).comp (measurable_pi_apply a)).mul
    ((measurable_coefficient F (some c)).comp (measurable_pi_apply b))
  have hU' := ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)
  have hP : Measurable P := ((ENNReal.measurable_ofReal.comp (hA.norm.pow_const 2)).mul hU').mul hW
  have hQ (c : C) : Measurable (Q c) := ((ENNReal.measurable_ofReal.comp ((hB c).norm.pow_const 2)).mul hU').mul hW
  have hTrans (c : C) (z : I → Point) : Q c (T c z) =
      ENNReal.ofReal (‖B c z‖ ^ 2) * ENNReal.ofReal (‖U (T c z)‖ ^ 2) * W z := by
    have hBB : B c (T c z) = B c z := by unfold B; rw [hTa, hTb, F.coefficient_chartSwap_eq_neg,
      F.coefficient_chartSwap_eq_neg, neg_mul_neg]
    unfold Q
    rw [hBB]
    by_cases h : B c z = 0
    · simp [h]
    · have hM := hMove (z a) (z b) c h
      unfold W
      rw [hTa, hTb, hM]
  have hV (z : I → Point) (hz : W z ≠ 0) : V z = A z * U z + ∑ c, B c z * U (T c z) := by
    let J (k l : Option C) := coefficient F k (z a) * coefficient F l (z b) *
      U (Function.update (Function.update z a (destination F k (z a))) b (destination F l (z b)))
    have hJ0 : J none none = A z * U z := by simp [J, A, destination]
    have hJA (c : C) : J (some c) none = 0 := by
      by_cases hN : coefficient F (some c) (z a) * coefficient F none (z b) = 0
      · simp [J, hN]
      · unfold J
        rw [F.destination_eq_chartSwap_of_coefficient_ne (left_ne_zero_of_mul hN),
          show destination F none (z b) = z b from rfl]
        have hSame : Function.update (F.swapLabel c a z) b (z b) = F.swapLabel c a z := by
          conv_lhs => rw [← show (F.swapLabel c a z) b = z b by simp [swapLabel, hab.symm]]
          exact Function.update_eq_self _ _
        change _ * U (Function.update (F.swapLabel c a z) b (z b)) = 0
        rw [hSame]
        exact mul_eq_zero.mpr (Or.inr (hMixedA z c hz hN))
    have hJB (c : C) : J none (some c) = 0 := by
      by_cases hN : coefficient F none (z a) * coefficient F (some c) (z b) = 0
      · simp [J, hN]
      · unfold J
        rw [F.destination_eq_chartSwap_of_coefficient_ne (right_ne_zero_of_mul hN),
          show destination F none (z a) = z a from rfl, Function.update_eq_self]
        exact mul_eq_zero.mpr (Or.inr (hMixedB z c hz hN))
    have hJsame (c : C) : J (some c) (some c) = B c z * U (T c z) := by
      by_cases hN : B c z = 0
      · simp only [B] at hN
        simp [J, B, hN]
      · have h₁ := F.destination_eq_chartSwap_of_coefficient_ne (left_ne_zero_of_mul hN)
        have h₂ := F.destination_eq_chartSwap_of_coefficient_ne (right_ne_zero_of_mul hN)
        simp [J, B, T, swapLabel, h₁, h₂, Function.update_of_ne hab.symm]
    have hJdiff (c e : C) (hce : e ≠ c) : J (some c) (some e) = 0 := by
      have hN : coefficient F (some c) (z a) * coefficient F (some e) (z b) = 0 := by
        by_contra hN
        exact hce (hChart (z a) (z b) c e hz (left_ne_zero_of_mul hN) (right_ne_zero_of_mul hN)).symm
      simp [J, hN]
    change F.rotate [a, b] U z = _
    rw [F.rotate_pair_eq_sum hab]
    change (∑ k, ∑ l, J k l) = _
    rw [Fintype.sum_option, Fintype.sum_option, hJ0]
    simp only [hJB, Finset.sum_const_zero, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rw [Fintype.sum_option, hJA, zero_add, Finset.sum_eq_single c]
    · exact hJsame c
    · exact fun e _ ↦ hJdiff c e
    · simp
  have hPoint (z : I → Point) : ENNReal.ofReal (‖V z‖ ^ 2) * W z = P z + ∑ c, Q c (T c z) := by
    by_cases hz : W z = 0
    · simp [P, hTrans, hz]
    have hNorm : ‖V z‖ ^ 2 = ‖A z * U z‖ ^ 2 + ∑ c, ‖B c z * U (T c z)‖ ^ 2 := by
      rw [hV z hz]
      by_cases hPop : ∃ c, B c z ≠ 0
      · obtain ⟨c, hc⟩ := hPop
        have hOff (e : C) (he : e ≠ c) : B e z = 0 := by
          by_contra hNZ
          exact he (hChart (z a) (z b) c e hz (left_ne_zero_of_mul hc) (right_ne_zero_of_mul hNZ)).symm
        rw [Finset.sum_eq_single c (fun e _ he ↦ by rw [hOff e he, zero_mul]) (by simp),
          Finset.sum_eq_single c (fun e _ he ↦ by simp [hOff e he]) (by simp)]
        rcases hPure z c hz hc with h₀ | h₀
        · simp [h₀]
        · change U (T c z) = 0 at h₀
          simp [h₀]
      · push Not at hPop
        simp [hPop]
    rw [hNorm, ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), add_mul, Finset.sum_mul]
    simp only [P, hTrans, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  have hEq : (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * W z ∂μ) =
      ∫⁻ z, P z + ∑ c, Q c (T c z) ∂μ := lintegral_congr hPoint
  have hQT (c : C) : Measurable (fun z ↦ Q c (T c z)) := (hQ c).comp (hT c).measurable
  rw [lintegral_add_left hP, lintegral_finsetSum _ (fun c _ ↦ hQT c)] at hEq
  have hQEq (c : C) : (∫⁻ z, Q c (T c z) ∂μ) = ∫⁻ z, Q c z ∂μ := (hT c).lintegral_comp (hQ c)
  simp_rw [hQEq] at hEq
  rw [← lintegral_finsetSum _ (fun c _ ↦ hQ c), ← lintegral_add_left hP] at hEq
  change (∫⁻ z, ENNReal.ofReal (‖V z‖ ^ 2) * W z ∂μ) ≤ _
  rw [hEq]
  apply lintegral_mono
  intro z
  change P z + (∑ c, Q c z) ≤ ENNReal.ofReal (‖U z‖ ^ 2) * W z
  unfold P Q
  simp only [mul_assoc, ← Finset.sum_mul, ← add_mul, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have h := ENNReal.ofReal_le_ofReal (F.coefficient_pair_budget (z a) (z b))
  rw [ENNReal.ofReal_one] at h
  calc
    _ ≤ 1 * (ENNReal.ofReal (‖U z‖ ^ 2) * W z) := by gcongr
    _ = _ := one_mul _

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
