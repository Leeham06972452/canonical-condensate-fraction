import BoseEinstein.ExchangeFillingNativeManyChartKineticCharges
import BoseEinstein.ExchangeFillingManyChartUpperInputActiveCount

/-! Angular costs are paid only by the actual active particles in the chart union. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
local notation "X" => ExchangeFillingManyChartInputPoint C L M

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem inputCollarIndicator_le_active {a b : ℝ} (ha : 0 < a) (x : X) :
    (∑ c, F.collarIndicator c a b (tagRoute false x)) ≤ ENNReal.ofReal (1 - (F.remotePhysicalFeature x : ℝ)) := by
  rcases x with y | ⟨d, y⟩
  · by_cases hy : y ∈ F.physicalChartUnion
    · simpa only [remotePhysicalFeature, Sum.elim_inl, hy, ite_eq_left, Nat.cast_zero, sub_zero,
        ENNReal.ofReal_one] using F.sum_inputCollarIndicator_le_one (b := b) ha (.inl y)
    · have hZero (c : C) : F.collarIndicator c a b (tagRoute false (.inl y : X)) = 0 := by
        have h : localExchangeLift L (F.physicalOrigin c) y ∉ canonicalExchangeCollar (F.H c) a b :=
          fun hz ↦ hy (mem_iUnion.mpr ⟨c, localExchangeInset_subset ha hz.1⟩)
        simp [collarIndicator, tagRoute, livingFeature, exchangeFillingNativeRotationCollarIndicator, Set.indicator, h]
      simp only [hZero, Finset.sum_const_zero, zero_le]
  · simpa only [remotePhysicalFeature, Sum.elim_inr, Nat.cast_zero, sub_zero, ENNReal.ofReal_one] using
      F.sum_inputCollarIndicator_le_one (b := b) ha (.inr (d, y))

set_option maxHeartbeats 1550000 in
/-- The local upper angular excess is bounded by the original physical
population inside the disjoint charts and the actual auxiliary population. -/
theorem exists_sum_lintegral_upperKineticWeight_le_screenGradient_add_active :
    ∃ D > (0 : ℝ), ∀ {m : ℕ} {K r : ℝ}, 0 < K → F.IsCanonicalUpper K → 0 < r → 6 * r < L.val → 6 * r < M.val →
      ∀ (U : (Fin (m + 1) → X) → ℂ), Measurable U →
        (∑ q : Fin (m + 1) × Fin 3, ∫⁻ x, F.kineticWeight (F.upperScreenAngle K r) q x * ENNReal.ofReal (‖U x‖ ^ 2)
          ∂Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)) ≤
          (∫⁻ x, ENNReal.ofReal (manyChartScreenGradient (F.upperScreenAngle K r) x) * ENNReal.ofReal (‖U x‖ ^ 2)
            ∂Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)) +
            ENNReal.ofReal ((D / K) ^ 2) * (3 * ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) *
              ENNReal.ofReal ((m + 1 : ℕ) - ∑ i : Fin (m + 1), (F.remotePhysicalFeature (x i) : ℝ))
              ∂Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M)) := by
  obtain ⟨D, hD, hRot⟩ := F.exists_angularWeight_canonical_le_collarIndicator
  refine ⟨D, hD, fun {m K r} hK hF hr hrL hrM U hU ↦ ?_⟩
  let I := Fin (m + 1)
  let Q := I × Fin 3
  let ν := Measure.pi (fun _ : I ↦ inputVolume C L M)
  let G (x : I → X) := ENNReal.ofReal (‖U x‖ ^ 2)
  let A (y : X) := ENNReal.ofReal (1 - (F.remotePhysicalFeature y : ℝ))
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2)
  have hA : Measurable A := ENNReal.measurable_ofReal.comp (measurable_const.sub
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp F.measurable_remotePhysicalFeature))
  have hTag : Measurable (tagRoute false : X → ExchangeFillingManyChartPoint C L M) := Measurable.sumElim measurable_inl
    (measurable_inr.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have hCollarMeas (c : C) (q : Q) : Measurable (fun x : I → X ↦
      F.collarIndicator c (K / 2) (3 * K / 2) (tagRoute false (x q.1)) * G x) :=
    ((F.measurable_collarIndicator c (K / 2) (3 * K / 2)).comp
      (hTag.comp (measurable_pi_apply q.1))).mul hG
  let θ := F.upperScreenAngle K r (ι := I)
  have hθ (a : I) : Measurable (θ a) := F.measurable_upperScreenAngle K r a
  have hDer (a i : I) (j : Fin 3) : InputDirectionallyDifferentiable i j (θ a) :=
    F.inputDirectionallyDifferentiable_upperScreenAngle hK hF hr hrL hrM i a j
  rw [F.sum_lintegral_kineticWeight_eq_screenGradient_add_angular θ U hU hθ hDer]
  apply add_le_add le_rfl
  have hAng : (∑ c, ∑ q : Q, ∫⁻ x, (F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2)) * G x ∂ν) ≤
      ENNReal.ofReal ((D / K) ^ 2) * ∑ c, ∑ q : Q, ∫⁻ x,
        F.collarIndicator c (K / 2) (3 * K / 2) (tagRoute false (x q.1)) * G x ∂ν := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    apply Finset.sum_le_sum
    intro q _
    rw [← lintegral_const_mul _ (hCollarMeas c q)]
    apply lintegral_mono
    intro x
    have hφ : F.angle c = canonicalExchangeRotationAngle (F.H c) (K / 2) (3 * K / 2) := by
      rw [hF.1 c]; exact hF.2 c
    have hW := hRot c q.2 (by linarith : K / 2 < 3 * K / 2) hφ (tagRoute false (x q.1))
    rw [show 3 * K / 2 - K / 2 = K by ring] at hW
    have hCos : ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [Real.sin_sq_add_cos_sq (θ q.1 x), sq_nonneg (Real.sin (θ q.1 x))])
    change F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2) * G x ≤
      ENNReal.ofReal ((D / K) ^ 2) * (F.collarIndicator c (K / 2) (3 * K / 2) (tagRoute false (x q.1)) * G x)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hCos zero_le).trans (by rwa [mul_one])) zero_le
  refine hAng.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  have hC (x : I → X) : (∑ i : I, A (x i)) =
      ENNReal.ofReal ((m + 1 : ℕ) - ∑ i : I, (F.remotePhysicalFeature (x i) : ℝ)) := by
    have hh (i : I) : 0 ≤ 1 - (F.remotePhysicalFeature (x i) : ℝ) := by
      have h := F.remotePhysicalFeature_le (x i)
      have hi : F.remotePhysicalFeature (x i) ≤ 1 := h.trans (by split <;> decide)
      exact sub_nonneg.mpr (by exact_mod_cast hi)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hh i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [show Fintype.card I = m + 1 from Fintype.card_fin _]
  change (∑ c, ∑ q : Q, ∫⁻ x, F.collarIndicator c (K / 2) (3 * K / 2) (tagRoute false (x q.1)) * G x ∂ν) ≤ _
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ q : Q, ∫⁻ x, A (x q.1) * G x ∂ν := by
      apply Finset.sum_le_sum
      intro q _
      rw [← lintegral_finsetSum _ (fun c _ ↦ hCollarMeas c q)]
      apply lintegral_mono
      intro x
      change (∑ c, F.collarIndicator c (K / 2) (3 * K / 2) (tagRoute false (x q.1)) * G x) ≤ A (x q.1) * G x
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (F.inputCollarIndicator_le_active (b := 3 * K / 2) (half_pos hK) (x q.1)) zero_le
    _ = 3 * (∑ i : I, ∫⁻ x, G x * A (x i) ∂ν) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_comm (A _) (G _)]
    _ = _ := by
      apply congrArg ((3 : ℝ≥0∞) * ·)
      calc
        _ = ∫⁻ x, ∑ i : I, G x * A (x i) ∂ν :=
          (lintegral_finsetSum _ (f := fun i x ↦ G x * A (x i)) (fun i _ ↦ hG.mul (hA.comp (measurable_pi_apply i)))).symm
        _ = _ := lintegral_congr (fun x ↦ by rw [← Finset.mul_sum, hC])

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
