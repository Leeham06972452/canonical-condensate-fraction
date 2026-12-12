import BoseEinstein.ExchangeFillingNativeManyChartGradientLaw
import BoseEinstein.ExchangeFillingNativeManyChartScreenMeasurable

/-! The full exact kinetic weight in terms of screening and angular collar readouts. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section

open private kineticWeight_toReal_le from BoseEinstein.ExchangeFillingNativeManyChartForm

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) {m : ℕ}

local notation "X" => ExchangeFillingManyChartInputPoint C L M
local notation "I" => Fin (m + 1)
local notation "Q" => I × Fin 3
local notation "Θ" => I → (I → X) → ℝ
local notation "ν" => Measure.pi (fun _ : I ↦ inputVolume C L M)

omit [DecidableEq C] [MeasurableSingletonClass C] in
/-- The total gradient observable is exactly the sum of the directional form weights. -/
theorem sum_lintegral_screeningWeight_eq_screenGradient (θ : Θ) (U : (I → X) → ℂ)
    (hU : Measurable U) (hθ : ∀ a, Measurable (θ a))
    (hDer : ∀ a i j, InputDirectionallyDifferentiable i j (θ a)) :
    (∑ q : Q, ∫⁻ x, screeningWeight θ q.1 q.2 x * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (manyChartScreenGradient θ x) * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν := by
  have hMeas (q : Q) : Measurable (fun x ↦ screeningWeight θ q.1 q.2 x * ENNReal.ofReal (‖U x‖ ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (Finset.measurable_fun_sum _ (fun a _ ↦
      (measurable_inputDirectionalDerivative q.1 q.2 (hθ a) (hDer a q.1 q.2)).pow_const 2))).mul
      (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2))
  rw [← lintegral_finsetSum _ (fun q _ ↦ hMeas q)]
  apply lintegral_congr
  intro x
  rw [← Finset.sum_mul]
  unfold manyChartScreenGradient screeningWeight
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]

set_option maxHeartbeats 1000000 in
/-- The exact full increment is the simultaneous screen-gradient charge
plus the true angular costs of each chart. -/
theorem sum_lintegral_kineticWeight_eq_screenGradient_add_angular (θ : Θ) (U : (I → X) → ℂ)
    (hU : Measurable U) (hθ : ∀ a, Measurable (θ a))
    (hDer : ∀ a i j, InputDirectionallyDifferentiable i j (θ a)) :
    (∑ q : Q, ∫⁻ x, F.kineticWeight θ q x * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν) =
      (∫⁻ x, ENNReal.ofReal (manyChartScreenGradient θ x) * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν) +
        ∑ c, ∑ q : Q, ∫⁻ x, (F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2)) *
          ENNReal.ofReal (‖U x‖ ^ 2) ∂ν := by
  let A (c : C) (q : Q) (x : I → X) := (F.inputAngularWeight c q.2 (x q.1) *
    ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2)) * ENNReal.ofReal (‖U x‖ ^ 2)
  have hA (c : C) (q : Q) : Measurable (A c q) :=
    (((F.measurable_inputAngularWeight c q.2).comp (measurable_pi_apply q.1)).mul
      (ENNReal.measurable_ofReal.comp ((Real.continuous_cos.measurable.comp (hθ q.1)).pow_const 2))).mul
      (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2))
  have hS (q : Q) : Measurable (fun x ↦ screeningWeight θ q.1 q.2 x * ENNReal.ofReal (‖U x‖ ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (Finset.measurable_fun_sum _ (fun a _ ↦
      (measurable_inputDirectionalDerivative q.1 q.2 (hθ a) (hDer a q.1 q.2)).pow_const 2))).mul
      (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2))
  have hEach (q : Q) :
      (∫⁻ x, F.kineticWeight θ q x * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν) =
        (∫⁻ x, screeningWeight θ q.1 q.2 x * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν) +
          ∑ c, ∫⁻ x, A c q x ∂ν := by
    simp only [kineticWeight, add_mul, Finset.sum_mul]
    rw [lintegral_add_left (hS q), lintegral_finsetSum _ (fun c _ ↦ hA c q)]
  simp only [hEach, Finset.sum_add_distrib, sum_lintegral_screeningWeight_eq_screenGradient θ U hU hθ hDer]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun q c ↦ ∫⁻ x, A c q x ∂ν)]

/-- In a canonical upper geometry the squared angular coefficient scales as `K⁻²`,
with a summed collar observable on the original native configuration. -/
theorem exists_sum_lintegral_upperKineticWeight_le_screenGradient_add_collar :
    ∃ D > (0 : ℝ), ∀ {K r : ℝ}, 0 < K → F.IsCanonicalUpper K → 0 < r → 6 * r < L.val → 6 * r < M.val →
      ∀ (U : (I → X) → ℂ), Measurable U →
        (∑ q : Q, ∫⁻ x, F.kineticWeight (F.upperScreenAngle K r) q x * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν) ≤
          (∫⁻ x, ENNReal.ofReal (manyChartScreenGradient (F.upperScreenAngle K r) x) * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν) +
            ENNReal.ofReal ((D / K) ^ 2) * ∑ c, ∑ q : Q, ∫⁻ x,
              F.collarIndicator c (K / 2) (3 * K / 2) (tagRoute false (x q.1)) * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν := by
  obtain ⟨D, hD, hRot⟩ := F.exists_sum_angularCharge_canonical_le_collar (m := m)
  refine ⟨D, hD, fun {K r} hK hF hr hrL hrM U hU ↦ ?_⟩
  let θ := F.upperScreenAngle K r (ι := I)
  have hθ (a : I) : Measurable (θ a) := F.measurable_upperScreenAngle K r a
  have hDer (a i : I) (j : Fin 3) : InputDirectionallyDifferentiable i j (θ a) :=
    F.inputDirectionallyDifferentiable_upperScreenAngle hK hF hr hrL hrM i a j
  rw [F.sum_lintegral_kineticWeight_eq_screenGradient_add_angular θ U hU hθ hDer, Finset.mul_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro c _
  have hφ : F.angle c = canonicalExchangeRotationAngle (F.H c) (K / 2) (3 * K / 2) := by
    rw [hF.1 c]
    exact hF.2 c
  simpa only [show 3 * K / 2 - K / 2 = K by ring] using
    hRot c (by linarith : K / 2 < 3 * K / 2) hφ θ U hU

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The disjoint physical charts and separate auxiliary tori permit at most one
angular transition collar at each original input point. -/
theorem sum_inputCollarIndicator_le_one {a b : ℝ} (ha : 0 < a) (x : X) :
    (∑ c, F.collarIndicator c a b (tagRoute false x)) ≤ 1 := by
  classical
  rcases x with x | ⟨d, y⟩
  · let P (c : C) := localExchangeLift L (F.physicalOrigin c) x ∈ canonicalExchangeCollar (F.H c) a b
    have hForm (c : C) : F.collarIndicator c a b (tagRoute false (.inl x : X)) = if P c then 1 else 0 := by
      simp [P, collarIndicator, tagRoute, livingFeature, exchangeFillingNativeRotationCollarIndicator, Set.indicator]
    have hUnique (c d : C) (hc : P c) (hd : P d) : c = d := by
      by_contra hne
      exact Set.disjoint_left.mp (F.physicalDisjoint hne) (localExchangeInset_subset ha hc.1)
        (localExchangeInset_subset ha hd.1)
    simp_rw [hForm]
    by_cases h : ∃ c, P c
    · obtain ⟨c, hc⟩ := h
      rw [Finset.sum_eq_single c]
      · simp [hc]
      · intro d _ hd
        exact ite_eq_right (fun hd' ↦ hd (hUnique d c hd' hc))
      · simp
    · have hZero (c : C) : (if P c then (1 : ℝ≥0∞) else 0) = 0 := ite_eq_right (fun hc ↦ h ⟨c, hc⟩)
      simp only [hZero, Finset.sum_const_zero, zero_le]
  · rw [Finset.sum_eq_single d]
    · by_cases h : localExchangeLift M (F.auxiliaryOrigin d) y ∈ canonicalExchangeCollar (F.H d) a b <;>
        simp [collarIndicator, tagRoute, livingFeature, exchangeFillingNativeRotationCollarIndicator, h]
    · intro c _ hc
      simp [collarIndicator, tagRoute, livingFeature, Ne.symm hc]
    · simp

set_option maxHeartbeats 1000000 in
/-- The angular cost of disjoint canonical rotation collars is bounded by a
universal inverse-square collar width times the original particle number. -/
theorem exists_sum_lintegral_kineticWeight_le_screenGradient_add_count :
    ∃ D > (0 : ℝ), ∀ {m : ℕ} {a b : ℝ}, 0 < a → a < b →
      (∀ c, F.angle c = canonicalExchangeRotationAngle (F.H c) a b) →
      ∀ (θ : Fin (m + 1) → (Fin (m + 1) → X) → ℝ), (∀ l, Measurable (θ l)) →
      (∀ l i j, InputDirectionallyDifferentiable i j (θ l)) →
      ∀ (U : Lp ℂ 2 (Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M))), ‖U‖ = 1 →
        (∑ q : Fin (m + 1) × Fin 3, ∫⁻ x,
          F.kineticWeight θ q x * ENNReal.ofReal (‖U x‖ ^ 2)
            ∂(Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M))) ≤
          (∫⁻ x, ENNReal.ofReal (manyChartScreenGradient θ x) * ENNReal.ofReal (‖U x‖ ^ 2)
            ∂(Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M))) +
            ENNReal.ofReal ((D / (b - a)) ^ 2) * (3 * ((m + 1 : ℕ) : ℝ≥0∞)) := by
  obtain ⟨D, hD, hRot⟩ := F.exists_angularWeight_canonical_le_collarIndicator
  refine ⟨D, hD, fun {m a b} ha hab hφ θ hθ hDer U hNorm ↦ ?_⟩
  let I' := Fin (m + 1)
  let Q' := I' × Fin 3
  let μ := Measure.pi (fun _ : I' ↦ inputVolume C L M)
  let B := ENNReal.ofReal ((D / (b - a)) ^ 2)
  have hU : Measurable (fun x ↦ U x) := (Lp.stronglyMeasurable U).measurable
  have hMass : (∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) ∂μ) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp U).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (Eventually.of_forall (fun _ ↦ sq_nonneg _)), integral_lp_norm_sq, hNorm]
    norm_num
  have hPoint (q : Q') (x : I' → X) :
      (∑ c, F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2)) ≤ B := by
    have hCos : ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [Real.sin_sq_add_cos_sq (θ q.1 x), sq_nonneg (Real.sin (θ q.1 x))])
    calc
      _ ≤ ∑ c, B * F.collarIndicator c a b (tagRoute false (x q.1)) := by
        apply Finset.sum_le_sum
        intro c _
        have h := hRot c q.2 hab (hφ c) (tagRoute false (x q.1))
        exact (mul_le_mul_of_nonneg_left hCos zero_le).trans (by rwa [mul_one])
      _ ≤ B * 1 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (F.sum_inputCollarIndicator_le_one ha (x q.1)) zero_le
      _ = B := mul_one B
  rw [F.sum_lintegral_kineticWeight_eq_screenGradient_add_angular θ U hU hθ hDer]
  apply add_le_add le_rfl
  rw [Finset.sum_comm]
  have hValue (q : Q') : (∑ c, ∫⁻ x, (F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2)) *
      ENNReal.ofReal (‖U x‖ ^ 2) ∂μ) ≤ B := by
    have hMeas (c : C) : Measurable (fun x : I' → X ↦
        (F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2)) * ENNReal.ofReal (‖U x‖ ^ 2)) :=
      (((F.measurable_inputAngularWeight c q.2).comp (measurable_pi_apply q.1)).mul
        (ENNReal.measurable_ofReal.comp ((Real.continuous_cos.measurable.comp (hθ q.1)).pow_const 2))).mul
        (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2))
    rw [← lintegral_finsetSum _ (fun c _ ↦ hMeas c)]
    calc
      _ ≤ ∫⁻ x, B * ENNReal.ofReal (‖U x‖ ^ 2) ∂μ := by
        apply lintegral_mono
        intro x
        change (∑ c, (F.inputAngularWeight c q.2 (x q.1) * ENNReal.ofReal (Real.cos (θ q.1 x) ^ 2)) *
          ENNReal.ofReal (‖U x‖ ^ 2)) ≤ B * ENNReal.ofReal (‖U x‖ ^ 2)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hPoint q x) zero_le
      _ = B * ∫⁻ x, ENNReal.ofReal (‖U x‖ ^ 2) ∂μ :=
        lintegral_const_mul B (ENNReal.measurable_ofReal.comp (hU.norm.pow_const 2))
      _ = _ := by rw [hMass, mul_one]
  calc
    _ ≤ ∑ _ : Q', B := Finset.sum_le_sum (fun q _ ↦ hValue q)
    _ = _ := by simp [B, I', Q', Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_comm]

/-- The entire upper angular cost is bounded by a universal inverse-square
collar width times the original particle number, uniformly across sectors. -/
theorem exists_sum_lintegral_upperKineticWeight_le_screenGradient_add_count :
    ∃ D > (0 : ℝ), ∀ {m : ℕ} {K r : ℝ}, 0 < K → F.IsCanonicalUpper K →
      0 < r → 6 * r < L.val → 6 * r < M.val →
      ∀ (U : Lp ℂ 2 (Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M))), ‖U‖ = 1 →
        (∑ q : Fin (m + 1) × Fin 3, ∫⁻ x,
          F.kineticWeight (F.upperScreenAngle K r) q x * ENNReal.ofReal (‖U x‖ ^ 2)
            ∂(Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M))) ≤
          (∫⁻ x, ENNReal.ofReal (manyChartScreenGradient (F.upperScreenAngle K r) x) * ENNReal.ofReal (‖U x‖ ^ 2)
            ∂(Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M))) +
            ENNReal.ofReal ((D / K) ^ 2) * (3 * ((m + 1 : ℕ) : ℝ≥0∞)) := by
  obtain ⟨D, hD, hRot⟩ := F.exists_sum_lintegral_kineticWeight_le_screenGradient_add_count
  refine ⟨D, hD, fun {m K r} hK hF hr hrL hrM U hNorm ↦ ?_⟩
  have hφ (c : C) : F.angle c = canonicalExchangeRotationAngle (F.H c) (K / 2) (3 * K / 2) := by
    rw [hF.1 c]
    exact hF.2 c
  simpa only [show 3 * K / 2 - K / 2 = K by ring] using
    hRot (by positivity : 0 < K / 2) (by linarith : K / 2 < 3 * K / 2) hφ (F.upperScreenAngle K r)
      (F.measurable_upperScreenAngle K r) (fun a i j ↦ F.inputDirectionallyDifferentiable_upperScreenAngle hK hF hr hrL hrM i a j)
      U hNorm

/-- The measured nonnegative charge equals the real form increment whenever
the directional weights have their finite sector bounds. -/
theorem ofReal_sum_integral_kineticWeight_eq (θ : Θ) (hθ : ∀ a, Measurable (θ a))
    (hDer : ∀ a i j, InputDirectionallyDifferentiable i j (θ a))
    (B : Q → ℝ) (hB : ∀ q, 0 ≤ B q) (hBound : ∀ q x, F.kineticWeight θ q x ≤ ENNReal.ofReal (B q))
    (U : Lp ℂ 2 ν) :
    ENNReal.ofReal (∑ q : Q, ∫ x, (F.kineticWeight θ q x).toReal * ‖U x‖ ^ 2 ∂ν) =
      ∑ q : Q, ∫⁻ x, F.kineticWeight θ q x * ENNReal.ofReal (‖U x‖ ^ 2) ∂ν := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)))]
  apply Finset.sum_congr rfl
  intro q _
  have hMeas := (F.measurable_kineticWeight θ hθ q (fun a ↦ hDer a q.1 q.2)).ennreal_toReal
  have hInt := integrable_weighted_norm_sq _ hMeas (fun _ ↦ ENNReal.toReal_nonneg)
    (kineticWeight_toReal_le F θ q (hB q) (hBound q)) U
  rw [ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)))]
  apply lintegral_congr
  intro x
  have hFinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hBound q x)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hFinite]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
