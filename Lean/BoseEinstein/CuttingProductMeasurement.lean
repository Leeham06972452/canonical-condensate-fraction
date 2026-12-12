import BoseEinstein.IdealAnnulusPhysicalCellTrace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product-basis measurement by partial integration

For a bounded measurable cut wave, fixing one coordinate gives the left
coefficient as a square-integrable function in the other coordinate.
Parseval on that coordinate and Tonelli yield the left marginal norm
and energy without constructing a partial trace operator.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)

/-- The coefficient obtained by integrating against a wave in one factor. -/
def cutSliceCoefficient (f : X × Y → ℂ) (φ : Lp ℂ 2 μ) (y : Y) : ℂ :=
  ∫ x, conj (φ x) * f (x, y) ∂μ

/-- A coefficient of the product wave basis, evaluated in the two factors. -/
def cutProductCoefficient (f : X × Y → ℂ) (φ : Lp ℂ 2 μ) (χ : Lp ℂ 2 ν) : ℂ :=
  ∫ y, conj (χ y) * cutSliceCoefficient μ f φ y ∂ν

theorem measurable_cutSliceCoefficient {f : X × Y → ℂ} (hf : Measurable f) [SFinite μ]
    (φ : Lp ℂ 2 μ) : Measurable (cutSliceCoefficient μ f φ) := by
  have h : Measurable (fun a : X × Y ↦ conj (φ a.1) * f a) :=
    (continuous_star.measurable.comp ((Lp.stronglyMeasurable φ).measurable.comp measurable_fst)).mul hf
  exact h.stronglyMeasurable.integral_prod_left'.measurable

omit [MeasurableSpace Y] in
private theorem norm_cutSliceCoefficient_le [IsFiniteMeasure μ]
    {f : X × Y → ℂ} {M : ℝ} (hM : ∀ a, ‖f a‖ ≤ M) (φ : Lp ℂ 2 μ) (y : Y) :
    ‖cutSliceCoefficient μ f φ y‖ ≤ M * ∫ x, ‖φ x‖ ∂μ := by
  have hI : Integrable (fun x ↦ ‖φ x‖) μ := ((Lp.memLp φ).integrable (by norm_num)).norm
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hI.const_mul M)
  exact Filter.Eventually.of_forall (fun x ↦ by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (hM (x, y)) (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem memLp_cutSliceCoefficient [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X × Y → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ a, ‖f a‖ ≤ M) (φ : Lp ℂ 2 μ) :
    MemLp (cutSliceCoefficient μ f φ) 2 ν :=
  (memLp_top_of_bound (measurable_cutSliceCoefficient μ hf φ).aestronglyMeasurable
    (M * ∫ x, ‖φ x‖ ∂μ) (Filter.Eventually.of_forall (norm_cutSliceCoefficient_le μ hM φ))).mono_exponent le_top

/-- Summing over the right basis gives the squared norm of the left
coefficient as a function of the right variable. -/
theorem cutProductCoefficient_right_hasSum {J : Type*} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (B : HilbertBasis J ℂ (Lp ℂ 2 ν)) {f : X × Y → ℂ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ a, ‖f a‖ ≤ M) (φ : Lp ℂ 2 μ) :
    HasSum (fun j ↦ ‖cutProductCoefficient μ ν f φ (B j)‖ ^ 2)
      (∫ y, ‖cutSliceCoefficient μ f φ y‖ ^ 2 ∂ν) := by
  let c := cutSliceCoefficient μ f φ
  let hc := memLp_cutSliceCoefficient μ ν hf hM φ
  let g := hc.toLp c
  have h : HasSum (fun j ↦ ‖B.repr g j‖ ^ 2) (‖g‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr g)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h
  have hEq (j : J) : B.repr g j = cutProductCoefficient μ ν f φ (B j) := by
    rw [HilbertBasis.repr_apply_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp] with y hy
    change g y = c y at hy
    rw [hy]
    simp only [RCLike.inner_apply]
    ring
  simpa only [hEq, show ‖g‖ ^ 2 = ∫ y, ‖c y‖ ^ 2 ∂ν from norm_toLp_complex_sq hc] using h

set_option maxHeartbeats 450000 in
/-- The weighted left marginal follows from the right Parseval identity
for its partial coefficients. -/
theorem cutProductCoefficient_left_weight_hasSum_of_right_hasSum {I J : Type*} [Countable I]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (A : I → Lp ℂ 2 μ) (B : J → Lp ℂ 2 ν)
    {f : X × Y → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ a, ‖f a‖ ≤ M)
    (E : I → ℝ) (hE : ∀ i, 0 ≤ E i) {g : Y → ℝ} (hg : Integrable g ν)
    (hSlice : ∀ y, HasSum (fun i ↦ E i * ‖cutSliceCoefficient μ f (A i) y‖ ^ 2) (g y))
    (hRight : ∀ i, HasSum (fun j ↦ ‖cutProductCoefficient μ ν f (A i) (B j)‖ ^ 2)
      (∫ y, ‖cutSliceCoefficient μ f (A i) y‖ ^ 2 ∂ν)) :
    HasSum (fun a : I × J ↦ E a.1 * ‖cutProductCoefficient μ ν f (A a.1) (B a.2)‖ ^ 2)
      (∫ y, g y ∂ν) := by
  let V (i : I) (y : Y) := E i * ‖cutSliceCoefficient μ f (A i) y‖ ^ 2
  let Q (a : I × J) := E a.1 * ‖cutProductCoefficient μ ν f (A a.1) (B a.2)‖ ^ 2
  have hV₀ (i : I) (y : Y) : 0 ≤ V i y := mul_nonneg (hE i) (sq_nonneg _)
  have hQ₀ (a : I × J) : 0 ≤ Q a := mul_nonneg (hE a.1) (sq_nonneg _)
  have hg₀ (y : Y) : 0 ≤ g y := (hSlice y).tsum_eq ▸ tsum_nonneg (fun i ↦ hV₀ i y)
  have hV (i : I) : Integrable (V i) ν :=
    ((memLp_cutSliceCoefficient μ ν hf hM (A i)).integrable_norm_pow (by norm_num)).const_mul (E i)
  have hQP (i : I) : HasSum (fun j ↦ Q (i, j)) (∫ y, V i y ∂ν) := by
    rw [show (∫ y, V i y ∂ν) = E i * ∫ y, ‖cutSliceCoefficient μ f (A i) y‖ ^ 2 ∂ν from integral_const_mul _ _]
    exact (hRight i).mul_left (E i)
  have hQP' (i : I) : (∑' j, ENNReal.ofReal (Q (i, j))) = ∫⁻ y, ENNReal.ofReal (V i y) ∂ν := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hQ₀ (i, j)) (hQP i).summable, (hQP i).tsum_eq,
      ofReal_integral_eq_lintegral_ofReal (hV i) (Filter.Eventually.of_forall (hV₀ i))]
  have hG (y : Y) : (∑' i, ENNReal.ofReal (V i y)) = ENNReal.ofReal (g y) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hV₀ i y) (hSlice y).summable, (hSlice y).tsum_eq]
  have hMeas (i : I) : Measurable (fun y ↦ ENNReal.ofReal (V i y)) :=
    (measurable_const.mul (((measurable_cutSliceCoefficient μ hf (A i)).norm).pow_const _)).ennreal_ofReal
  have hSum : (∑' a, ENNReal.ofReal (Q a)) = ENNReal.ofReal (∫ y, g y ∂ν) := by
    rw [ENNReal.tsum_prod', show
      (∑' i, ∑' j, ENNReal.ofReal (Q (i, j))) = ∑' i, ∫⁻ y, ENNReal.ofReal (V i y) ∂ν from tsum_congr hQP',
      ← lintegral_tsum (fun i ↦ (hMeas i).aemeasurable)]
    simp_rw [hG]
    exact (ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hg₀)).symm
  have h := ENNReal.hasSum_toReal (f := fun a ↦ ENNReal.ofReal (Q a)) (hSum ▸ ENNReal.ofReal_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), hSum,
    ENNReal.toReal_ofReal (integral_nonneg hg₀)] at h
  simpa only [ENNReal.toReal_ofReal (hQ₀ _), Q] using h

/-- The weighted left marginal of the product measurement is obtained
by integrating the weighted left coefficient norm of each slice. -/
theorem cutProductCoefficient_left_weight_hasSum {I J : Type*} [Countable I]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (A : I → Lp ℂ 2 μ) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    {f : X × Y → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ a, ‖f a‖ ≤ M)
    (E : I → ℝ) (hE : ∀ i, 0 ≤ E i) {g : Y → ℝ} (hg : Integrable g ν)
    (hSlice : ∀ y, HasSum (fun i ↦ E i * ‖cutSliceCoefficient μ f (A i) y‖ ^ 2) (g y)) :
    HasSum (fun a : I × J ↦ E a.1 * ‖cutProductCoefficient μ ν f (A a.1) (B a.2)‖ ^ 2)
      (∫ y, g y ∂ν) :=
  cutProductCoefficient_left_weight_hasSum_of_right_hasSum μ ν A B hf hM E hE hg hSlice
    (fun i ↦ cutProductCoefficient_right_hasSum μ ν B hf hM (A i))

end
end BoseEinstein
