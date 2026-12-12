import BoseEinstein.HardSphereSpectralKernelRows
import OAI.Analysis.HardSphere.Geometry.NormSqIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrating the hard-sphere spectral expansion against endpoint tests
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate InnerProductSpace ENNReal

noncomputable section

private theorem integral_norm_le_volume_add_norm_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (u : Lp ℂ 2 μ) :
    (∫ x, ‖u x‖ ∂μ) ≤ μ.real univ + ‖u‖ ^ 2 := by
  have hI := (Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hSq := (Lp.memLp u).norm.integrable_sq
  calc
    _ ≤ ∫ x, 1 + ‖u x‖ ^ 2 ∂μ := by
      apply integral_mono hI.norm ((integrable_const 1).add hSq)
      intro x
      change ‖u x‖ ≤ 1 + ‖u x‖ ^ 2
      nlinarith [sq_nonneg (‖u x‖ - 1 / 2)]
    _ = _ := by
      rw [integral_add (integrable_const 1) hSq, integral_const, smul_eq_mul, mul_one,
        OAI.IndicatorStrong.norm_sq_integral]

private theorem summable_hardSphereHeatWeights (b : Box) (a : {a : ℝ // 0 < a}) {t : ℝ}
    (ht : 0 < t) : Summable (fun i ↦ Real.exp (-t * hardSphereEigenenergy b a i)) := by
  let T : Temperature := ⟨t⁻¹, inv_pos.mpr ht⟩
  have h : (fun i ↦ Real.exp (-t * hardSphereEigenenergy b a i)) =
      boltzmannWeight (hardSphereEigenenergy b a) T := by
    funext i
    change Real.exp (-t * hardSphereEigenenergy b a i) =
      Real.exp (-hardSphereEigenenergy b a i / t⁻¹)
    rw [div_inv_eq_mul, mul_comm (-hardSphereEigenenergy b a i), mul_neg, neg_mul]
  exact h ▸ (hardSphereBoltzmannTrace b a T).1

private theorem inner_conj_toLp_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℂ} (hF : MemLp (fun x ↦ conj (F x)) 2 μ) (u : Lp ℂ 2 μ) :
    ⟪hF.toLp (fun x ↦ conj (F x)), u⟫_ℂ = ∫ x, u x * F x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [RCLike.inner_apply, hx]
  exact congrArg (fun z : ℂ ↦ u x * z) (star_star (F x))

set_option maxHeartbeats 950000 in
private theorem projectedHardSphereKernelRow_test_hasSum_ae (b : Box)
    (a : {a : ℝ // 0 < a}) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {F : LabelledEndpoints b → ℂ} {C : ℝ} (hF : Measurable F) (hB : ∀ p, ‖F p‖ ≤ C) :
    let u (i : HardSphereEigenIndex b a) := (hardSphereEigenvector b a i).val
    let w (i : HardSphereEigenIndex b a) := Real.exp (-(s + t) * hardSphereEigenenergy b a i)
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      HasSum (fun i ↦ ∫ Y, (w i : ℂ) * conj (u i X) * u i Y * F (X, Y))
        (∫ Y, (symmetrizedHeatKernel b (.hardSphere a) (s + t) (X, Y) : ℂ) * F (X, Y)) := by
  intro u w
  filter_upwards [projectedHardSphereKernelRow_hasSum_ae b a hs ht] with X hX
  let f (Y : Configuration b) := F (X, Y)
  have hf : Measurable f := hF.comp (measurable_const.prodMk measurable_id)
  have hf₂ : MemLp (fun Y ↦ conj (f Y)) 2 (volume : Measure (Configuration b)) :=
    MemLp.of_bound (Complex.continuous_conj.measurable.comp hf).aestronglyMeasurable C
      (Eventually.of_forall (fun Y ↦ by simpa only [Complex.norm_conj] using hB (X, Y)))
  let g := hf₂.toLp (fun Y ↦ conj (f Y))
  let r := (projectedHeatKernelRow b (.hardSphere a) (add_pos hs ht) X).val
  have hCoeff : HasSum (fun i ↦ conj ((w i : ℂ) * u i X) • u i) r := hX
  have hMap := hCoeff.mapL (innerSL ℂ g)
  have hR : innerSL ℂ g r =
      ∫ Y, (symmetrizedHeatKernel b (.hardSphere a) (s + t) (X, Y) : ℂ) * f Y := by
    rw [innerSL_apply_apply, inner_conj_toLp_eq_integral hf₂]
    apply integral_congr_ae
    filter_upwards [projectedHeatKernelRow_ae_symmetrizedKernel b (.hardSphere a) (add_pos hs ht) X]
      with Y hY
    rw [show r Y = _ from hY]
  rw [hR] at hMap
  convert hMap using 1
  funext i
  rw [map_smul, innerSL_apply_apply, inner_conj_toLp_eq_integral hf₂, smul_eq_mul, map_mul,
    Complex.conj_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun Y ↦ mul_assoc ((w i : ℂ) * conj (u i X)) (u i Y) (f Y))

private theorem integrable_weighted_rankOne {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {u : X → ℂ} (hu : Integrable u μ) {F : X × X → ℂ} {C : ℝ}
    (hF : Measurable F) (hB : ∀ p, ‖F p‖ ≤ C) (w : ℝ) (hw : 0 ≤ w) :
    let D (p : X × X) := (w : ℂ) * conj (u p.1) * u p.2 * F p
    Integrable D (μ.prod μ) ∧
      (∫ p, ‖D p‖ ∂μ.prod μ) ≤ C * (∫ x, ‖u x‖ ∂μ) ^ 2 * w := by
  intro D
  let G (p : X × X) := (C * w) * (‖u p.1‖ * ‖u p.2‖)
  have hG : Integrable G (μ.prod μ) := (hu.norm.mul_prod hu.norm).const_mul _
  have hU₁ := hu.aestronglyMeasurable.comp_fst (ν := μ)
  have hU₂ := hu.aestronglyMeasurable.comp_snd (μ := μ)
  have hD : AEStronglyMeasurable D (μ.prod μ) :=
    (((Complex.continuous_conj.comp_aestronglyMeasurable hU₁).const_mul _).mul hU₂).mul
      hF.aestronglyMeasurable
  have hDG (p : X × X) : ‖D p‖ ≤ G p := by
    change ‖(w : ℂ) * conj (u p.1) * u p.2 * F p‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg hw]
    calc
      _ ≤ w * ‖u p.1‖ * ‖u p.2‖ * C := mul_le_mul_of_nonneg_left (hB p) (by positivity)
      _ = G p := by dsimp only [G]; ring
  have hDI := hG.mono' hD (Eventually.of_forall hDG)
  refine ⟨hDI, (integral_mono hDI.norm hG hDG).trans_eq ?_⟩
  change (∫ p : X × X, (C * w) * (‖u p.1‖ * ‖u p.2‖) ∂μ.prod μ) = _
  rw [integral_const_mul, integral_prod_mul (fun x ↦ ‖u x‖) (fun x ↦ ‖u x‖)]
  ring

set_option maxHeartbeats 1100000 in
/-- The physical symmetrized endpoint kernel may be tested termwise
against any bounded measurable complex function of the two endpoints. -/
theorem integral_symmetrizedHardSphereKernel_eq_tsum (b : Box)
    (a : {a : ℝ // 0 < a}) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {F : LabelledEndpoints b → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hF : Measurable F) (hB : ∀ p, ‖F p‖ ≤ C) :
    let u (i : HardSphereEigenIndex b a) := (hardSphereEigenvector b a i).val
    let w (i : HardSphereEigenIndex b a) := Real.exp (-(s + t) * hardSphereEigenenergy b a i)
    (∫ p, (symmetrizedHeatKernel b (.hardSphere a) (s + t) p : ℂ) * F p ∂EndpointVolume b) =
      ∑' i, ∫ p, (w i : ℂ) * conj (u i p.1) * u i p.2 * F p ∂EndpointVolume b := by
  intro u w
  let _ := countable_hardSphereEigenIndex b a
  let μ := (volume : Measure (Configuration b))
  let K (p : LabelledEndpoints b) := (symmetrizedHeatKernel b (.hardSphere a) (s + t) p : ℂ) * F p
  let D (i : HardSphereEigenIndex b a) (p : LabelledEndpoints b) :=
    (w i : ℂ) * conj (u i p.1) * u i p.2 * F p
  let A (i : HardSphereEigenIndex b a) (X : Configuration b) := ∫ Y, D i (X, Y) ∂μ
  let R := μ.real univ + 1
  have hInt (i : HardSphereEigenIndex b a) : Integrable (u i) μ :=
    (Lp.memLp (u i)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hR (i : HardSphereEigenIndex b a) : (∫ X, ‖u i X‖ ∂μ) ≤ R := by
    have hNorm : ‖u i‖ = 1 := (orthonormal_hardSphereEigenvector b a).norm_eq_one i
    simpa only [hNorm, one_pow, R] using integral_norm_le_volume_add_norm_sq (u i)
  have hD (i : HardSphereEigenIndex b a) := integrable_weighted_rankOne (hInt i) hF hB (w i)
    (Real.exp_pos _).le
  have hAB (i : HardSphereEigenIndex b a) :
      (∫ X, ‖A i X‖ ∂μ) ≤ C * R ^ 2 * w i := by
    have hDi := (hD i).1
    calc
      _ ≤ ∫ X, ∫ Y, ‖D i (X, Y)‖ ∂μ ∂μ :=
        integral_mono hDi.integral_prod_left.norm hDi.integral_norm_prod_left
          (fun X ↦ norm_integral_le_integral_norm _)
      _ = ∫ p, ‖D i p‖ ∂μ.prod μ := (integral_prod _ hDi.norm).symm
      _ ≤ C * (∫ X, ‖u i X‖ ∂μ) ^ 2 * w i := (hD i).2
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (integral_nonneg (fun X ↦ norm_nonneg (u i X))) (hR i) 2) hC)
        (Real.exp_pos _).le
  have hSum : Summable (fun i ↦ ∫ X, ‖A i X‖ ∂μ) :=
    ((summable_hardSphereHeatWeights b a (add_pos hs ht)).mul_left (C * R ^ 2)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hAB
  have hA : HasSum (fun i ↦ ∫ X, A i X ∂μ) (∫ X, ∑' i, A i X ∂μ) :=
    hasSum_integral_of_summable_integral_norm (fun i ↦ (hD i).1.integral_prod_left) hSum
  have hRows : (fun X ↦ ∑' i, A i X) =ᵐ[μ] fun X ↦ ∫ Y, K (X, Y) ∂μ := by
    filter_upwards [projectedHardSphereKernelRow_test_hasSum_ae b a hs ht hF hB] with X hX
    exact hX.tsum_eq
  obtain ⟨M, hM, hKB⟩ := symmetrizedHeatKernel_bounded b (.hardSphere a) (add_pos hs ht)
  have hKi : Integrable K (μ.prod μ) := by
    have hKm : Measurable K := (Complex.continuous_ofReal.measurable.comp
      (measurable_symmetrizedHeatKernel b (.hardSphere a) (s + t))).mul hF
    apply (integrable_const (M * C)).mono' hKm.aestronglyMeasurable
    refine Eventually.of_forall (fun p ↦ ?_)
    change ‖(symmetrizedHeatKernel b (.hardSphere a) (s + t) p : ℂ) * F p‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (symmetrizedHeatKernel_nonneg b (.hardSphere a) _ _)]
    exact mul_le_mul (hKB p) (hB p) (norm_nonneg _) hM
  change (∫ p, K p ∂μ.prod μ) = ∑' i, ∫ p, D i p ∂μ.prod μ
  calc
    _ = ∫ X, ∫ Y, K (X, Y) ∂μ ∂μ := integral_prod _ hKi
    _ = ∫ X, ∑' i, A i X ∂μ := (integral_congr_ae hRows).symm
    _ = ∑' i, ∫ X, A i X ∂μ := hA.tsum_eq.symm
    _ = _ := tsum_congr (fun i ↦ (integral_prod _ (hD i).1).symm)

end
end BoseEinstein
