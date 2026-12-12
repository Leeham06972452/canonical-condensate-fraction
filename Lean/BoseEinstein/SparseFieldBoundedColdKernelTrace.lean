import BoseEinstein.SparseFieldColdKernelTrace
import BoseEinstein.SparseFieldBoundedColdTiltedSpectral

/-! Testing the actual bounded-interaction attractive kernel in its bosonic spectrum. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate InnerProductSpace ENNReal

open private bosonicSymmetrization_mem from BoseEinstein.BosonicProjection
open private integrable_weighted_rankOne integral_norm_le_volume_add_norm_sq inner_conj_toLp_eq_integral
  from BoseEinstein.HardSphereSpectralKernelTest

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def symmetrizedBoundedAttractiveKernelRow (b : Box) (v : BoundedRepulsion)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (X : Configuration b) : BosonicL2 b :=
  let r := staticProbeKernelRow b (.bounded v) (measurable_const.sub hf)
    (fun x ↦ sub_nonneg.mpr (hfC x)) ht X
  (Real.exp (t * C * b.particles) : ℂ) • ⟨bosonicSymmetrization b r, bosonicSymmetrization_mem b r⟩

private theorem symmetrizedBoundedAttractiveKernelRow_ae (b : Box) (v : BoundedRepulsion)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (X : Configuration b) :
    (symmetrizedBoundedAttractiveKernelRow b v hf hfC ht X).val =ᵐ[volume]
      fun Y ↦ (symmetrizedAttractiveKernel b (.bounded v) t f (X, Y) : ℂ) := by
  let hw : Measurable (fun x ↦ C - f x) := measurable_const.sub hf
  let hw₀ := fun x ↦ sub_nonneg.mpr (hfC x)
  let r := staticProbeKernelRow b (.bounded v) hw hw₀ ht X
  let q := Real.exp (t * C * b.particles)
  have hRel : ∀ᵐ Y ∂(volume : Measure (Configuration b)), ∀ σ : Equiv.Perm (Fin b.particles),
      r (relabelConfiguration b σ Y) =
        ((wholePeriodInteractingFieldKernel b (.bounded v) t (fun x ↦ C - f x)
          (X, relabelConfiguration b σ Y)).toReal : ℂ) :=
    ae_all_iff.mpr (fun σ ↦ (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae
      (staticProbeKernelRow_ae b (.bounded v) hw hw₀ ht X))
  change ((q : ℂ) • bosonicSymmetrization b r) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (q : ℂ) (bosonicSymmetrization b r), bosonicSymmetrization_ae_eq b r, hRel]
    with Y hScale hSym hRelY
  rw [hScale, Pi.smul_apply, smul_eq_mul, hSym, symmetrizedAttractiveKernel]
  simp_rw [staticFieldEndpointKernel_toReal_attractive b (.bounded v) t hf hf₀ hfC, hRelY]
  push_cast
  rw [← Finset.mul_sum]
  simp only [q, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private theorem inner_symmetrizedBoundedAttractiveKernelRow (b : Box) (v : BoundedRepulsion)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (u : BosonicL2 b) :
    (staticProbeBoundedAttractiveHeat b v hf hfC ht u).val =ᵐ[volume]
      fun X ↦ ⟪symmetrizedBoundedAttractiveKernelRow b v hf hfC ht X, u⟫_ℂ := by
  let hw : Measurable (fun x ↦ C - f x) := measurable_const.sub hf
  let hw₀ := fun x ↦ sub_nonneg.mpr (hfC x)
  let q := Real.exp (t * C * b.particles)
  let g := staticProbePathOperator b (.bounded v) hw hw₀ ht u.val
  change ((q : ℂ) • g) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (q : ℂ) g,
    staticProbePathOperator_ae_row b (.bounded v) hw hw₀ ht u.val] with X hScale hRow
  let r := staticProbeKernelRow b (.bounded v) hw hw₀ ht X
  let s : BosonicL2 b := ⟨bosonicSymmetrization b r, bosonicSymmetrization_mem b r⟩
  change g X = ⟪r, u.val⟫_ℂ at hRow
  change ((q : ℂ) • g) X = ⟪(q : ℂ) • s, u⟫_ℂ
  rw [hScale, Pi.smul_apply, smul_eq_mul, hRow]
  change (q : ℂ) * ⟪r, u.val⟫_ℂ = ⟪(q : ℂ) • bosonicSymmetrization b r, u.val⟫_ℂ
  rw [inner_smul_left, Complex.conj_ofReal]
  congr 1
  change ⟪r, u.val⟫_ℂ = ⟪bosonicSymmetrization b r, u.val⟫_ℂ
  rw [bosonicSymmetrization_eq_starProjection]
  exact ((bosonicSubmodule b).inner_orthogonalProjectionOnto_eq_of_mem_right u r).symm

set_option maxHeartbeats 1600000 in
private theorem symmetrizedBoundedAttractiveKernelRow_hasSum_ae (b : Box) (v : BoundedRepulsion)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) {I : Type} [Countable I]
    (B : HilbertBasis I ℂ (BosonicL2 b)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeBoundedAttractiveHeat b v hf hfC ht (B i) = (Real.exp (-t * E i) : ℂ) • B i) :
    let J := (bosonicSubmodule b).subtypeL
    ∀ᵐ X ∂(volume : Measure (Configuration b)), HasSum
      (fun i ↦ conj ((Real.exp (-t * E i) : ℂ) * J (B i) X) • J (B i))
      (symmetrizedBoundedAttractiveKernelRow b v hf hfC ht X).val := by
  intro J
  have hCoef (i : I) : ∀ᵐ X ∂(volume : Measure (Configuration b)),
      ⟪symmetrizedBoundedAttractiveKernelRow b v hf hfC ht X, B i⟫_ℂ =
        (Real.exp (-t * E i) : ℂ) * J (B i) X := by
    have hHeat := inner_symmetrizedBoundedAttractiveKernelRow b v hf hfC ht (B i)
    rw [hEigen i] at hHeat
    filter_upwards [hHeat, Lp.coeFn_smul (Real.exp (-t * E i) : ℂ) (J (B i))] with X hX hS
    exact hX.symm.trans hS
  filter_upwards [ae_all_iff.mpr hCoef] with X hX
  let r := symmetrizedBoundedAttractiveKernelRow b v hf hfC ht X
  have hR : J r = (symmetrizedBoundedAttractiveKernelRow b v hf hfC ht X).val := rfl
  have hrepr (i : I) : B.repr r i = conj ((Real.exp (-t * E i) : ℂ) * J (B i) X) := by
    rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm (B i) r]
    exact congrArg conj (hX i)
  simpa only [map_smul, hrepr, hR] using (B.hasSum_repr r).mapL J

set_option maxHeartbeats 1400000 in
private theorem symmetrizedBoundedAttractiveKernelRow_test_hasSum_ae (b : Box) (v : BoundedRepulsion)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) {I : Type} [Countable I]
    (B : HilbertBasis I ℂ (BosonicL2 b)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeBoundedAttractiveHeat b v hf hfC ht (B i) = (Real.exp (-t * E i) : ℂ) • B i)
    {F : LabelledEndpoints b → ℂ} {M : ℝ} (hF : Measurable F) (hB : ∀ p, ‖F p‖ ≤ M) :
    let u (i : I) := (bosonicSubmodule b).subtypeL (B i)
    let w (i : I) := Real.exp (-t * E i)
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      HasSum (fun i ↦ ∫ Y, (w i : ℂ) * conj (u i X) * u i Y * F (X, Y))
        (∫ Y, (symmetrizedAttractiveKernel b (.bounded v) t f (X, Y) : ℂ) * F (X, Y)) := by
  intro u w
  filter_upwards [symmetrizedBoundedAttractiveKernelRow_hasSum_ae b v hf hfC ht B E hEigen] with X hX
  let g (Y : Configuration b) := F (X, Y)
  have hg : Measurable g := hF.comp (measurable_const.prodMk measurable_id)
  have hg₂ : MemLp (fun Y ↦ conj (g Y)) 2 (volume : Measure (Configuration b)) :=
    MemLp.of_bound (Complex.continuous_conj.measurable.comp hg).aestronglyMeasurable M
      (Eventually.of_forall (fun Y ↦ by simpa only [Complex.norm_conj] using hB (X, Y)))
  let z := hg₂.toLp (fun Y ↦ conj (g Y))
  let r := (symmetrizedBoundedAttractiveKernelRow b v hf hfC ht X).val
  have hCoeff : HasSum (fun i ↦ conj ((w i : ℂ) * u i X) • u i) r := hX
  have hMap := hCoeff.mapL (innerSL ℂ z)
  have hR : innerSL ℂ z r = ∫ Y, (symmetrizedAttractiveKernel b (.bounded v) t f (X, Y) : ℂ) * g Y := by
    rw [innerSL_apply_apply, inner_conj_toLp_eq_integral hg₂]
    apply integral_congr_ae
    filter_upwards [symmetrizedBoundedAttractiveKernelRow_ae b v hf hf₀ hfC ht X] with Y hY
    rw [show r Y = _ from hY]
  rw [hR] at hMap
  convert hMap using 1
  funext i
  rw [map_smul, innerSL_apply_apply, inner_conj_toLp_eq_integral hg₂, smul_eq_mul, map_mul,
    Complex.conj_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun Y ↦ mul_assoc ((w i : ℂ) * conj (u i X)) (u i Y) (g Y))

set_option maxHeartbeats 1900000 in
/-- A bounded measurable test of the actual signed symmetrized endpoint kernel
can be integrated term by term in its physical heat basis. -/
theorem integral_symmetrizedBoundedAttractiveKernel_eq_tsum (b : Box) (v : BoundedRepulsion)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) {I : Type} [Countable I]
    (B : HilbertBasis I ℂ (BosonicL2 b)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeBoundedAttractiveHeat b v hf hfC ht (B i) = (Real.exp (-t * E i) : ℂ) • B i)
    (hW : Summable (fun i ↦ Real.exp (-t * E i)))
    {F : LabelledEndpoints b → ℂ} {M : ℝ} (hM : 0 ≤ M) (hF : Measurable F) (hB : ∀ p, ‖F p‖ ≤ M) :
    let u (i : I) := (bosonicSubmodule b).subtypeL (B i)
    let w (i : I) := Real.exp (-t * E i)
    (∫ p, (symmetrizedAttractiveKernel b (.bounded v) t f p : ℂ) * F p ∂EndpointVolume b) =
      ∑' i, ∫ p, (w i : ℂ) * conj (u i p.1) * u i p.2 * F p ∂EndpointVolume b := by
  intro u w
  let μ := (volume : Measure (Configuration b))
  let K (p : LabelledEndpoints b) := (symmetrizedAttractiveKernel b (.bounded v) t f p : ℂ) * F p
  let D (i : I) (p : LabelledEndpoints b) := (w i : ℂ) * conj (u i p.1) * u i p.2 * F p
  let A (i : I) (X : Configuration b) := ∫ Y, D i (X, Y) ∂μ
  let R := μ.real univ + 1
  have hInt (i : I) : Integrable (u i) μ := (Lp.memLp (u i)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hR (i : I) : (∫ X, ‖u i X‖ ∂μ) ≤ R := by
    have hNorm : ‖u i‖ = 1 := B.orthonormal.norm_eq_one i
    simpa only [hNorm, one_pow, R] using integral_norm_le_volume_add_norm_sq (u i)
  have hD (i : I) := integrable_weighted_rankOne (hInt i) hF hB (w i) (Real.exp_pos _).le
  have hAB (i : I) : (∫ X, ‖A i X‖ ∂μ) ≤ M * R ^ 2 * w i := by
    have hDi := (hD i).1
    calc
      _ ≤ ∫ X, ∫ Y, ‖D i (X, Y)‖ ∂μ ∂μ :=
        integral_mono hDi.integral_prod_left.norm hDi.integral_norm_prod_left
          (fun X ↦ norm_integral_le_integral_norm _)
      _ = ∫ p, ‖D i p‖ ∂μ.prod μ := (integral_prod _ hDi.norm).symm
      _ ≤ M * (∫ X, ‖u i X‖ ∂μ) ^ 2 * w i := (hD i).2
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (integral_nonneg (fun X ↦ norm_nonneg (u i X))) (hR i) 2) hM)
        (Real.exp_pos _).le
  have hSum : Summable (fun i ↦ ∫ X, ‖A i X‖ ∂μ) :=
    (hW.mul_left (M * R ^ 2)).of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hAB
  have hA : HasSum (fun i ↦ ∫ X, A i X ∂μ) (∫ X, ∑' i, A i X ∂μ) :=
    hasSum_integral_of_summable_integral_norm (fun i ↦ (hD i).1.integral_prod_left) hSum
  have hRows : (fun X ↦ ∑' i, A i X) =ᵐ[μ] fun X ↦ ∫ Y, K (X, Y) ∂μ := by
    filter_upwards [symmetrizedBoundedAttractiveKernelRow_test_hasSum_ae b v hf hf₀ hfC ht B E hEigen hF hB] with X hX
    exact hX.tsum_eq
  obtain ⟨L, hL, hKB⟩ := symmetrizedAttractiveKernel_bounded b (.bounded v) ht hf hf₀ hfC
  have hKi : Integrable K (μ.prod μ) := by
    have hKm : Measurable K := (Complex.continuous_ofReal.measurable.comp
      (measurable_symmetrizedAttractiveKernel b (.bounded v) t hf hf₀ hfC)).mul hF
    apply (integrable_const (L * M)).mono' hKm.aestronglyMeasurable
    refine Eventually.of_forall (fun p ↦ ?_)
    change ‖(symmetrizedAttractiveKernel b (.bounded v) t f p : ℂ) * F p‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (symmetrizedAttractiveKernel_nonneg b (.bounded v) t f p)]
    exact mul_le_mul (hKB p) (hB p) (norm_nonneg _) hL
  change (∫ p, K p ∂μ.prod μ) = ∑' i, ∫ p, D i p ∂μ.prod μ
  calc
    _ = ∫ X, ∫ Y, K (X, Y) ∂μ ∂μ := integral_prod _ hKi
    _ = ∫ X, ∑' i, A i X ∂μ := (integral_congr_ae hRows).symm
    _ = ∑' i, ∫ X, A i X ∂μ := hA.tsum_eq.symm
    _ = _ := tsum_congr (fun i ↦ (integral_prod _ (hD i).1).symm)

end
end BoseEinstein

