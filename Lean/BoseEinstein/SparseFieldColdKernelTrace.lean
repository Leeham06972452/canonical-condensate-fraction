import BoseEinstein.SparseFieldColdTiltedSpectral
import BoseEinstein.HardSphereSpectralKernelTest

/-! Testing actual attractive kernel rows in the physical hard-sphere eigenbasis. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate InnerProductSpace ENNReal

open private bosonicSymmetrization_mem from BoseEinstein.BosonicProjection
open private wholePeriodInteractingFieldKernel_hardSphere_eq_zero_of_not_mem
  from BoseEinstein.StaticProbeHardSphereHeat
open private staticProbeKernel_measurable staticProbeKernel_norm_bound staticProbeRowAverage_eq_inner
  from BoseEinstein.StaticProbePathOperator
open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity
open private integrable_weighted_rankOne integral_norm_le_volume_add_norm_sq inner_conj_toLp_eq_integral
  from BoseEinstein.HardSphereSpectralKernelTest

noncomputable section

/-- The actual signed endpoint kernel with the closing permutation average. -/
def symmetrizedAttractiveKernel (b : Box) (v : Interaction) (t : ℝ)
    (f : Torus b.side → ℝ) (p : LabelledEndpoints b) : ℝ :=
  (b.particles.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin b.particles),
    (staticFieldEndpointKernel b v t f t (p.1, relabelConfiguration b σ p.2)).toReal

theorem staticFieldEndpointKernel_toReal_attractive (b : Box) (v : Interaction) (t : ℝ)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (p : LabelledEndpoints b) :
    (staticFieldEndpointKernel b v t f t p).toReal =
      Real.exp (t * C * b.particles) * (wholePeriodInteractingFieldKernel b v t (fun x ↦ C - f x) p).toReal := by
  rw [wholePeriodInteractingFieldKernel_attractive_eq_complement b v t hf hf₀ hfC,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private def symmetrizedAttractiveKernelRow (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (X : Configuration b) : BosonicL2 b :=
  let r := staticProbeKernelRow b (.hardSphere a) (measurable_const.sub hf)
    (fun x ↦ sub_nonneg.mpr (hfC x)) ht X
  (Real.exp (t * C * b.particles) : ℂ) • ⟨bosonicSymmetrization b r, bosonicSymmetrization_mem b r⟩

private theorem symmetrizedAttractiveKernelRow_ae (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (X : Configuration b) :
    (symmetrizedAttractiveKernelRow b a hf hfC ht X).val =ᵐ[volume]
      fun Y ↦ (symmetrizedAttractiveKernel b (.hardSphere a) t f (X, Y) : ℂ) := by
  let hw : Measurable (fun x ↦ C - f x) := measurable_const.sub hf
  let hw₀ := fun x ↦ sub_nonneg.mpr (hfC x)
  let r := staticProbeKernelRow b (.hardSphere a) hw hw₀ ht X
  let q := Real.exp (t * C * b.particles)
  have hRel : ∀ᵐ Y ∂(volume : Measure (Configuration b)), ∀ σ : Equiv.Perm (Fin b.particles),
      r (relabelConfiguration b σ Y) =
        ((wholePeriodInteractingFieldKernel b (.hardSphere a) t (fun x ↦ C - f x)
          (X, relabelConfiguration b σ Y)).toReal : ℂ) :=
    ae_all_iff.mpr (fun σ ↦ (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae
      (staticProbeKernelRow_ae b (.hardSphere a) hw hw₀ ht X))
  change ((q : ℂ) • bosonicSymmetrization b r) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (q : ℂ) (bosonicSymmetrization b r), bosonicSymmetrization_ae_eq b r, hRel]
    with Y hScale hSym hRelY
  rw [hScale, Pi.smul_apply, smul_eq_mul, hSym, symmetrizedAttractiveKernel]
  simp_rw [staticFieldEndpointKernel_toReal_attractive b (.hardSphere a) t hf hf₀ hfC, hRelY]
  push_cast
  rw [← Finset.mul_sum]
  simp only [q, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private theorem symmetrizedAttractiveKernelRow_mem_hardSphere (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (X : Configuration b) :
    symmetrizedAttractiveKernelRow b a hf hfC ht X ∈ hardSphereSubmodule b a.val := by
  apply (mem_hardSphereSubmodule b a.val _).mpr
  filter_upwards [symmetrizedAttractiveKernelRow_ae b a hf hf₀ hfC ht X] with Y hY hOutside
  rw [hY, symmetrizedAttractiveKernel]
  have hZero (σ : Equiv.Perm (Fin b.particles)) :
      staticFieldEndpointKernel b (.hardSphere a) t f t (X, relabelConfiguration b σ Y) = 0 := by
    let hw : Measurable (fun x ↦ C - f x) := measurable_const.sub hf
    rw [wholePeriodInteractingFieldKernel_attractive_eq_complement b (.hardSphere a) t hf hf₀ hfC,
      wholePeriodInteractingFieldKernel_symm b (.hardSphere a) t hw (X, relabelConfiguration b σ Y)]
    change _ * wholePeriodInteractingFieldKernel b (.hardSphere a) t (fun x ↦ C - f x)
      (relabelConfiguration b σ Y, X) = 0
    rw [wholePeriodInteractingFieldKernel_hardSphere_eq_zero_of_not_mem b a hw ht
      _ _ (fun h ↦ hOutside ((relabelConfiguration_mem_hardSphereDomain b a.val σ Y).mp h)), mul_zero]
  simp only [hZero, ENNReal.toReal_zero, Finset.sum_const_zero, mul_zero, Complex.ofReal_zero]

private theorem inner_symmetrizedAttractiveKernelRow (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) (u : HardSphereL2 b a.val) :
    (staticProbeAttractiveHeat b a hf hfC ht u).val.val =ᵐ[volume]
      fun X ↦ ⟪symmetrizedAttractiveKernelRow b a hf hfC ht X, u.val⟫_ℂ := by
  let hw : Measurable (fun x ↦ C - f x) := measurable_const.sub hf
  let hw₀ := fun x ↦ sub_nonneg.mpr (hfC x)
  let q := Real.exp (t * C * b.particles)
  let g := staticProbePathOperator b (.hardSphere a) hw hw₀ ht u.val.val
  change ((q : ℂ) • g) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul (q : ℂ) g,
    staticProbePathOperator_ae_row b (.hardSphere a) hw hw₀ ht u.val.val] with X hScale hRow
  let r := staticProbeKernelRow b (.hardSphere a) hw hw₀ ht X
  let s : BosonicL2 b := ⟨bosonicSymmetrization b r, bosonicSymmetrization_mem b r⟩
  change g X = ⟪r, u.val.val⟫_ℂ at hRow
  change ((q : ℂ) • g) X = ⟪(q : ℂ) • s, u.val⟫_ℂ
  rw [hScale, Pi.smul_apply, smul_eq_mul, hRow]
  change (q : ℂ) * ⟪r, u.val.val⟫_ℂ = ⟪(q : ℂ) • bosonicSymmetrization b r, u.val.val⟫_ℂ
  rw [inner_smul_left, Complex.conj_ofReal]
  congr 1
  change ⟪r, u.val.val⟫_ℂ = ⟪bosonicSymmetrization b r, u.val.val⟫_ℂ
  rw [bosonicSymmetrization_eq_starProjection]
  exact ((bosonicSubmodule b).inner_orthogonalProjectionOnto_eq_of_mem_right u.val r).symm

set_option maxHeartbeats 1600000 in
private theorem symmetrizedAttractiveKernelRow_hasSum_ae (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) {I : Type} [Countable I]
    (B : HilbertBasis I ℂ (HardSphereL2 b a.val)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeAttractiveHeat b a hf hfC ht (B i) = (Real.exp (-t * E i) : ℂ) • B i) :
    let J := hardSphereZeroExtension b a
    ∀ᵐ X ∂(volume : Measure (Configuration b)), HasSum
      (fun i ↦ conj ((Real.exp (-t * E i) : ℂ) * J (B i) X) • J (B i))
      (symmetrizedAttractiveKernelRow b a hf hfC ht X).val := by
  intro J
  have hCoef (i : I) : ∀ᵐ X ∂(volume : Measure (Configuration b)),
      ⟪symmetrizedAttractiveKernelRow b a hf hfC ht X, (B i).val⟫_ℂ =
        (Real.exp (-t * E i) : ℂ) * J (B i) X := by
    have hHeat := inner_symmetrizedAttractiveKernelRow b a hf hfC ht (B i)
    rw [hEigen i] at hHeat
    filter_upwards [hHeat, Lp.coeFn_smul (Real.exp (-t * E i) : ℂ) (J (B i))] with X hX hS
    exact hX.symm.trans hS
  filter_upwards [ae_all_iff.mpr hCoef] with X hX
  let r : HardSphereL2 b a.val := ⟨symmetrizedAttractiveKernelRow b a hf hfC ht X,
    symmetrizedAttractiveKernelRow_mem_hardSphere b a hf hf₀ hfC ht X⟩
  have hR : J r = (symmetrizedAttractiveKernelRow b a hf hfC ht X).val := rfl
  have hrepr (i : I) : B.repr r i = conj ((Real.exp (-t * E i) : ℂ) * J (B i) X) := by
    rw [HilbertBasis.repr_apply_apply, ← inner_conj_symm (B i) r]
    exact congrArg conj (hX i)
  simpa only [map_smul, hrepr, hR] using (B.hasSum_repr r).mapL J

set_option maxHeartbeats 1400000 in
private theorem symmetrizedAttractiveKernelRow_test_hasSum_ae (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) {I : Type} [Countable I]
    (B : HilbertBasis I ℂ (HardSphereL2 b a.val)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeAttractiveHeat b a hf hfC ht (B i) = (Real.exp (-t * E i) : ℂ) • B i)
    {F : LabelledEndpoints b → ℂ} {M : ℝ} (hF : Measurable F) (hB : ∀ p, ‖F p‖ ≤ M) :
    let u (i : I) := hardSphereZeroExtension b a (B i)
    let w (i : I) := Real.exp (-t * E i)
    ∀ᵐ X ∂(volume : Measure (Configuration b)),
      HasSum (fun i ↦ ∫ Y, (w i : ℂ) * conj (u i X) * u i Y * F (X, Y))
        (∫ Y, (symmetrizedAttractiveKernel b (.hardSphere a) t f (X, Y) : ℂ) * F (X, Y)) := by
  intro u w
  filter_upwards [symmetrizedAttractiveKernelRow_hasSum_ae b a hf hf₀ hfC ht B E hEigen] with X hX
  let g (Y : Configuration b) := F (X, Y)
  have hg : Measurable g := hF.comp (measurable_const.prodMk measurable_id)
  have hg₂ : MemLp (fun Y ↦ conj (g Y)) 2 (volume : Measure (Configuration b)) :=
    MemLp.of_bound (Complex.continuous_conj.measurable.comp hg).aestronglyMeasurable M
      (Eventually.of_forall (fun Y ↦ by simpa only [Complex.norm_conj] using hB (X, Y)))
  let z := hg₂.toLp (fun Y ↦ conj (g Y))
  let r := (symmetrizedAttractiveKernelRow b a hf hfC ht X).val
  have hCoeff : HasSum (fun i ↦ conj ((w i : ℂ) * u i X) • u i) r := hX
  have hMap := hCoeff.mapL (innerSL ℂ z)
  have hR : innerSL ℂ z r = ∫ Y, (symmetrizedAttractiveKernel b (.hardSphere a) t f (X, Y) : ℂ) * g Y := by
    rw [innerSL_apply_apply, inner_conj_toLp_eq_integral hg₂]
    apply integral_congr_ae
    filter_upwards [symmetrizedAttractiveKernelRow_ae b a hf hf₀ hfC ht X] with Y hY
    rw [show r Y = _ from hY]
  rw [hR] at hMap
  convert hMap using 1
  funext i
  rw [map_smul, innerSL_apply_apply, inner_conj_toLp_eq_integral hg₂, smul_eq_mul, map_mul,
    Complex.conj_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun Y ↦ mul_assoc ((w i : ℂ) * conj (u i X)) (u i Y) (g Y))

theorem measurable_symmetrizedAttractiveKernel (b : Box) (v : Interaction) (t : ℝ)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    Measurable (symmetrizedAttractiveKernel b v t f) := by
  have hw : Measurable (fun x ↦ C - f x) := measurable_const.sub hf
  unfold symmetrizedAttractiveKernel
  simp_rw [staticFieldEndpointKernel_toReal_attractive b v t hf hf₀ hfC]
  exact (Finset.measurable_fun_sum _ fun σ _ ↦ ((measurable_wholePeriodInteractingFieldKernel b v hw t).ennreal_toReal.comp
    (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd))).const_mul _).const_mul _

theorem symmetrizedAttractiveKernel_nonneg (b : Box) (v : Interaction) (t : ℝ)
    (f : Torus b.side → ℝ) (p : LabelledEndpoints b) : 0 ≤ symmetrizedAttractiveKernel b v t f p :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg))

theorem symmetrizedAttractiveKernel_bounded (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p, symmetrizedAttractiveKernel b v t f p ≤ L := by
  have hw₀ : ∀ x, 0 ≤ C - f x := fun x ↦ sub_nonneg.mpr (hfC x)
  obtain ⟨L, hL, hB⟩ := exists_wholePeriodInteractingFieldKernel_bound_of_repulsive b v ht hw₀
  let d := Real.exp (t * C * b.particles) * L.toReal
  let M := (b.particles.factorial : ℝ)⁻¹ * ((Fintype.card (Equiv.Perm (Fin b.particles)) : ℝ) * d)
  refine ⟨M, by dsimp only [M, d]; positivity, ?_⟩
  intro p
  unfold symmetrizedAttractiveKernel
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin b.particles), d := by
      apply Finset.sum_le_sum
      intro σ _
      rw [staticFieldEndpointKernel_toReal_attractive b v t hf hf₀ hfC]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hL (hB _)) (Real.exp_nonneg _)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

set_option maxHeartbeats 1900000 in
/-- A bounded measurable test of the actual signed symmetrized endpoint kernel
can be integrated term by term in its physical heat basis. -/
theorem integral_symmetrizedAttractiveKernel_eq_tsum (b : Box) (a : {a : ℝ // 0 < a})
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {t : ℝ} (ht : 0 < t) {I : Type} [Countable I]
    (B : HilbertBasis I ℂ (HardSphereL2 b a.val)) (E : I → ℝ)
    (hEigen : ∀ i, staticProbeAttractiveHeat b a hf hfC ht (B i) = (Real.exp (-t * E i) : ℂ) • B i)
    (hW : Summable (fun i ↦ Real.exp (-t * E i)))
    {F : LabelledEndpoints b → ℂ} {M : ℝ} (hM : 0 ≤ M) (hF : Measurable F) (hB : ∀ p, ‖F p‖ ≤ M) :
    let u (i : I) := hardSphereZeroExtension b a (B i)
    let w (i : I) := Real.exp (-t * E i)
    (∫ p, (symmetrizedAttractiveKernel b (.hardSphere a) t f p : ℂ) * F p ∂EndpointVolume b) =
      ∑' i, ∫ p, (w i : ℂ) * conj (u i p.1) * u i p.2 * F p ∂EndpointVolume b := by
  intro u w
  let μ := (volume : Measure (Configuration b))
  let K (p : LabelledEndpoints b) := (symmetrizedAttractiveKernel b (.hardSphere a) t f p : ℂ) * F p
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
    filter_upwards [symmetrizedAttractiveKernelRow_test_hasSum_ae b a hf hf₀ hfC ht B E hEigen hF hB] with X hX
    exact hX.tsum_eq
  obtain ⟨L, hL, hKB⟩ := symmetrizedAttractiveKernel_bounded b (.hardSphere a) ht hf hf₀ hfC
  have hKi : Integrable K (μ.prod μ) := by
    have hKm : Measurable K := (Complex.continuous_ofReal.measurable.comp
      (measurable_symmetrizedAttractiveKernel b (.hardSphere a) t hf hf₀ hfC)).mul hF
    apply (integrable_const (L * M)).mono' hKm.aestronglyMeasurable
    refine Eventually.of_forall (fun p ↦ ?_)
    change ‖(symmetrizedAttractiveKernel b (.hardSphere a) t f p : ℂ) * F p‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (symmetrizedAttractiveKernel_nonneg b (.hardSphere a) t f p)]
    exact mul_le_mul (hKB p) (hB p) (norm_nonneg _) hL
  change (∫ p, K p ∂μ.prod μ) = ∑' i, ∫ p, D i p ∂μ.prod μ
  calc
    _ = ∫ X, ∫ Y, K (X, Y) ∂μ ∂μ := integral_prod _ hKi
    _ = ∫ X, ∑' i, A i X ∂μ := (integral_congr_ae hRows).symm
    _ = ∑' i, ∫ X, A i X ∂μ := hA.tsum_eq.symm
    _ = _ := tsum_congr (fun i ↦ (integral_prod _ (hD i).1).symm)

end
end BoseEinstein
