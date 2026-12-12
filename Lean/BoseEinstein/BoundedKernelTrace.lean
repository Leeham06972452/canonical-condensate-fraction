import BoseEinstein.TraceFromEigen
import BoseEinstein.BosonicProjection
import BoseEinstein.EndpointKernel

/-!
# Bosonic trace from a bounded real kernel

The squared sum of the occupation-basis outputs is the squared norm
of each projected kernel row, integrated over its first endpoint.
The projection expands into the factorial-normalized permutation sum.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section

private theorem boundedEndpointKernelRow_memLp (b : Box) {K : LabelledEndpoints b → ℝ≥0∞}
    (hK : Measurable K) {C : ℝ≥0∞} (hC : C ≠ ∞) (hB : ∀ p, K p ≤ C) (X : Configuration b) :
    MemLp (fun Y ↦ ((K (X, Y)).toReal : ℂ)) 2 (volume : Measure (Configuration b)) := by
  have hM : Measurable (fun Y : Configuration b ↦ ((K (X, Y)).toReal : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hK.ennreal_toReal.comp (measurable_const.prodMk measurable_id))
  refine MemLp.of_bound hM.aestronglyMeasurable C.toReal (Eventually.of_forall fun Y ↦ ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hC (hB _)

/-- A real bounded endpoint kernel row in configuration L². -/
def boundedEndpointKernelRow (b : Box) {K : LabelledEndpoints b → ℝ≥0∞}
    (hK : Measurable K) {C : ℝ≥0∞} (hC : C ≠ ∞) (hB : ∀ p, K p ≤ C) (X : Configuration b) :
    ConfigurationL2 b :=
  (boundedEndpointKernelRow_memLp b hK hC hB X).toLp (fun Y ↦ ((K (X, Y)).toReal : ℂ))

theorem boundedEndpointKernelRow_ae (b : Box) {K : LabelledEndpoints b → ℝ≥0∞}
    (hK : Measurable K) {C : ℝ≥0∞} (hC : C ≠ ∞) (hB : ∀ p, K p ≤ C) (X : Configuration b) :
    boundedEndpointKernelRow b hK hC hB X =ᵐ[volume] fun Y ↦ ((K (X, Y)).toReal : ℂ) :=
  (boundedEndpointKernelRow_memLp b hK hC hB X).coeFn_toLp

private def endpointKernelLoopDensity (b : Box) (K : LabelledEndpoints b → ℝ≥0∞) (p : LabelledEndpoints b) : ℝ :=
  (b.particles.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin b.particles),
    (K p).toReal * (K (p.1, relabelConfiguration b σ p.2)).toReal

private theorem measurable_endpointKernelLoopDensity (b : Box) {K : LabelledEndpoints b → ℝ≥0∞}
    (hK : Measurable K) : Measurable (endpointKernelLoopDensity b K) := by
  unfold endpointKernelLoopDensity
  exact (Finset.measurable_fun_sum _ fun σ _ ↦ hK.ennreal_toReal.mul
    (hK.ennreal_toReal.comp (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd)))).const_mul _

private theorem endpointKernelLoopDensity_nonneg (b : Box) (K : LabelledEndpoints b → ℝ≥0∞) (p : LabelledEndpoints b) :
    0 ≤ endpointKernelLoopDensity b K p :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

set_option maxHeartbeats 750000 in
private theorem norm_sq_projected_boundedEndpointKernelRow (b : Box) {K : LabelledEndpoints b → ℝ≥0∞}
    (hK : Measurable K) {C : ℝ≥0∞} (hC : C ≠ ∞) (hB : ∀ p, K p ≤ C) (X : Configuration b) :
    ‖(bosonicSubmodule b).orthogonalProjectionOnto (boundedEndpointKernelRow b hK hC hB X)‖ ^ 2 =
      ∫ Y, endpointKernelLoopDensity b K (X, Y) := by
  let f := boundedEndpointKernelRow b hK hC hB X
  let P := bosonicSubmodule b
  have hnorm : ‖P.orthogonalProjectionOnto f‖ ^ 2 = (⟪P.starProjection f, P.starProjection f⟫_ℂ).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) (P.starProjection f)
  have horth := P.starProjection_inner_eq_zero f (P.starProjection f) (P.starProjection_apply_mem f)
  rw [inner_sub_left, sub_eq_zero] at horth
  change ‖P.orthogonalProjectionOnto f‖ ^ 2 = _
  rw [hnorm, ← horth]
  change (⟪f, (bosonicSubmodule b).starProjection f⟫_ℂ).re = _
  rw [← bosonicSymmetrization_eq_starProjection, L2.inner_def]
  change RCLike.re (∫ Y, ⟪f Y, bosonicSymmetrization b f Y⟫_ℂ) = _
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) f (bosonicSymmetrization b f))]
  have h : ∀ᵐ Y ∂(volume : Measure (Configuration b)), f Y = ((K (X, Y)).toReal : ℂ) :=
    boundedEndpointKernelRow_ae b hK hC hB X
  have hRel : ∀ᵐ Y ∂(volume : Measure (Configuration b)), ∀ σ : Equiv.Perm (Fin b.particles),
      f (relabelConfiguration b σ Y) = ((K (X, relabelConfiguration b σ Y)).toReal : ℂ) :=
    ae_all_iff.mpr (fun σ ↦ (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae h)
  apply integral_congr_ae
  filter_upwards [h, bosonicSymmetrization_ae_eq b f, hRel] with Y hf hPY hR
  have hs : (∑ σ : Equiv.Perm (Fin b.particles), f (relabelConfiguration b σ Y)) =
      ∑ σ : Equiv.Perm (Fin b.particles), ((K (X, relabelConfiguration b σ Y)).toReal : ℂ) :=
    Finset.sum_congr rfl (fun σ _ ↦ hR σ)
  change (⟪f Y, bosonicSymmetrization b f Y⟫_ℂ).re = endpointKernelLoopDensity b K (X, Y)
  rw [RCLike.inner_apply, hPY, hs, hf, Complex.conj_ofReal]
  have he : (endpointKernelLoopDensity b K (X, Y) : ℂ) = (b.particles.factorial : ℂ)⁻¹ *
      (∑ σ : Equiv.Perm (Fin b.particles), ((K (X, relabelConfiguration b σ Y)).toReal : ℂ)) * ((K (X, Y)).toReal : ℂ) := by
    unfold endpointKernelLoopDensity
    push_cast
    rw [← Finset.mul_sum]
    ring
  rw [← he, Complex.ofReal_re]

set_option maxHeartbeats 1100000 in
/-- An operator given by a bounded endpoint kernel has the corresponding
permutation trace on the occupation basis. -/
theorem occupationTrace_eq_boundedEndpointKernel (b : Box) {K : LabelledEndpoints b → ℝ≥0∞}
    (hK : Measurable K) {C : ℝ≥0∞} (hC : C ≠ ∞) (hB : ∀ p, K p ≤ C)
    (A : ConfigurationL2 b →L[ℂ] ConfigurationL2 b)
    (hA : ∀ n : Occupation b.particles, A ((occupationBasis b) n).val =ᵐ[volume]
      fun X ↦ ⟪boundedEndpointKernelRow b hK hC hB X, ((occupationBasis b) n).val⟫_ℂ) :
    (∑' n : Occupation b.particles, ENNReal.ofReal (‖A ((occupationBasis b) n).val‖ ^ 2)) =
      ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin b.particles),
        ∫⁻ p : LabelledEndpoints b, K p * K (p.1, relabelConfiguration b σ p.2) ∂EndpointVolume b := by
  let D := endpointKernelLoopDensity b K
  let M := (b.particles.factorial : ℝ)⁻¹ *
    ((Fintype.card (Equiv.Perm (Fin b.particles)) : ℝ) * (C.toReal * C.toReal))
  have hd : Measurable D := measurable_endpointKernelLoopDensity b hK
  have hdN (p : LabelledEndpoints b) : 0 ≤ D p := endpointKernelLoopDensity_nonneg b K p
  have hdB (p : LabelledEndpoints b) : ‖D p‖ ≤ M := by
    rw [Real.norm_of_nonneg (hdN p)]
    unfold D endpointKernelLoopDensity M
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin b.particles), C.toReal * C.toReal := Finset.sum_le_sum (fun σ _ ↦
        mul_le_mul (ENNReal.toReal_mono hC (hB p))
          (ENNReal.toReal_mono hC (hB (p.1, relabelConfiguration b σ p.2))) ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hIX (X : Configuration b) : Integrable (fun Y ↦ D (X, Y)) (volume : Measure (Configuration b)) :=
    (integrable_const M).mono' (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (fun Y ↦ hdB (X, Y)))
  let _ : Countable (Occupation b.particles) := (assignmentOccupation_surjective b.particles).countable
  let g (n : Occupation b.particles) := A ((occupationBasis b) n).val
  have hg (n : Occupation b.particles) :
      ENNReal.ofReal (‖g n‖ ^ 2) = ∫⁻ X, ENNReal.ofReal (‖g n X‖ ^ 2) := by
    rw [OAI.IndicatorStrong.norm_sq_integral]
    exact ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (g n)).integrable_norm_pow (by norm_num))
      (Eventually.of_forall (fun _ ↦ sq_nonneg _))
  have hm (n : Occupation b.particles) : Measurable (fun X ↦ ENNReal.ofReal (‖g n X‖ ^ 2)) :=
    (((Lp.stronglyMeasurable (g n)).measurable.norm).pow_const 2).ennreal_ofReal
  have hG : ∀ᵐ X ∂(volume : Measure (Configuration b)), ∀ n,
      g n X = ⟪boundedEndpointKernelRow b hK hC hB X, ((occupationBasis b) n).val⟫_ℂ := ae_all_iff.mpr hA
  calc
    _ = ∫⁻ X, ∑' n, ENNReal.ofReal (‖g n X‖ ^ 2) := by
      change (∑' n, ENNReal.ofReal (‖g n‖ ^ 2)) = _
      exact (tsum_congr hg).trans (lintegral_tsum (fun n ↦ (hm n).aemeasurable)).symm
    _ = ∫⁻ X, ENNReal.ofReal (∫ Y, D (X, Y)) := by
      apply lintegral_congr_ae
      filter_upwards [hG] with X hX
      let f := boundedEndpointKernelRow b hK hC hB X
      have hInner (n : Occupation b.particles) :
          ‖g n X‖ = ‖⟪(occupationBasis b) n, (bosonicSubmodule b).orthogonalProjectionOnto f⟫_ℂ‖ := by
        rw [hX n, ← (bosonicSubmodule b).inner_orthogonalProjectionOnto_eq_of_mem_right
          ((occupationBasis b) n) f, norm_inner_symm]
      simp_rw [hInner, tsum_ofReal_norm_sq_inner_basis (occupationBasis b)]
      rw [norm_sq_projected_boundedEndpointKernelRow b hK hC hB X]
    _ = ∫⁻ p, ENNReal.ofReal (D p) ∂EndpointVolume b := by
      rw [lintegral_prod _ hd.ennreal_ofReal.aemeasurable]
      apply lintegral_congr
      intro X
      exact ofReal_integral_eq_lintegral_ofReal (hIX X) (Eventually.of_forall (fun Y ↦ hdN (X, Y)))
    _ = _ := by
      have hE (p : LabelledEndpoints b) : ENNReal.ofReal (D p) =
          ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin b.particles),
            K p * K (p.1, relabelConfiguration b σ p.2) := by
        have hFin (q : LabelledEndpoints b) : K q ≠ ∞ := ne_of_lt ((hB q).trans_lt (lt_top_iff_ne_top.mpr hC))
        unfold D endpointKernelLoopDensity
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        congr 1
        apply Finset.sum_congr rfl
        intro σ _
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hFin p), ENNReal.ofReal_toReal (hFin _)]
      simp_rw [hE]
      let P (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b) := K p * K (p.1, relabelConfiguration b σ p.2)
      have hP (σ : Equiv.Perm (Fin b.particles)) : Measurable (P σ) := hK.mul
        (hK.comp (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd)))
      let D₀ := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
      change (∫⁻ p, D₀ * ∑ σ, P σ p ∂EndpointVolume b) = D₀ * ∑ σ, ∫⁻ p, P σ p ∂EndpointVolume b
      calc
        _ = D₀ * ∫⁻ p, ∑ σ, P σ p ∂EndpointVolume b :=
          lintegral_const_mul D₀ (Finset.measurable_fun_sum _ (fun σ _ ↦ hP σ))
        _ = _ := congrArg (D₀ * ·) (lintegral_finsetSum _ (fun σ _ ↦ hP σ))

end
end BoseEinstein
