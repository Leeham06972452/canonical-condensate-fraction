import BoseEinstein.TraceFromEigen
import BoseEinstein.KernelOperator

/-!
# The symmetrized finite-volume cycle trace

The row of the half-period kernel is projected into the bosonic sector.
Its squared norm is the sum of the squared occupation amplitudes and
also the sum over permutations of pairs of half-period kernels. The
spectral trace therefore has the factorial-normalized loop integral.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

/-- Two half-period kernels, joining the same midpoint to the two
configurations related by the closing permutation. -/
def permutationLoopPair (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b) : ℝ :=
  interactionKernel b v t p * interactionKernel b v t (p.1, relabelConfiguration b σ p.2)

/-- The closed-path trace for full duration `2 * t`. -/
def symmetrizedCycleTrace (b : Box) (v : Interaction) (t : ℝ) : ℝ :=
  (b.particles.factorial : ℝ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin b.particles), ∫ p, permutationLoopPair b v t σ p ∂EndpointVolume b

private def loopDensity (b : Box) (v : Interaction) (t : ℝ) (p : LabelledEndpoints b) : ℝ :=
  (b.particles.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin b.particles), permutationLoopPair b v t σ p

private theorem measurable_permutationLoopPair (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) : Measurable (permutationLoopPair b v t σ) :=
  (measurable_interactionKernel b v t).mul ((measurable_interactionKernel b v t).comp
    (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd)))

private theorem permutationLoopPair_nonneg (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (p : LabelledEndpoints b) : 0 ≤ permutationLoopPair b v t σ p :=
  mul_nonneg (interactionKernel_nonneg b v t _) (interactionKernel_nonneg b v t _)

private theorem measurable_loopDensity (b : Box) (v : Interaction) (t : ℝ) : Measurable (loopDensity b v t) :=
  (Finset.measurable_fun_sum _ (fun σ _ ↦ measurable_permutationLoopPair b v t σ)).const_mul _

private theorem loopDensity_nonneg (b : Box) (v : Interaction) (t : ℝ) (p : LabelledEndpoints b) :
    0 ≤ loopDensity b v t p :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun σ _ ↦ permutationLoopPair_nonneg b v t σ p))

private theorem norm_loopDensity_le (b : Box) (v : Interaction) (t : ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ p, interactionKernel b v t p ≤ C) (p : LabelledEndpoints b) :
    ‖loopDensity b v t p‖ ≤ (b.particles.factorial : ℝ)⁻¹ *
      ((Fintype.card (Equiv.Perm (Fin b.particles)) : ℝ) * (C * C)) := by
  rw [Real.norm_of_nonneg (loopDensity_nonneg b v t p)]
  unfold loopDensity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin b.particles), C * C := Finset.sum_le_sum (fun σ _ ↦
      mul_le_mul (hB p) (hB (p.1, relabelConfiguration b σ p.2)) (interactionKernel_nonneg b v t _) hC)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem integrable_permutationLoopPair (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (σ : Equiv.Perm (Fin b.particles)) : Integrable (permutationLoopPair b v t σ) (EndpointVolume b) := by
  obtain ⟨C, hC, hB⟩ := interactionKernel_bounded b v ht
  apply (integrable_const (C * C)).mono' (measurable_permutationLoopPair b v t σ).aestronglyMeasurable
  exact Eventually.of_forall (fun p ↦ by
    rw [Real.norm_of_nonneg (permutationLoopPair_nonneg b v t σ p)]
    exact mul_le_mul (hB p) (hB (p.1, relabelConfiguration b σ p.2)) (interactionKernel_nonneg b v t _) hC)

private theorem integral_loopDensity (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) :
    (∫ p, loopDensity b v t p ∂EndpointVolume b) = symmetrizedCycleTrace b v t := by
  simp only [loopDensity]
  rw [integral_const_mul, integral_finsetSum _ (fun σ _ ↦ integrable_permutationLoopPair b v ht σ)]
  rfl

set_option maxHeartbeats 400000 in
private theorem norm_sq_projected_heatKernelRow (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (X : Configuration b) :
    ‖(bosonicSubmodule b).orthogonalProjectionOnto (heatKernelRow b v ht X)‖ ^ 2 =
      ∫ Y, loopDensity b v t (X, Y) := by
  let r := heatKernelRow b v ht X
  let P := bosonicSubmodule b
  have hnorm : ‖P.orthogonalProjectionOnto r‖ ^ 2 = (⟪P.starProjection r, P.starProjection r⟫_ℂ).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) (P.starProjection r)
  have horth := P.starProjection_inner_eq_zero r (P.starProjection r) (P.starProjection_apply_mem r)
  rw [inner_sub_left, sub_eq_zero] at horth
  change ‖P.orthogonalProjectionOnto r‖ ^ 2 = _
  rw [hnorm, ← horth]
  change (⟪r, (bosonicSubmodule b).starProjection r⟫_ℂ).re = _
  rw [← bosonicSymmetrization_eq_starProjection, L2.inner_def]
  change RCLike.re (∫ Y, ⟪r Y, bosonicSymmetrization b r Y⟫_ℂ) = _
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) r (bosonicSymmetrization b r))]
  have hRel : ∀ᵐ Y ∂(volume : Measure (Configuration b)), ∀ σ : Equiv.Perm (Fin b.particles),
      r (relabelConfiguration b σ Y) = (interactionKernel b v t (X, relabelConfiguration b σ Y) : ℂ) :=
    ae_all_iff.mpr (fun σ ↦ (measurePreserving_relabelConfiguration b σ).quasiMeasurePreserving.ae
      (heatKernelRow_ae b v ht X))
  apply integral_congr_ae
  filter_upwards [heatKernelRow_ae b v ht X, bosonicSymmetrization_ae_eq b r, hRel] with Y hr hp hR
  have hsum : (∑ σ : Equiv.Perm (Fin b.particles), r (relabelConfiguration b σ Y)) =
      ∑ σ : Equiv.Perm (Fin b.particles), (interactionKernel b v t (X, relabelConfiguration b σ Y) : ℂ) :=
    Finset.sum_congr rfl (fun σ _ ↦ hR σ)
  change (⟪r Y, bosonicSymmetrization b r Y⟫_ℂ).re = loopDensity b v t (X, Y)
  rw [RCLike.inner_apply, hp, hsum, hr, Complex.conj_ofReal]
  have he : (loopDensity b v t (X, Y) : ℂ) = (b.particles.factorial : ℂ)⁻¹ *
      (∑ σ : Equiv.Perm (Fin b.particles), (interactionKernel b v t (X, relabelConfiguration b σ Y) : ℂ)) *
      (interactionKernel b v t (X, Y) : ℂ) := by
    unfold loopDensity permutationLoopPair
    push_cast
    rw [← Finset.mul_sum]
    ring
  rw [← he, Complex.ofReal_re]

private theorem tsum_ofReal_norm_sq_row_pairings (b : Box) (r : ConfigurationL2 b) :
    (∑' n, ENNReal.ofReal (‖⟪r, ((occupationBasis b) n).val⟫_ℂ‖ ^ 2)) =
      ENNReal.ofReal (‖(bosonicSubmodule b).orthogonalProjectionOnto r‖ ^ 2) := by
  have h (n : Occupation b.particles) :
      ‖⟪r, ((occupationBasis b) n).val⟫_ℂ‖ =
        ‖⟪(occupationBasis b) n, (bosonicSubmodule b).orthogonalProjectionOnto r⟫_ℂ‖ := by
    rw [← (bosonicSubmodule b).inner_orthogonalProjectionOnto_eq_of_mem_right
      ((occupationBasis b) n) r, norm_inner_symm]
  simp_rw [h]
  exact tsum_ofReal_norm_sq_inner_basis (occupationBasis b) _

set_option maxHeartbeats 550000 in
private theorem occupationTrace_eq_symmetrizedCycleTrace (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) :
    (∑' n, ENNReal.ofReal (‖labelledHeat b v t ht ((occupationBasis b) n).val‖ ^ 2)) =
      ENNReal.ofReal (symmetrizedCycleTrace b v t) := by
  obtain ⟨C, hC, hB⟩ := interactionKernel_bounded b v ht
  let D := loopDensity b v t
  let M := (b.particles.factorial : ℝ)⁻¹ *
    ((Fintype.card (Equiv.Perm (Fin b.particles)) : ℝ) * (C * C))
  have hd : Measurable D := measurable_loopDensity b v t
  have hdN (p : LabelledEndpoints b) : 0 ≤ D p := loopDensity_nonneg b v t p
  have hdB (p : LabelledEndpoints b) : ‖D p‖ ≤ M := norm_loopDensity_le b v t hC hB p
  have hI : Integrable D (EndpointVolume b) :=
    (integrable_const M).mono' hd.aestronglyMeasurable (Eventually.of_forall hdB)
  have hIX (X : Configuration b) : Integrable (fun Y ↦ D (X, Y)) (volume : Measure (Configuration b)) :=
    (integrable_const M).mono' (hd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (fun Y ↦ hdB (X, Y)))
  let _ : Countable (Occupation b.particles) := (assignmentOccupation_surjective b.particles).countable
  let g (n : Occupation b.particles) := labelledHeat b v t ht ((occupationBasis b) n).val
  have hg (n : Occupation b.particles) :
      ENNReal.ofReal (‖g n‖ ^ 2) = ∫⁻ X, ENNReal.ofReal (‖g n X‖ ^ 2) := by
    rw [OAI.IndicatorStrong.norm_sq_integral]
    exact ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (g n)).integrable_norm_pow (by norm_num))
      (Eventually.of_forall (fun _ ↦ sq_nonneg _))
  have hm (n : Occupation b.particles) : Measurable (fun X ↦ ENNReal.ofReal (‖g n X‖ ^ 2)) :=
    (((Lp.stronglyMeasurable (g n)).measurable.norm).pow_const 2).ennreal_ofReal
  have hG : ∀ᵐ X ∂(volume : Measure (Configuration b)), ∀ n,
      g n X = ⟪heatKernelRow b v ht X, ((occupationBasis b) n).val⟫_ℂ :=
    ae_all_iff.mpr (fun n ↦ labelledHeat_ae_inner_heatKernelRow b v ht ((occupationBasis b) n).val)
  calc
    _ = ∫⁻ X, ∑' n, ENNReal.ofReal (‖g n X‖ ^ 2) := by
      change (∑' n, ENNReal.ofReal (‖g n‖ ^ 2)) = _
      calc
        _ = ∑' n, ∫⁻ X, ENNReal.ofReal (‖g n X‖ ^ 2) := tsum_congr hg
        _ = _ := (lintegral_tsum (μ := (volume : Measure (Configuration b)))
          (fun n ↦ (hm n).aemeasurable)).symm
    _ = ∫⁻ X, ENNReal.ofReal (∫ Y, D (X, Y)) := by
      apply lintegral_congr_ae
      filter_upwards [hG] with X hX
      simp_rw [hX]
      rw [tsum_ofReal_norm_sq_row_pairings, norm_sq_projected_heatKernelRow b v ht]
    _ = ∫⁻ p, ENNReal.ofReal (D p) ∂EndpointVolume b := by
      rw [lintegral_prod _ hd.ennreal_ofReal.aemeasurable]
      apply lintegral_congr
      intro X
      exact ofReal_integral_eq_lintegral_ofReal (hIX X) (Eventually.of_forall (fun Y ↦ hdN (X, Y)))
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hdN), integral_loopDensity b v ht]

theorem interactionPartitionFunction_eq_symmetrizedCycleTrace (b : Box) (v : Interaction) (T : Temperature) :
    interactionPartitionFunction b v T = symmetrizedCycleTrace b v (T.val⁻¹ / 2) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  have h := (labelledHalfHeat_trace_eq_partitionFunction b v T).symm.trans
    (occupationTrace_eq_symmetrizedCycleTrace b v ht)
  have h1 : 0 ≤ interactionPartitionFunction b v T := by
    cases v <;> exact tsum_nonneg (fun i ↦ (boltzmannWeight_pos _ T i).le)
  have h2 : 0 ≤ symmetrizedCycleTrace b v t := by
    rw [← integral_loopDensity b v ht]
    exact integral_nonneg (loopDensity_nonneg b v t)
  simpa only [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] using congrArg ENNReal.toReal h

end
end BoseEinstein
