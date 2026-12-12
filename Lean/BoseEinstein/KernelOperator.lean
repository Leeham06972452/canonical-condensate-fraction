import BoseEinstein.EndpointKernel
import BoseEinstein.LabelledHeat

/-!
# Integral kernels of the labelled heat operators

Combining bridge disintegration with the path pairing gives an integral
kernel for both interactions. Its rows lie in the configuration Hilbert
space, and the row pairing represents the operator almost everywhere.
-/

namespace BoseEinstein

open MeasureTheory Filter
open OAI.HardSphere
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

def interactionKernel (b : Box) (v : Interaction) (t : ℝ) (p : LabelledEndpoints b) : ℝ :=
  (bridgeEndpointKernel b t (interactionPathWeight b v t) p).toReal

theorem measurable_interactionKernel (b : Box) (v : Interaction) (t : ℝ) :
    Measurable (interactionKernel b v t) :=
  (measurable_bridgeEndpointKernel b t (measurable_interactionPathWeight b v t)).ennreal_toReal

theorem interactionKernel_nonneg (b : Box) (v : Interaction) (t : ℝ) (p : LabelledEndpoints b) :
    0 ≤ interactionKernel b v t p := ENNReal.toReal_nonneg

theorem interactionKernel_bounded (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, interactionKernel b v t p ≤ C := by
  obtain ⟨C, hC, h⟩ := bridgeEndpointKernel_bounded b ht (interactionPathWeight_le_one b v ht.le)
  exact ⟨C.toReal, ENNReal.toReal_nonneg, fun p ↦ ENNReal.toReal_mono hC (h p)⟩

theorem labelledHeat_kernelPairing (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) (f g : ConfigurationL2 b) :
    ⟪f, labelledHeat b v t ht g⟫_ℂ =
      ∫ p : LabelledEndpoints b, conj (f p.1) * (interactionKernel b v t p : ℂ) * g p.2 ∂EndpointVolume b := by
  let U (p : LabelledEndpoints b) := conj (f p.1) * g p.2
  let w := interactionPathWeight b v t
  have hw := measurable_interactionPathWeight b v t
  have hU : Measurable U :=
    ((continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp
      ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  obtain ⟨C, hC, h⟩ := bridgeEndpointKernel_bounded b ht (interactionPathWeight_le_one b v ht.le)
  calc
    _ = ∫ ω, U (pathEndpoints b ω) ∂(freePathLaw b.particles b.side t).withDensity w :=
      labelledHeat_pathPairing b v ht f g
    _ = ∫ p, U p ∂((freePathLaw b.particles b.side t).withDensity w).map (pathEndpoints b) :=
      (integral_map (measurable_pathEndpoints b).aemeasurable hU.aestronglyMeasurable).symm
    _ = ∫ p, (interactionKernel b v t p) • U p ∂EndpointVolume b := by
      rw [weightedEndpointLaw_eq_withDensity b ht hw,
        integral_withDensity_eq_integral_toReal_smul (measurable_bridgeEndpointKernel b t hw)
          (Eventually.of_forall (fun p ↦ (h p).trans_lt (lt_top_iff_ne_top.mpr hC)))]
      rfl
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun p ↦ by
        change interactionKernel b v t p • U p = conj (f p.1) * (interactionKernel b v t p : ℂ) * g p.2
        rw [Complex.real_smul]
        dsimp only [U]
        ring)

private def heatKernelAverage (b : Box) (v : Interaction) (t : ℝ) (g : ConfigurationL2 b)
    (X : Configuration b) : ℂ :=
  ∫ Y, (interactionKernel b v t (X, Y) : ℂ) * g Y

private theorem measurable_kernel_complex (b : Box) (v : Interaction) (t : ℝ) :
    Measurable (fun p ↦ (interactionKernel b v t p : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp (measurable_interactionKernel b v t)

private theorem measurable_heatKernelAverage (b : Box) (v : Interaction) (t : ℝ) (g : ConfigurationL2 b) :
    Measurable (heatKernelAverage b v t g) :=
  ((measurable_kernel_complex b v t).mul
    ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

private theorem heatKernelAverage_memLp (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (g : ConfigurationL2 b) : MemLp (heatKernelAverage b v t g) 2 (volume : Measure (Configuration b)) := by
  obtain ⟨C, hC, hB⟩ := interactionKernel_bounded b v ht
  have hg : Integrable g (volume : Measure (Configuration b)) := (Lp.memLp g).integrable (by norm_num)
  refine MemLp.of_bound (measurable_heatKernelAverage b v t g).aestronglyMeasurable
    (C * ∫ Y, ‖g Y‖) (Eventually.of_forall (fun X ↦ ?_))
  have hmeas : Measurable (fun Y ↦ (interactionKernel b v t (X, Y) : ℂ) * g Y) :=
    ((measurable_kernel_complex b v t).comp (measurable_const.prodMk measurable_id)).mul
      (Lp.stronglyMeasurable g).measurable
  have hle (Y : Configuration b) : ‖(interactionKernel b v t (X, Y) : ℂ) * g Y‖ ≤ C * ‖g Y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (interactionKernel_nonneg b v t _)]
    exact mul_le_mul_of_nonneg_right (hB (X, Y)) (norm_nonneg _)
  have hint := (hg.norm.const_mul C).mono' hmeas.aestronglyMeasurable (Eventually.of_forall hle)
  change ‖∫ Y, (interactionKernel b v t (X, Y) : ℂ) * g Y‖ ≤ _
  calc
    _ ≤ ∫ Y, ‖(interactionKernel b v t (X, Y) : ℂ) * g Y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ Y, C * ‖g Y‖ := integral_mono hint.norm (hg.norm.const_mul C) hle
    _ = _ := integral_const_mul _ _

private theorem labelledHeat_eq_kernelAverage (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (g : ConfigurationL2 b) :
    labelledHeat b v t ht g =
      (heatKernelAverage_memLp b v ht g).toLp (heatKernelAverage b v t g) := by
  apply ext_inner_left ℂ
  intro f
  have hf : Integrable f (volume : Measure (Configuration b)) := (Lp.memLp f).integrable (by norm_num)
  have hg : Integrable g (volume : Measure (Configuration b)) := (Lp.memLp g).integrable (by norm_num)
  obtain ⟨C, hC, hB⟩ := interactionKernel_bounded b v ht
  have hi : Integrable (fun p : LabelledEndpoints b ↦
      conj (f p.1) * (interactionKernel b v t p : ℂ) * g p.2) (EndpointVolume b) := by
    have hI := (hf.norm.mul_prod hg.norm).const_mul C
    have hf' : Measurable (fun p : LabelledEndpoints b ↦ conj (f p.1)) :=
      (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp
        ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)
    have hg' : Measurable (fun p : LabelledEndpoints b ↦ g p.2) :=
      (Lp.stronglyMeasurable g).measurable.comp measurable_snd
    refine hI.mono' ((hf'.mul (measurable_kernel_complex b v t)).mul hg').aestronglyMeasurable ?_
    exact Eventually.of_forall (fun p ↦ by
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (interactionKernel_nonneg b v t p)]
      change ‖f p.1‖ * interactionKernel b v t p * ‖g p.2‖ ≤ C * (‖f p.1‖ * ‖g p.2‖)
      calc
        _ ≤ ‖f p.1‖ * C * ‖g p.2‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB p) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring)
  calc
    _ = ∫ X, conj (f X) * heatKernelAverage b v t g X := by
      rw [labelledHeat_kernelPairing b v ht f g, integral_prod _ hi]
      simp_rw [mul_assoc, integral_const_mul]
      rfl
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(heatKernelAverage_memLp b v ht g).coeFn_toLp] with X hX
      rw [RCLike.inner_apply, hX, mul_comm]

private theorem heatKernelRow_memLp (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (X : Configuration b) :
    MemLp (fun Y ↦ (interactionKernel b v t (X, Y) : ℂ)) 2 (volume : Measure (Configuration b)) := by
  obtain ⟨C, _, hB⟩ := interactionKernel_bounded b v ht
  refine MemLp.of_bound ((measurable_kernel_complex b v t).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable C (Eventually.of_forall (fun Y ↦ ?_))
  simpa only [Complex.norm_real, Real.norm_of_nonneg (interactionKernel_nonneg b v t _)] using hB (X, Y)

/-- One row of the real endpoint density, regarded as a configuration vector. -/
def heatKernelRow (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) (X : Configuration b) :
    ConfigurationL2 b :=
  (heatKernelRow_memLp b v ht X).toLp (fun Y ↦ (interactionKernel b v t (X, Y) : ℂ))

theorem heatKernelRow_ae (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) (X : Configuration b) :
    heatKernelRow b v ht X =ᵐ[volume] fun Y ↦ (interactionKernel b v t (X, Y) : ℂ) :=
  (heatKernelRow_memLp b v ht X).coeFn_toLp

private theorem inner_heatKernelRow_eq (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (X : Configuration b) (g : ConfigurationL2 b) :
    ⟪heatKernelRow b v ht X, g⟫_ℂ = heatKernelAverage b v t g X := by
  rw [L2.inner_def, heatKernelAverage]
  apply integral_congr_ae
  filter_upwards [heatKernelRow_ae b v ht X] with Y hY
  rw [RCLike.inner_apply, hY, Complex.conj_ofReal, mul_comm]

theorem labelledHeat_ae_inner_heatKernelRow (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (g : ConfigurationL2 b) :
    labelledHeat b v t ht g =ᵐ[volume] fun X ↦ ⟪heatKernelRow b v ht X, g⟫_ℂ := by
  rw [labelledHeat_eq_kernelAverage b v ht g]
  exact (heatKernelAverage_memLp b v ht g).coeFn_toLp.trans
    (Eventually.of_forall (fun X ↦ (inner_heatKernelRow_eq b v ht X g).symm))

end
end BoseEinstein
