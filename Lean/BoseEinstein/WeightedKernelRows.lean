import BoseEinstein.WeightedFreePathAverage
import BoseEinstein.BoundedKernelTrace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Endpoint rows of weighted path averages

Integrating a weighted fixed-start average over a measurable set of
starting points gives the corresponding joint endpoint integral. The
joint density therefore represents the average by a kernel row.
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section

set_option maxHeartbeats 1300000 in
/-- A bounded endpoint observable paired with a weighted path average
can be integrated using the corresponding bridge kernel. -/
theorem weightedFreePathAverage_ae_eq_bridgeEndpointIntegral (b : Box) {t : ℝ} (ht : 0 < t)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) (hwB : ∀ ω, w ω ≤ 1)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hK : ∀ p, bridgeEndpointKernel b t w p ≤ C)
    {g : Configuration b → ℂ} (hg : Measurable g) {G : ℝ} (hG : ∀ X, ‖g X‖ ≤ G) :
    weightedFreePathAverage b t (fun ω ↦ (w ω).toReal) g =ᵐ[volume]
      fun X ↦ ∫ Y, ((bridgeEndpointKernel b t w (X, Y)).toReal : ℂ) * g Y := by
  let μ := (volume : Measure (Configuration b))
  let K := bridgeEndpointKernel b t w
  let A := weightedFreePathAverage b t (fun ω ↦ (w ω).toReal) g
  let B (X : Configuration b) := ∫ Y, ((K (X, Y)).toReal : ℂ) * g Y
  have hwB' (ω : ConfigurationPath b.particles b.side) : |(w ω).toReal| ≤ 1 := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (hwB ω)
  have hg₀ : 0 ≤ G := (norm_nonneg (g 0)).trans (hG 0)
  have hKc : Measurable (fun p : LabelledEndpoints b ↦ ((K p).toReal : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_bridgeEndpointKernel b t hw).ennreal_toReal
  have hKcB (p : LabelledEndpoints b) : ‖((K p).toReal : ℂ)‖ ≤ C.toReal := by
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hC (hK p)
  have hA : Integrable A μ := (integrable_const G).mono'
    (measurable_weightedFreePathAverage b t hw.ennreal_toReal hg).aestronglyMeasurable
    (Eventually.of_forall (norm_weightedFreePathAverage_le b t hwB' hG))
  have hBm : Measurable B := (hKc.mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hB : Integrable B μ := by
    apply (integrable_const (C.toReal * G * μ.real univ)).mono' hBm.aestronglyMeasurable
    exact Eventually.of_forall fun X ↦ norm_integral_le_of_norm_le_const
      (Eventually.of_forall (fun Y ↦ by
        rw [norm_mul]
        exact mul_le_mul (hKcB (X, Y)) (hG Y) (norm_nonneg _) ENNReal.toReal_nonneg))
  apply hA.ae_eq_of_forall_setIntegral_eq A B hB
  intro s hs _
  let f : Configuration b → ℂ := s.indicator (fun _ ↦ 1)
  let U (p : LabelledEndpoints b) := f p.1 * g p.2
  let V (ω : ConfigurationPath b.particles b.side) := ((w ω).toReal : ℂ) * U (pathEndpoints b ω)
  have hf : Measurable f := measurable_const.indicator hs
  have hfB (X : Configuration b) : ‖f X‖ ≤ 1 := by
    by_cases h : X ∈ s <;> simp [f, h]
  have hU : Measurable U := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hV : Measurable V := (Complex.continuous_ofReal.measurable.comp hw.ennreal_toReal).mul
    (hU.comp (measurable_pathEndpoints b))
  let W (p : CoordinatePaths b.particles × Configuration b) :=
    f p.2 * (((w (freeTrajectory b.particles b.side t p.1 p.2)).toReal : ℂ) *
      g (freeTrajectory b.particles b.side t p.1 p.2 1))
  have hTW (p : CoordinatePaths b.particles × Configuration b) :
      ‖W p‖ ≤ G := by
    simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hfB p.2)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hwB' _)).trans (hG _))
  have hWF : Measurable W := by
    have hT : Measurable (fun p : CoordinatePaths b.particles × Configuration b ↦
        freeTrajectory b.particles b.side t p.1 p.2) := (freeTrajectory_continuous b.particles b.side t).measurable
    have hEval : Measurable (fun ω : ConfigurationPath b.particles b.side ↦ ω 1) :=
      (continuous_eval_const (1 : Time)).measurable
    exact (hf.comp measurable_snd).mul
      (((Complex.continuous_ofReal.measurable.comp hw.ennreal_toReal).comp hT).mul ((hg.comp hEval).comp hT))
  have hWI : Integrable W ((coordinateWiener b.particles).prod μ) :=
    (integrable_const G).mono' hWF.aestronglyMeasurable (Eventually.of_forall hTW)
  have hKernelInt : Integrable (fun p : LabelledEndpoints b ↦ f p.1 * (((K p).toReal : ℂ) * g p.2))
      (EndpointVolume b) := by
    apply (integrable_const (C.toReal * G)).mono'
      ((hf.comp measurable_fst).mul (hKc.mul (hg.comp measurable_snd))).aestronglyMeasurable
    exact Eventually.of_forall fun p ↦ by
      change ‖f p.1 * (((K p).toReal : ℂ) * g p.2)‖ ≤ C.toReal * G
      simp only [norm_mul]
      exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hfB p.1)).trans
        (mul_le_mul (hKcB p) (hG p.2) (norm_nonneg _) ENNReal.toReal_nonneg)
  calc
    _ = ∫ X, f X * A X ∂μ := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      exact Eventually.of_forall (fun X ↦ by by_cases h : X ∈ s <;> simp [f, h])
    _ = ∫ p, W p ∂(coordinateWiener b.particles).prod μ := by
      rw [integral_prod_symm _ hWI]
      simp_rw [W, integral_const_mul]
      rfl
    _ = ∫ ω, V ω ∂freePathLaw b.particles b.side t := by
      rw [freePathLaw, integral_map (freeTrajectory_continuous b.particles b.side t).measurable.aemeasurable hV.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (freeTrajectory_initial_ae b.particles b.side t)] with p hp
      change W p = V (freeTrajectory b.particles b.side t p.1 p.2)
      dsimp only [W, V, U, pathEndpoints]
      rw [hp, mul_left_comm]
    _ = ∫ ω, U (pathEndpoints b ω) ∂(freePathLaw b.particles b.side t).withDensity w := by
      rw [integral_withDensity_eq_integral_toReal_smul hw
        (Eventually.of_forall (fun ω ↦ (hwB ω).trans_lt ENNReal.one_lt_top))]
      simp only [V, Complex.real_smul]
    _ = ∫ p, U p ∂(EndpointVolume b).withDensity K := by
      rw [← weightedEndpointLaw_eq_withDensity b ht hw]
      exact (integral_map (measurable_pathEndpoints b).aemeasurable hU.aestronglyMeasurable).symm
    _ = ∫ p : LabelledEndpoints b, f p.1 * (((K p).toReal : ℂ) * g p.2) ∂EndpointVolume b := by
      rw [integral_withDensity_eq_integral_toReal_smul (measurable_bridgeEndpointKernel b t hw)
        (Eventually.of_forall (fun p ↦ (hK p).trans_lt (lt_top_iff_ne_top.mpr hC)))]
      apply integral_congr_ae
      exact Eventually.of_forall (fun p ↦ by
        change (K p).toReal • (f p.1 * g p.2) = f p.1 * (((K p).toReal : ℂ) * g p.2)
        rw [Complex.real_smul]
        exact mul_left_comm _ _ _)
    _ = ∫ X, f X * B X ∂μ := by
      rw [integral_prod _ hKernelInt]
      simp_rw [integral_const_mul]
      rfl
    _ = _ := by
      rw [← integral_indicator hs]
      apply integral_congr_ae
      exact Eventually.of_forall (fun X ↦ by by_cases h : X ∈ s <;> simp [f, h])

end
end BoseEinstein
