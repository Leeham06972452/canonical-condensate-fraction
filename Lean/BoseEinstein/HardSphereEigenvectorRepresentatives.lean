import BoseEinstein.KernelOperator
import BoseEinstein.HardSphereHeat

/-!
# Bounded representatives of hard-sphere eigenvectors
-/

namespace BoseEinstein

open MeasureTheory Filter
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 1050000 in
/-- Applying one positive-time heat kernel to a physical eigenvector
gives a measurable bounded representative of that vector. -/
theorem exists_bounded_hardSphereEigenvector_representative (b : Box) (a : {a : ℝ // 0 < a})
    (i : HardSphereEigenIndex b a) :
    ∃ (M : ℝ) (F : Configuration b → ℂ), Measurable F ∧ (∀ X, ‖F X‖ ≤ M) ∧
      (hardSphereEigenvector b a i).val =ᵐ[volume] F := by
  let t : ℝ := 1
  have ht : 0 < t := zero_lt_one
  let z : ℂ := Real.exp (-t * hardSphereEigenenergy b a i)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  let f := (hardSphereEigenvector b a i).val
  let K := interactionKernel b (.hardSphere a) t
  let G (X : Configuration b) := ∫ Y, (K (X, Y) : ℂ) * f Y
  let F (X : Configuration b) := z⁻¹ * G X
  have hf : Measurable f := (Lp.stronglyMeasurable f).measurable
  have hK : Measurable K := measurable_interactionKernel b (.hardSphere a) t
  have hG : Measurable G := ((Complex.continuous_ofReal.measurable.comp hK).mul
    (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨C, hC, hKBound⟩ := interactionKernel_bounded b (.hardSphere a) ht
  have hfI : Integrable f (volume : Measure (Configuration b)) :=
    (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine ⟨‖z⁻¹‖ * (C * ∫ Y, ‖f Y‖), F, hG.const_mul _, fun X ↦ ?_, ?_⟩
  · have hInt : Integrable (fun Y ↦ C * ‖f Y‖) (volume : Measure (Configuration b)) := hfI.norm.const_mul _
    have hb : ‖G X‖ ≤ ∫ Y, C * ‖f Y‖ := by
      apply norm_integral_le_of_norm_le hInt
      refine Eventually.of_forall (fun Y ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (interactionKernel_nonneg b (.hardSphere a) t _)]
      exact mul_le_mul_of_nonneg_right (hKBound _) (norm_nonneg _)
    change ‖z⁻¹ * G X‖ ≤ ‖z⁻¹‖ * (C * ∫ Y, ‖f Y‖)
    rw [norm_mul, ← integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  · have hE : labelledHeat b (.hardSphere a) t ht f = z • f := killedTransition_hardSphereEigenvector b a ht i
    have hRow (X : Configuration b) : ⟪heatKernelRow b (.hardSphere a) ht X, f⟫_ℂ = G X := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [heatKernelRow_ae b (.hardSphere a) ht X] with Y hY
      rw [RCLike.inner_apply, hY, Complex.conj_ofReal]
      exact mul_comm _ _
    filter_upwards [labelledHeat_ae_inner_heatKernelRow b (.hardSphere a) ht f, Lp.coeFn_smul z f] with X hX hZ
    have h : z * f X = G X := by rw [← hRow, ← hX, hE]; exact hZ.symm
    change f X = z⁻¹ * G X
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

end
end BoseEinstein
