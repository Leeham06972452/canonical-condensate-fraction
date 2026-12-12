import BoseEinstein.CanonicalObservationTrace
import BoseEinstein.KernelOperator
import BoseEinstein.ModeProjection

/-!
# Occupations as projections of heat-kernel rows

The mean occupation of a mode is obtained by symmetrizing each row of
the half-period kernel and projecting the chosen label onto the mode.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

noncomputable section

/-- A row of the half-period kernel projected onto the bosonic space. -/
def projectedHeatKernelRow (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (X : Configuration b) : BosonicL2 b :=
  (bosonicSubmodule b).orthogonalProjectionOnto (heatKernelRow b v ht X)

private theorem repr_projectedHeatKernelRow_norm (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (X : Configuration b) (n : Occupation b.particles) :
    ‖(occupationBasis b).repr (projectedHeatKernelRow b v ht X) n‖ =
      ‖⟪heatKernelRow b v ht X, ((occupationBasis b) n).val⟫_ℂ‖ := by
  rw [HilbertBasis.repr_apply_apply, projectedHeatKernelRow,
    (bosonicSubmodule b).inner_orthogonalProjectionOnto_eq_of_mem_left, norm_inner_symm]

/-- The expected occupation is the sum of the probabilities for the labelled
particle to be in that mode, evaluated in the projected half-period rows. -/
theorem canonicalModeMean_mul_partition_eq_integral_projectedRow
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    (root : Fin b.particles) (q : Mode) :
    let t := T.val⁻¹ / 2
    let ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
    ENNReal.ofReal (interactionPartitionFunction b v T) *
      (∫⁻ n, ENNReal.ofReal (n.counts q : ℝ) ∂
        (canonicalOccupationLaw v b T : Measure (Occupation b.particles))) =
      ENNReal.ofReal (b.particles : ℝ) *
        ∫⁻ X : Configuration b, ENNReal.ofReal
          (‖labelledModeProjection b root q (projectedHeatKernelRow b v ht X).val‖ ^ 2) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  let _ : Countable (Occupation b.particles) := (assignmentOccupation_surjective b.particles).countable
  let g (n : Occupation b.particles) := labelledHeat b v t ht ((occupationBasis b) n).val
  let w (n : Occupation b.particles) : ℝ≥0∞ := ENNReal.ofReal (n.counts q : ℝ)
  let F (n : Occupation b.particles) (X : Configuration b) : ℝ≥0∞ :=
    w n * ENNReal.ofReal (‖g n X‖ ^ 2)
  have hN (n : Occupation b.particles) :
      ENNReal.ofReal (‖g n‖ ^ 2) = ∫⁻ X, ENNReal.ofReal (‖g n X‖ ^ 2) := by
    rw [OAI.IndicatorStrong.norm_sq_integral]
    exact ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (g n)).integrable_norm_pow (by norm_num))
      (Eventually.of_forall (fun _ ↦ sq_nonneg _))
  have hF (n : Occupation b.particles) :
      w n * ENNReal.ofReal (‖g n‖ ^ 2) = ∫⁻ X, F n X := by
    rw [hN, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm (n : Occupation b.particles) : Measurable (F n) :=
    ((((Lp.stronglyMeasurable (g n)).measurable.norm).pow_const 2).ennreal_ofReal).const_mul _
  have hG : ∀ᵐ X ∂(volume : Measure (Configuration b)), ∀ n,
      g n X = ⟪heatKernelRow b v ht X, ((occupationBasis b) n).val⟫_ℂ :=
    ae_all_iff.mpr (fun n ↦ labelledHeat_ae_inner_heatKernelRow b v ht ((occupationBasis b) n).val)
  have hT := canonicalOccupation_lintegral_mul_partition b v T hZ w
  change ENNReal.ofReal (interactionPartitionFunction b v T) *
      (∫⁻ n, w n ∂(canonicalOccupationLaw v b T : Measure (Occupation b.particles))) =
      ENNReal.ofReal (b.particles : ℝ) * ∫⁻ X : Configuration b, ENNReal.ofReal
        (‖labelledModeProjection b root q (projectedHeatKernelRow b v ht X).val‖ ^ 2)
  calc
    _ = ∑' n, w n * ENNReal.ofReal (‖g n‖ ^ 2) := hT
    _ = ∑' n, ∫⁻ X, F n X := tsum_congr hF
    _ = ∫⁻ X, ∑' n, F n X := (lintegral_tsum (fun n ↦ (hm n).aemeasurable)).symm
    _ = ∫⁻ X : Configuration b, ENNReal.ofReal (b.particles : ℝ) * ENNReal.ofReal
          (‖labelledModeProjection b root q (projectedHeatKernelRow b v ht X).val‖ ^ 2) := by
      apply lintegral_congr_ae
      filter_upwards [hG] with X hX
      simp_rw [F, hX, ← repr_projectedHeatKernelRow_norm b v ht X]
      exact occupationModeMean_eq_particles_mul_projection b root q (projectedHeatKernelRow b v ht X)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end
end BoseEinstein
