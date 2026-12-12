import BoseEinstein.SparseFieldTimeCutTrace
import BoseEinstein.BoundedKernelTrace

/-! # Spectral position expectations under the actual canonical cut law -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

theorem lintegral_ofReal_sq_norm_Lp {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [OAI.IndicatorStrong.norm_sq_integral]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
    (Eventually.of_forall (fun _ ↦ sq_nonneg _))).symm

/-- The spectral mixture of any bounded symmetric position multiplier on
the physical hard-sphere Gibbs sector is its normalized cut-law value. -/
theorem canonicalCutLaw_lintegral_ofReal_eq_hardSphere_weightedPositionTrace (b : Box)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    {G : Configuration b → ℝ} (hG : Measurable G) (hG₀ : ∀ X, 0 ≤ G X) {C : ℝ} (hC : ∀ X, G X ≤ C)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, G (relabelConfiguration b σ X) = G X) :
    ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T) *
        (∫⁻ X, ENNReal.ofReal (G X) ∂canonicalCutLaw b (.hardSphere a) T) =
      ∑' j, ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy b a) T j) *
        ∫⁻ X, ENNReal.ofReal (G X) * ENNReal.ofReal (‖(hardSphereEigenbasis b a j).val.val X‖ ^ 2) := by
  let w (X : Configuration b) := Real.sqrt (G X)
  have hw : Measurable w := Real.continuous_sqrt.measurable.comp hG
  have hwB (X : Configuration b) : w X ≤ Real.sqrt C := Real.sqrt_le_sqrt (hC X)
  have hw₀ (X : Configuration b) : 0 ≤ w X := Real.sqrt_nonneg _
  have hwLp : MemLp (fun X ↦ (w X : ℂ)) ∞ volume := by
    refine MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable
      (Real.sqrt C) (Eventually.of_forall fun X ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (hw₀ X)]
    exact hwB X
  let V := boundedRealMultiplication w hwLp
  have hW : ∀ (σ : Equiv.Perm (Fin b.particles)) X, w (relabelConfiguration b σ X) = w X := by
    intro σ X
    simp only [w, hSym]
  have h := canonicalCutLaw_multiplierSq_eq_physicalTrace b (.hardSphere a) T hZ w hw hw₀ hwB hW hwLp
  dsimp only at h
  have hSq (X : Configuration b) : w X ^ 2 = G X := Real.sq_sqrt (hG₀ X)
  simp_rw [hSq] at h
  refine h.trans (tsum_congr fun i ↦ ?_)
  let f := (hardSphereEigenbasis b a i).val.val
  change ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy b a) T i * ‖V f‖ ^ 2) = _
  rw [ENNReal.ofReal_mul (boltzmannWeight_pos (hardSphereEigenenergy b a) T i).le,
    ← lintegral_ofReal_sq_norm_Lp (V f)]
  apply congrArg (ENNReal.ofReal (boltzmannWeight (hardSphereEigenenergy b a) T i) * ·)
  apply lintegral_congr_ae
  filter_upwards [boundedRealMultiplication_ae w hwLp f] with X hX
  change ENNReal.ofReal (‖V f X‖ ^ 2) = ENNReal.ofReal (G X) * ENNReal.ofReal (‖f X‖ ^ 2)
  rw [show V f X = (w X : ℂ) * f X from hX, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw₀ X),
    mul_pow, hSq, ENNReal.ofReal_mul (hG₀ X)]

end
end BoseEinstein
