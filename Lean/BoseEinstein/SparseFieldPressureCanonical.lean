import BoseEinstein.SparseFieldPressure
import BoseEinstein.CanonicalVacancyHalves

/-!
# A static one-body field on canonical closed paths

The observable uses both canonical half bridges and averages over the
physical period. It works for a nonnegative bounded measurable field,
including a sparse spatial envelope or the indicator of a union of probes.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Mean one-body occupation along a normalized half path. -/
def staticFieldHalfOccupation (b : Box) (f : Torus b.side → ℝ)
    (ω : ConfigurationPath b.particles b.side) : ℝ :=
  ∫ u : Time, ∑ i : Fin b.particles, f (ω u i)

theorem measurable_staticFieldHalfOccupation (b : Box) {f : Torus b.side → ℝ}
    (hf : Measurable f) : Measurable (staticFieldHalfOccupation b f) := by
  have he : Continuous (fun p : ConfigurationPath b.particles b.side × Time ↦ p.1 p.2) := by
    fun_prop
  have h : Measurable (fun p : ConfigurationPath b.particles b.side × Time ↦
      ∑ i : Fin b.particles, f (p.1 p.2 i)) :=
    Finset.measurable_sum _ (fun i _ ↦ hf.comp ((measurable_pi_apply i).comp he.measurable))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Time))).measurable

private theorem norm_staticFieldHalfOccupation_le (b : Box) {f : Torus b.side → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (ω : ConfigurationPath b.particles b.side) :
    ‖staticFieldHalfOccupation b f ω‖ ≤ b.particles * C := by
  have h (u : Time) : ‖∑ i : Fin b.particles, f (ω u i)‖ ≤ b.particles * C := by
    calc
      _ ≤ ∑ i : Fin b.particles, ‖f (ω u i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin b.particles, C := Finset.sum_le_sum (fun i _ ↦ by
        simpa only [Real.norm_eq_abs] using hC (ω u i))
      _ = _ := by simp
  simpa only [staticFieldHalfOccupation, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
    using norm_integral_le_of_norm_le_const (μ := (volume : Measure Time)) (Eventually.of_forall h)

/-- Mean occupation over one full canonical period, expressed in the two
common-midpoint half bridges. -/
def canonicalStaticFieldOccupation (b : Box) (T : Temperature) (f : Torus b.side → ℝ)
    (p : CanonicalLoopSample b) : ℝ :=
  (staticFieldHalfOccupation b f (canonicalLoopHalfPath b T false p) +
    staticFieldHalfOccupation b f (canonicalLoopHalfPath b T true p)) / 2

theorem measurable_canonicalStaticFieldOccupation (b : Box) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) : Measurable (canonicalStaticFieldOccupation b T f) :=
  (((measurable_staticFieldHalfOccupation b hf).comp (measurable_canonicalLoopHalfPath b T false)).add
    ((measurable_staticFieldHalfOccupation b hf).comp (measurable_canonicalLoopHalfPath b T true))).div_const 2

theorem abs_canonicalStaticFieldOccupation_le (b : Box) (T : Temperature)
    {f : Torus b.side → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (p : CanonicalLoopSample b) :
    |canonicalStaticFieldOccupation b T f p| ≤ b.particles * C := by
  rw [← Real.norm_eq_abs, canonicalStaticFieldOccupation, norm_div, Real.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have h₁ := norm_staticFieldHalfOccupation_le b hC (canonicalLoopHalfPath b T false p)
  have h₂ := norm_staticFieldHalfOccupation_le b hC (canonicalLoopHalfPath b T true p)
  exact (norm_add_le _ _).trans (by linarith)

/-- The unnormalized canonical path measure in the attractive field `-s f`. -/
def canonicalStaticFieldLoopMeasure (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s : ℝ) : Measure (CanonicalLoopSample b) :=
  (permutationLoopMeasure b v (T.val⁻¹ / 2)).withDensity
    (fun p ↦ ENNReal.ofReal (Real.exp ((s / T.val) * canonicalStaticFieldOccupation b T f p)))

/-- Thermal pressure change at attractive field `-s f`, measured in energy units. -/
def canonicalStaticFieldPressure (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s : ℝ) : ℝ :=
  T.val * Real.log (staticFieldPartitionRatio (canonicalLoopMeasure b v T)
    (canonicalStaticFieldOccupation b T f) (s / T.val))

/-- The normalized pressure ratio is the perturbed canonical loop mass
divided by the unperturbed partition function. -/
theorem canonicalStaticFieldLoopMeasure_univ (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (s : ℝ) :
    canonicalStaticFieldLoopMeasure b v T f s univ =
      ENNReal.ofReal (interactionPartitionFunction b v T *
        staticFieldPartitionRatio (canonicalLoopMeasure b v T)
          (canonicalStaticFieldOccupation b T f) (s / T.val)) := by
  let Z := interactionPartitionFunction b v T
  let μ := canonicalLoopMeasure b v T
  let A := canonicalStaticFieldOccupation b T f
  let F (p : CanonicalLoopSample b) := Real.exp ((s / T.val) * A p)
  have hA : Measurable A := measurable_canonicalStaticFieldOccupation b T hf
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hF : Integrable F μ := by
    apply memLp_one_iff_integrable.mp
    refine MemLp.of_bound ((hA.const_mul _).exp.aestronglyMeasurable)
      (Real.exp (|s / T.val| * (b.particles * C))) (Eventually.of_forall fun p ↦ ?_)
    change ‖Real.exp ((s / T.val) * A p)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |(s / T.val) * A p| := le_abs_self _
      _ = |s / T.val| * |A p| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_canonicalStaticFieldOccupation_le b T hC p) (abs_nonneg _)
  change (_ : Measure (CanonicalLoopSample b)) univ = ENNReal.ofReal (Z * ∫ p, F p ∂μ)
  rw [canonicalStaticFieldLoopMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ENNReal.ofReal_mul hZ.le,
    ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  change _ = ENNReal.ofReal Z * ∫⁻ p, ENNReal.ofReal (F p) ∂μ
  unfold μ canonicalLoopMeasure
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Differentiating the physical static pressure gives the period-averaged
one-body occupation at that attractive field. -/
theorem hasDerivAt_canonicalStaticFieldPressure (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (s : ℝ) :
    HasDerivAt (canonicalStaticFieldPressure b v T f)
      (staticFieldTiltedMean (canonicalLoopMeasure b v T)
        (canonicalStaticFieldOccupation b T f) (s / T.val)) s := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have h := hasDerivAt_log_staticFieldPartitionRatio μ (measurable_canonicalStaticFieldOccupation b T hf)
    (abs_canonicalStaticFieldOccupation_le b T hC) (s / T.val)
  have h' := ((h.comp s ((hasDerivAt_id s).div_const T.val)).const_mul T.val)
  convert h' using 1
  · rfl
  · change _ = T.val * (staticFieldTiltedMean μ (canonicalStaticFieldOccupation b T f)
        (s / T.val) * (1 / T.val))
    unfold μ
    field_simp [T.property.ne']

/-- The localized occupations in the original and tilted canonical laws
bound the physical pressure change from below and above. -/
theorem canonicalStaticFieldPressure_bounds (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (s : ℝ) :
    s * (∫ p, canonicalStaticFieldOccupation b T f p ∂canonicalLoopMeasure b v T) ≤
      canonicalStaticFieldPressure b v T f s ∧
    canonicalStaticFieldPressure b v T f s ≤
      s * (∫ p, canonicalStaticFieldOccupation b T f p ∂staticFieldTiltedLaw
        (canonicalLoopMeasure b v T) (canonicalStaticFieldOccupation b T f) (s / T.val)) := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hA := measurable_canonicalStaticFieldOccupation b T hf
  have hB := abs_canonicalStaticFieldOccupation_le b T hC
  have h := staticFieldPartitionRatio_log_bounds μ hA hB (s / T.val)
  have h₁ := mul_le_mul_of_nonneg_left h.1 T.property.le
  have h₂ := mul_le_mul_of_nonneg_left h.2 T.property.le
  have hs : T.val * (s / T.val) = s := by field_simp [T.property.ne']
  rw [← mul_assoc, hs] at h₁ h₂
  rw [integral_staticFieldTiltedLaw μ hA hB]
  exact ⟨h₁, h₂⟩

/-- A localized pressure bound controls mean occupation of the same field
under the original canonical law. -/
theorem canonicalStaticFieldOccupation_le_of_pressure_le (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) {s P : ℝ} (hs : 0 < s)
    (hP : canonicalStaticFieldPressure b v T f s ≤ P) :
    (∫ p, canonicalStaticFieldOccupation b T f p ∂canonicalLoopMeasure b v T) ≤ P / s := by
  have h := (canonicalStaticFieldPressure_bounds b v T hf hC hZ s).1
  exact (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using h.trans hP)

end
end BoseEinstein
