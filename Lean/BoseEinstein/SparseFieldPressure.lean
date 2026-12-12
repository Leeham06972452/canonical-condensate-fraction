import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Static field pressure of the canonical path law

An attractive static field tilts the canonical loop law by the exponential
of its integrated one-body observable. The log partition derivative is the
mean occupation in that tilted law. The two tangent inequalities relate
the pressure change to the occupations before and after tilting.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

section Pressure

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The partition ratio for an exponential tilt of a probability law. -/
def staticFieldPartitionRatio (A : Ω → ℝ) (s : ℝ) : ℝ :=
  ∫ ω, Real.exp (s * A ω) ∂μ

/-- The normalized exponentially tilted mean of the field observable. -/
def staticFieldTiltedMean (A : Ω → ℝ) (s : ℝ) : ℝ :=
  (∫ ω, A ω * Real.exp (s * A ω) ∂μ) / staticFieldPartitionRatio μ A s

/-- The normalized law after the static field tilt. -/
def staticFieldTiltedLaw (A : Ω → ℝ) (s : ℝ) : Measure Ω :=
  μ.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (s * A ω) / staticFieldPartitionRatio μ A s))

private theorem integrable_of_measurable_norm_bound {A : Ω → ℝ}
    (hA : Measurable A) {C : ℝ} (hC : ∀ ω, ‖A ω‖ ≤ C) : Integrable A μ :=
  memLp_one_iff_integrable.mp (MemLp.of_bound hA.aestronglyMeasurable C (Eventually.of_forall hC))

omit [MeasurableSpace Ω] in
private theorem staticField_exp_bound {A : Ω → ℝ} {C : ℝ} (hC : ∀ ω, |A ω| ≤ C) (s : ℝ)
    (ω : Ω) : Real.exp (s * A ω) ≤ Real.exp (|s| * C) := by
  apply Real.exp_le_exp.mpr
  calc
    s * A ω ≤ |s * A ω| := le_abs_self _
    _ = |s| * |A ω| := abs_mul _ _
    _ ≤ |s| * C := mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg _)

private theorem integrable_staticField_exp {A : Ω → ℝ} (hA : Measurable A)
    {C : ℝ} (hC : ∀ ω, |A ω| ≤ C) (s : ℝ) :
    Integrable (fun ω ↦ Real.exp (s * A ω)) μ := by
  apply integrable_of_measurable_norm_bound μ (hA.const_mul s).exp
  intro ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact staticField_exp_bound hC s ω

private theorem integrable_staticField_weighted {A : Ω → ℝ} (hA : Measurable A)
    {C : ℝ} (hC : ∀ ω, |A ω| ≤ C) (s : ℝ) :
    Integrable (fun ω ↦ A ω * Real.exp (s * A ω)) μ := by
  apply integrable_of_measurable_norm_bound μ (hA.mul (hA.const_mul s).exp)
  intro ω
  change ‖A ω * Real.exp (s * A ω)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (hC ω) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (staticField_exp_bound hC s ω) ((abs_nonneg _).trans (hC ω)))

theorem staticFieldPartitionRatio_pos {A : Ω → ℝ} (hA : Measurable A)
    {C : ℝ} (hC : ∀ ω, |A ω| ≤ C) (s : ℝ) : 0 < staticFieldPartitionRatio μ A s := by
  have hpos : 0 < Real.exp (-(|s| * C)) := Real.exp_pos _
  apply hpos.trans_le
  have h := integral_mono (integrable_const (μ := μ) (Real.exp (-(|s| * C))))
    (integrable_staticField_exp μ hA hC s) (fun ω ↦ Real.exp_le_exp.mpr (calc
      -(|s| * C) ≤ -|s * A ω| := by rw [abs_mul]; gcongr; exact hC ω
      _ ≤ s * A ω := neg_abs_le _))
  simpa [staticFieldPartitionRatio] using h

theorem staticFieldPartitionRatio_zero (A : Ω → ℝ) : staticFieldPartitionRatio μ A 0 = 1 := by
  simp [staticFieldPartitionRatio]

theorem isProbabilityMeasure_staticFieldTiltedLaw {A : Ω → ℝ} (hA : Measurable A)
    {C : ℝ} (hC : ∀ ω, |A ω| ≤ C) (s : ℝ) :
    IsProbabilityMeasure (staticFieldTiltedLaw μ A s) := by
  let Z := staticFieldPartitionRatio μ A s
  have hZ : 0 < Z := staticFieldPartitionRatio_pos μ hA hC s
  have hF := integrable_staticField_exp μ hA hC s
  constructor
  rw [staticFieldTiltedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hF.div_const Z)
      (Eventually.of_forall fun _ ↦ (div_pos (Real.exp_pos _) hZ).le),
    integral_div, show (∫ ω, Real.exp (s * A ω) ∂μ) = Z from rfl, div_self hZ.ne', ENNReal.ofReal_one]

theorem integral_staticFieldTiltedLaw {A : Ω → ℝ} (hA : Measurable A)
    {C : ℝ} (hC : ∀ ω, |A ω| ≤ C) (s : ℝ) :
    (∫ ω, A ω ∂staticFieldTiltedLaw μ A s) = staticFieldTiltedMean μ A s := by
  let Z := staticFieldPartitionRatio μ A s
  have hZ : 0 < Z := staticFieldPartitionRatio_pos μ hA hC s
  have h : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (s * A ω) / Z)) :=
    ((hA.const_mul s).exp.div_const Z).ennreal_ofReal
  rw [staticFieldTiltedLaw, integral_withDensity_eq_integral_toReal_smul h
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_pos (Real.exp_pos _) hZ).le, smul_eq_mul]
  unfold staticFieldTiltedMean
  rw [← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ ↦ by ring

private theorem hasDerivAt_staticFieldPartitionRatio {A : Ω → ℝ} (hA : Measurable A)
    {C : ℝ} (hC : ∀ ω, |A ω| ≤ C) (s : ℝ) :
    HasDerivAt (staticFieldPartitionRatio μ A) (∫ ω, A ω * Real.exp (s * A ω) ∂μ) s := by
  let F (t : ℝ) (ω : Ω) := Real.exp (t * A ω)
  let D (t : ℝ) (ω : Ω) := A ω * Real.exp (t * A ω)
  have hF (t : ℝ) : Measurable (F t) := (hA.const_mul t).exp
  have hD (t : ℝ) : Measurable (D t) := hA.mul (hF t)
  have hbound (ω : Ω) (t : ℝ) (ht : t ∈ Ioo (s - 1) (s + 1)) :
      ‖D t ω‖ ≤ C * Real.exp ((|s| + 1) * C) := by
    have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC ω)
    have ht' : |t| ≤ |s| + 1 := by
      apply abs_le.mpr
      exact ⟨by linarith [ht.1, neg_abs_le s], by linarith [ht.2, le_abs_self s]⟩
    change ‖A ω * Real.exp (t * A ω)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ C * Real.exp (|t| * C) :=
        (mul_le_mul_of_nonneg_right (hC ω) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left (staticField_exp_bound hC t ω) hC₀)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht' hC₀)) hC₀
  have hD' (ω : Ω) (t : ℝ) : HasDerivAt (F · ω) (D t ω) t := by
    have hm : HasDerivAt (fun x : ℝ ↦ x * A ω) (A ω) t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const (A ω)
    convert hm.exp using 1
    exact mul_comm _ _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := D)
    (Ioo_mem_nhds (by linarith : s - 1 < s) (by linarith : s < s + 1))
    (Eventually.of_forall fun t ↦ (hF t).aestronglyMeasurable)
    (integrable_staticField_exp μ hA hC s) (hD s).aestronglyMeasurable
    (Eventually.of_forall hbound) (integrable_const _)
    (Eventually.of_forall fun ω t _ ↦ hD' ω t)).2

/-- Differentiating the log partition ratio yields the field occupation in
the normalized tilted law. -/
theorem hasDerivAt_log_staticFieldPartitionRatio {A : Ω → ℝ} (hA : Measurable A)
    {C : ℝ} (hC : ∀ ω, |A ω| ≤ C) (s : ℝ) :
    HasDerivAt (fun t ↦ Real.log (staticFieldPartitionRatio μ A t))
      (staticFieldTiltedMean μ A s) s :=
  (hasDerivAt_staticFieldPartitionRatio μ hA hC s).log
    (staticFieldPartitionRatio_pos μ hA hC s).ne'

/-- The occupation before and after an exponential tilt brackets the
logarithmic partition change. -/
theorem staticFieldPartitionRatio_log_bounds {A : Ω → ℝ} (hA : Measurable A)
    {C : ℝ} (hC : ∀ ω, |A ω| ≤ C) (s : ℝ) :
    s * (∫ ω, A ω ∂μ) ≤ Real.log (staticFieldPartitionRatio μ A s) ∧
      Real.log (staticFieldPartitionRatio μ A s) ≤ s * staticFieldTiltedMean μ A s := by
  let F (ω : Ω) := Real.exp (s * A ω)
  let Z := staticFieldPartitionRatio μ A s
  let p := Real.log Z
  have hZ : 0 < Z := staticFieldPartitionRatio_pos μ hA hC s
  have hp : Real.exp p = Z := Real.exp_log hZ
  have hF : Integrable F μ := integrable_staticField_exp μ hA hC s
  have hAF : Integrable (fun ω ↦ A ω * F ω) μ := integrable_staticField_weighted μ hA hC s
  have hA' : Integrable A μ := integrable_of_measurable_norm_bound μ hA
    (fun ω ↦ by simpa only [Real.norm_eq_abs] using hC ω)
  change s * (∫ ω, A ω ∂μ) ≤ p ∧ p ≤ s * ((∫ ω, A ω * F ω ∂μ) / Z)
  constructor
  · have h := integral_mono (((integrable_const (1 - p)).add (hA'.const_mul s)))
      (hF.div_const Z) (fun ω ↦ calc
        1 - p + s * A ω = s * A ω - p + 1 := by ring
        _ ≤ Real.exp (s * A ω - p) := Real.add_one_le_exp _
        _ = F ω / Z := by rw [Real.exp_sub, hp])
    change (∫ ω, (1 - p) + s * A ω ∂μ) ≤ ∫ ω, F ω / Z ∂μ at h
    rw [integral_add (integrable_const _) (hA'.const_mul s), integral_const, integral_const_mul,
      integral_div, show (∫ ω, F ω ∂μ) = Z from rfl, div_self hZ.ne'] at h
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
    linarith
  · have h := integral_mono ((hF.const_mul (1 + p)).sub (hAF.const_mul s))
      (integrable_const Z) (fun ω ↦ calc
        (1 + p) * F ω - s * (A ω * F ω) = (p - s * A ω + 1) * F ω := by ring
        _ ≤ Real.exp (p - s * A ω) * F ω :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = Z := by rw [Real.exp_sub, hp, ← show F ω = Real.exp (s * A ω) from rfl,
          div_mul_cancel₀ _ (Real.exp_ne_zero _)])
    change (∫ ω, (1 + p) * F ω - s * (A ω * F ω) ∂μ) ≤ ∫ _ : Ω, Z ∂μ at h
    rw [integral_sub (hF.const_mul _) (hAF.const_mul _), integral_const, integral_const_mul,
      integral_const_mul, show (∫ ω, F ω ∂μ) = Z from rfl] at h
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
    rw [← mul_div_assoc, le_div_iff₀ hZ]
    linarith

end Pressure

end
end BoseEinstein
