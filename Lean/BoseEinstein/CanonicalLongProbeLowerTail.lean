import BoseEinstein.CanonicalProbeEscapeTail
import BoseEinstein.SparseFieldPressureCanonical
import BoseEinstein.LongPathLowerBound

/-! The long-occupation lower tail expressed using the actual canonical static pressure. -/

namespace BoseEinstein

open Classical MeasureTheory ProbabilityTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

/-- Occupation of a physical probe by cycles of length at most `Q`, in
units of one full period. Both elementary pieces use the same closing labels. -/
def canonicalShortCycleProbeCount (b : Box) (T : Temperature) (D : Set (Torus b.side))
    (Q : ℕ) (p : CanonicalLoopSample b) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i ↦ rootedCycleLength p.1 i ≤ Q),
    (branchProbeOccupation b D (canonicalLoopHalfPath b T false p) i +
      branchProbeOccupation b D (canonicalLoopHalfPath b T true p) i)) / 2

theorem measurable_canonicalShortCycleProbeCount (b : Box) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) :
    Measurable (canonicalShortCycleProbeCount b T D Q) := by
  unfold canonicalShortCycleProbeCount
  simp_rw [Finset.sum_filter]
  apply Measurable.div_const _ 2
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.ite (measurable_fst (MeasurableSet.of_discrete (s := {σ | rootedCycleLength σ i ≤ Q}))) _
    measurable_const
  exact ((measurable_branchProbeOccupation b hD i).comp (measurable_canonicalLoopHalfPath b T false)).add
    ((measurable_branchProbeOccupation b hD i).comp (measurable_canonicalLoopHalfPath b T true))

theorem canonicalShortCycleProbeCount_nonneg (b : Box) (T : Temperature) (D : Set (Torus b.side))
    (Q : ℕ) (p : CanonicalLoopSample b) : 0 ≤ canonicalShortCycleProbeCount b T D Q p :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ add_nonneg (branchProbeOccupation_nonneg b D _ i)
    (branchProbeOccupation_nonneg b D _ i)) (by norm_num)

theorem canonicalShortCycleProbeCount_le_particles (b : Box) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) (p : CanonicalLoopSample b) :
    canonicalShortCycleProbeCount b T D Q p ≤ b.particles := by
  let S := Finset.univ.filter (fun i ↦ rootedCycleLength p.1 i ≤ Q)
  unfold canonicalShortCycleProbeCount
  apply (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
  calc
    _ ≤ ∑ _i ∈ S, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
      have h₁ := branchProbeOccupation_le_one b hD (canonicalLoopHalfPath b T false p) i
      have h₂ := branchProbeOccupation_le_one b hD (canonicalLoopHalfPath b T true p) i
      linarith
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hCard : S.card ≤ b.particles :=
        (Finset.card_le_univ S).trans_eq (Fintype.card_fin b.particles)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by norm_num)

private theorem staticFieldHalfOccupation_indicator (b : Box) {D : Set (Torus b.side)}
    (hD : MeasurableSet D) (ω : ConfigurationPath b.particles b.side) :
    staticFieldHalfOccupation b (D.indicator 1) ω = ∑ i, branchProbeOccupation b D ω i := by
  unfold staticFieldHalfOccupation branchProbeOccupation
  apply integral_finsetSum
  intro i _
  let f (s : Time) := D.indicator (fun _ ↦ (1 : ℝ)) (ω s i)
  have hF : Measurable f := (measurable_const.indicator hD).comp
    ((continuous_apply i).comp ω.continuous).measurable
  refine (integrable_const (1 : ℝ)).mono' hF.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  by_cases h : ω s i ∈ D <;> simp [h]

/-- Splitting the canonical occupation by cycle length is exact. -/
theorem canonicalLongCycleProbeCount_eq_total_sub_short (b : Box) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ) (p : CanonicalLoopSample b) :
    canonicalLongCycleProbeCount b T D Q p =
      canonicalStaticFieldOccupation b T (D.indicator 1) p - canonicalShortCycleProbeCount b T D Q p := by
  unfold canonicalLongCycleProbeCount canonicalStaticFieldOccupation canonicalShortCycleProbeCount
  rw [staticFieldHalfOccupation_indicator b hD, staticFieldHalfOccupation_indicator b hD,
    ← Finset.sum_add_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ Q < rootedCycleLength p.1 i)]
  simp only [not_lt]
  ring

/-- A repulsive static-pressure upper bound and a short-cycle exponential
moment control the actual canonical long-cycle probe lower tail. -/
theorem canonicalLoop_real_longCycleProbeCount_lowerTail_of_pressure (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ)
    {field fieldShort thermal margin scale : ℝ} (hfield : 0 ≤ field) (hfieldShort : 0 ≤ fieldShort)
    (hPressure : canonicalStaticFieldPressure b v T (D.indicator 1) (-field * T.val) ≤
      T.val * (-field * ((thermal + margin) * scale)))
    (hShort : mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) fieldShort ≤
      Real.exp (fieldShort * ((thermal + margin / 8) * scale))) :
    (canonicalLoopMeasure b v T).real {p | canonicalLongCycleProbeCount b T D Q p ≤ (margin / 4) * scale} ≤
      Real.exp (-field * (margin * scale / 2)) + Real.exp (-fieldShort * (margin * scale / 8)) := by
  let μ := canonicalLoopMeasure b v T
  let f : Torus b.side → ℝ := D.indicator 1
  let N := canonicalStaticFieldOccupation b T f
  let S := canonicalShortCycleProbeCount b T D Q
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  have hf : Measurable f := measurable_const.indicator hD
  have hfBound (x : Torus b.side) : |f x| ≤ 1 := by
    by_cases hx : x ∈ D <;> simp [f, hx]
  have hN : Integrable (fun p ↦ Real.exp ((-field) * N p)) μ := by
    apply integrable_of_le_of_le (g₁ := fun _ ↦ (0 : ℝ)) (g₂ := fun _ ↦ Real.exp (field * b.particles))
      ((measurable_canonicalStaticFieldOccupation b T hf).const_mul _).exp.aestronglyMeasurable
    · exact Eventually.of_forall fun p ↦ Real.exp_nonneg _
    · exact Eventually.of_forall fun p ↦ Real.exp_le_exp.mpr (calc
        _ ≤ |(-field) * N p| := le_abs_self _
        _ = field * |N p| := by rw [abs_mul, abs_neg, abs_of_nonneg hfield]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          simpa only [mul_one] using abs_canonicalStaticFieldOccupation_le b T hfBound p) hfield)
    · exact integrable_const _
    · exact integrable_const _
  have hS : Integrable (fun p ↦ Real.exp (fieldShort * S p)) μ := by
    apply integrable_of_le_of_le (g₁ := fun _ ↦ (0 : ℝ)) (g₂ := fun _ ↦ Real.exp (fieldShort * b.particles))
      ((measurable_canonicalShortCycleProbeCount b T hD Q).const_mul _).exp.aestronglyMeasurable
    · exact Eventually.of_forall fun p ↦ Real.exp_nonneg _
    · exact Eventually.of_forall fun p ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (canonicalShortCycleProbeCount_le_particles b T hD Q p) hfieldShort)
    · exact integrable_const _
    · exact integrable_const _
  have hRatio : (-field * T.val) / T.val = -field := mul_div_cancel_right₀ _ T.property.ne'
  have hLog : Real.log (mgf N μ (-field)) ≤ -field * ((thermal + margin) * scale) := by
    apply le_of_mul_le_mul_left _ T.property
    simpa only [canonicalStaticFieldPressure, hRatio, staticFieldPartitionRatio, mgf, N, μ, f] using hPressure
  have hPos : 0 < mgf N μ (-field) := mgf_pos hN
  have hTotal : mgf N μ (-field) ≤ Real.exp (-field * ((thermal + margin) * scale)) := by
    rw [← Real.exp_log hPos]
    exact Real.exp_le_exp.mpr hLog
  simpa only [canonicalLongCycleProbeCount_eq_total_sub_short b T hD Q] using
    longCycleOccupation_lowerTail μ N S hfield hfieldShort hN hS hTotal hShort

end
end BoseEinstein
