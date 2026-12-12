import BoseEinstein.CuttingSeamGradient
import BoseEinstein.IdealAnnulusPhysicalCellTrace

/-!
# The seam cut on physical smooth form tests

The branches preserve the allowed support. Their integrated squared norms
agree with the original norm, and their total kinetic energy has the
uniform quadratic cutoff bound.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators

noncomputable section

theorem cuttingAssignedWave_lift (b : Box) (w : ℝ)
    (s : Fin b.particles → Bool) (f : Configuration b → ℂ) :
    (fun X ↦ cuttingAssignedWave b (cuttingSeamAngle b.side w) s f (projectConfiguration b X)) =
      cuttingLiftedAssignedWave b w s (fun X ↦ f (projectConfiguration b X)) := by
  funext X
  unfold cuttingAssignedWave cuttingLiftedAssignedWave
  rw [Complex.real_smul, Complex.ofReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases s i <;> simp only [cuttingBranchFactor, ite_true, Bool.false_eq_true, ite_false] <;> rfl

/-- Apply the sine and cosine cutoffs to a physical smooth test. -/
def cuttingSmoothTest (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (s : Fin b.particles → Bool) : SmoothTest b v :=
  SmoothTest.ofContDiff b v (cuttingAssignedWave b (cuttingSeamAngle b.side w) s f.toFun)
    (by rw [cuttingAssignedWave_lift]; exact contDiff_cuttingLiftedAssignedWave b hw s f.smooth)
    ((closure_mono (by
      intro X hX hZero
      apply hX
      simp only [cuttingAssignedWave, show f.toFun X = 0 from hZero, mul_zero])).trans f.support_allowed)

@[simp] theorem cuttingSmoothTest_toFun (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (s : Fin b.particles → Bool) :
    (cuttingSmoothTest b v hw f s).toFun = cuttingAssignedWave b (cuttingSeamAngle b.side w) s f.toFun := rfl

theorem sum_cuttingSmoothTest_norm_sq (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) :
    (∑ s : Fin b.particles → Bool, ‖(cuttingSmoothTest b v hw f s).jet.1‖ ^ 2) = ‖f.jet.1‖ ^ 2 := by
  simp_rw [SmoothTest.jet, norm_toLp_complex_sq, cuttingSmoothTest_toFun]
  exact sum_integral_cuttingAssignedWave_norm_sq b volume (continuous_cuttingSeamAngle b.side hw).measurable
    f.memLp.aestronglyMeasurable (f.memLp.integrable_norm_pow (by norm_num))

private theorem sum_jet_derivNorm_eq_integral {b : Box} {v : Interaction} (f : SmoothTest b v) :
    (∑ p : Direction b, ‖f.jet.2 p‖ ^ 2) =
      ∫ X, ∑ p : Direction b, ‖coordinateDerivative b f.toFun p X‖ ^ 2 := by
  simp_rw [SmoothTest.jet, norm_toLp_complex_sq]
  exact (integral_finsetSum _ (fun p _ ↦ (f.partial_memLp p).integrable_norm_pow (by norm_num))).symm

/-- The total kinetic energy of all branches is bounded by the original
kinetic energy plus a constant times particle number over width squared. -/
theorem exists_cuttingSmoothTest_kinetic_bound :
    ∃ C > (0 : ℝ), ∀ (b : Box) (v : Interaction) (w : ℝ) (hw : 0 < w) (f : SmoothTest b v),
      (∑ s : Fin b.particles → Bool, ∑ p : Direction b, ‖(cuttingSmoothTest b v hw f s).jet.2 p‖ ^ 2) ≤
        (∑ p : Direction b, ‖f.jet.2 p‖ ^ 2) + C * b.particles / w ^ 2 * ‖f.jet.1‖ ^ 2 := by
  obtain ⟨C, hC, hD⟩ := exists_cuttingLiftedAssignedWave_kinetic_bound
  refine ⟨C, hC, fun b v w hw f ↦ ?_⟩
  let D (s : Fin b.particles → Bool) (p : Direction b) (X : Configuration b) :=
    ‖coordinateDerivative b (cuttingSmoothTest b v hw f s).toFun p X‖ ^ 2
  let F (p : Direction b) (X : Configuration b) := ‖coordinateDerivative b f.toFun p X‖ ^ 2
  let a := C * b.particles / w ^ 2
  have hD₁ (s : Fin b.particles → Bool) (p : Direction b) : Integrable (D s p) :=
    ((cuttingSmoothTest b v hw f s).partial_memLp p).integrable_norm_pow (by norm_num)
  have hD₂ (s : Fin b.particles → Bool) : Integrable (fun X ↦ ∑ p, D s p X) :=
    integrable_finsetSum _ (fun p _ ↦ hD₁ s p)
  have hF (p : Direction b) : Integrable (F p) := (f.partial_memLp p).integrable_norm_pow (by norm_num)
  have hF₁ : Integrable (fun X ↦ ∑ p, F p X) := integrable_finsetSum _ (fun p _ ↦ hF p)
  have hF₂ : Integrable (fun X ↦ ‖f.toFun X‖ ^ 2) := f.memLp.integrable_norm_pow (by norm_num)
  have hDE (s : Fin b.particles → Bool) (p : Direction b) (X : Configuration b) :
      coordinateDerivative b (cuttingSmoothTest b v hw f s).toFun p X =
        fderiv ℝ (cuttingLiftedAssignedWave b w s (fun Y ↦ f.toFun (projectConfiguration b Y)))
          (liftConfiguration b X) (cellDirection p) := by
    simp only [coordinateDerivative, cuttingSmoothTest_toFun, cuttingAssignedWave_lift, cellDirection]
  have hPt (X : Configuration b) : (∑ s, ∑ p, D s p X) ≤ ∑ p, F p X + a * ‖f.toFun X‖ ^ 2 := by
    simp_rw [D, hDE, F, a]
    simpa only [coordinateDerivative, cellDirection, project_liftConfiguration] using
      hD b w hw f.smooth (liftConfiguration b X)
  calc
    _ = ∫ X, ∑ s, ∑ p, D s p X := by
      simp_rw [sum_jet_derivNorm_eq_integral]
      exact (integral_finsetSum _ (fun s _ ↦ hD₂ s)).symm
    _ ≤ ∫ X, ∑ p, F p X + a * ‖f.toFun X‖ ^ 2 :=
      integral_mono (integrable_finsetSum _ (fun s _ ↦ hD₂ s)) (hF₁.add (hF₂.const_mul a)) hPt
    _ = _ := by
      rw [integral_add hF₁ (hF₂.const_mul a), integral_const_mul, sum_jet_derivNorm_eq_integral,
        SmoothTest.jet, norm_toLp_complex_sq]

/-- The two output subsystems' pair energy in a labelled branch. -/
def cuttingBranchPairEnergy (b : Box) (v : Interaction) (s : Fin b.particles → Bool)
    (X : Configuration b) : ℝ :=
  match v with
  | .hardSphere _ => 0
  | .bounded r => ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin b.particles ↦ i < j),
      if s i = s j then r.periodize b.side (X i - X j) else 0

private theorem cuttingBranchPairEnergy_measurable (b : Box) (v : Interaction)
    (s : Fin b.particles → Bool) : Measurable (cuttingBranchPairEnergy b v s) := by
  cases v with
  | hardSphere a => exact measurable_const
  | bounded r =>
    unfold cuttingBranchPairEnergy
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    split
    · exact (r.measurable_periodize b.side).comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
    · exact measurable_const

private theorem cuttingBranchPairEnergy_mem_Icc (b : Box) (v : Interaction)
    (s : Fin b.particles → Bool) (X : Configuration b) :
    cuttingBranchPairEnergy b v s X ∈ Icc 0 (v.pairEnergy b X) := by
  cases v with
  | hardSphere a => exact ⟨le_rfl, le_rfl⟩
  | bounded r =>
    constructor
    · exact Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ by
        split <;> first | exact r.periodize_nonneg _ _ | exact le_rfl))
    · exact Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ by
        split <;> first | exact le_rfl | exact r.periodize_nonneg _ _))

private theorem integrable_pairEnergy_mul_density {b : Box}
    {U : Configuration b → ℝ} (hU : Measurable U) {C : ℝ}
    (hC : ∀ X, U X ∈ Icc 0 C) {f : Configuration b → ℂ} (hf : MemLp f 2 volume) :
    Integrable (fun X ↦ U X * ‖f X‖ ^ 2) := by
  have hI : Integrable (fun X ↦ ‖f X‖ ^ 2) := hf.integrable_norm_pow (by norm_num)
  apply (hI.const_mul C).mono' (hU.aestronglyMeasurable.mul hI.aestronglyMeasurable)
  refine Filter.Eventually.of_forall (fun X ↦ ?_)
  change ‖U X * ‖f X‖ ^ 2‖ ≤ C * ‖f X‖ ^ 2
  rw [Real.norm_of_nonneg (mul_nonneg (hC X).1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hC X).2 (sq_nonneg _)

/-- Summing the two output pair energies over the cut does not increase the
integrated pair energy of the smooth test. -/
theorem sum_cuttingSmoothTest_pairEnergy_le (b : Box) (v : Interaction) {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) :
    (∑ s : Fin b.particles → Bool, ∫ X, cuttingBranchPairEnergy b v s X *
      ‖(cuttingSmoothTest b v hw f s).toFun X‖ ^ 2) ≤
        ∫ X, v.pairEnergy b X * ‖f.toFun X‖ ^ 2 := by
  obtain ⟨C, _, hC⟩ := v.pairEnergy_bounded b
  have hI (s : Fin b.particles → Bool) :
      Integrable (fun X ↦ cuttingBranchPairEnergy b v s X * ‖(cuttingSmoothTest b v hw f s).toFun X‖ ^ 2) :=
    integrable_pairEnergy_mul_density (cuttingBranchPairEnergy_measurable b v s)
      (fun X ↦ ⟨(cuttingBranchPairEnergy_mem_Icc b v s X).1,
        (cuttingBranchPairEnergy_mem_Icc b v s X).2.trans (hC X)⟩)
      (cuttingSmoothTest b v hw f s).memLp
  have hF := integrable_pairEnergy_mul_density (v.measurable_pairEnergy b)
    (fun X ↦ ⟨v.pairEnergy_nonneg b X, hC X⟩) f.memLp
  rw [← integral_finsetSum _ (fun s _ ↦ hI s)]
  apply integral_mono (integrable_finsetSum _ (fun s _ ↦ hI s)) hF
  intro X
  calc
    _ ≤ ∑ s : Fin b.particles → Bool, v.pairEnergy b X * ‖(cuttingSmoothTest b v hw f s).toFun X‖ ^ 2 :=
      Finset.sum_le_sum (fun s _ ↦ mul_le_mul_of_nonneg_right
        (cuttingBranchPairEnergy_mem_Icc b v s X).2 (sq_nonneg _))
    _ = _ := by
      simp only [← Finset.mul_sum, cuttingSmoothTest_toFun, sum_cuttingAssignedWave_norm_sq]

end
end BoseEinstein
