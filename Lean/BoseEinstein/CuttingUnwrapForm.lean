import BoseEinstein.CuttingUnwrapWave

/-!
# Norm, gradient, and interaction on unwrapped form trials
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-- Integrating an interior-supported chart function after lifting from
the torus gives its Euclidean integral. -/
theorem integral_liftConfiguration_eq_of_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Box) {F : LiftedConfiguration b → E} (hF : AEStronglyMeasurable F volume)
    (hS : Function.support F ⊆ fundamentalConfigurationInterior b) :
    (∫ X, F (liftConfiguration b X)) = ∫ Y, F Y := by
  rw [integral_comp_liftConfiguration_eq b hF.restrict]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun X hx ↦
    Function.notMem_support.1 (fun hs ↦ hx (fundamentalConfigurationInterior_subset_box b (hS hs))))

/-- Taking the inner product of the unwrapped functions agrees with the
position-space inner product of the original waves. -/
theorem integral_cuttingUnwrapWave_inner (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f g : SmoothTest b v)
    (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w)
    (hg : tsupport g.toFun ⊆ cuttingDirichletSupport b w) :
    (∫ X, conj (cuttingUnwrapWave b f X) * cuttingUnwrapWave b g X) = ⟪f.jet.1, g.jet.1⟫_ℂ := by
  let F (X : LiftedConfiguration b) := conj (cuttingUnwrapWave b f X) * cuttingUnwrapWave b g X
  have hF : Continuous F := (Complex.continuous_conj.comp (contDiff_cuttingUnwrapWave b hw f hf).continuous).mul
    (contDiff_cuttingUnwrapWave b hw g hg).continuous
  have hSupp : Function.support F ⊆ fundamentalConfigurationInterior b := by
    intro X hX
    refine tsupport_cuttingUnwrapWave_interior b hw f hf (subset_closure ?_)
    intro hZ
    exact hX (by simp only [F, hZ, map_zero, zero_mul])
  change (∫ X, F X) = _
  rw [← integral_liftConfiguration_eq_of_support b hF.aestronglyMeasurable hSupp, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.memLp.coeFn_toLp, g.memLp.coeFn_toLp] with X hX hY
  change f.jet.1 X = f.toFun X at hX
  change g.jet.1 X = g.toFun X at hY
  rw [RCLike.inner_apply, hX, hY]
  simp only [F, cuttingUnwrapWave_lift b hw f hf, cuttingUnwrapWave_lift b hw g hg, mul_comm]

/-- Each unwrapped Cartesian derivative has the original gradient norm. -/
theorem integral_cuttingUnwrapWave_derivative (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) (p : Direction b) :
    (∫ X, ‖fderiv ℝ (cuttingUnwrapWave b f) X (cellDirection p)‖ ^ 2) = ‖f.jet.2 p‖ ^ 2 := by
  let F := cuttingUnwrapWave b f
  let d := cellDirection p
  let G (X : LiftedConfiguration b) := ‖fderiv ℝ F X d‖ ^ 2
  have hG : Continuous G :=
    ((((contDiff_cuttingUnwrapWave b hw f hf).continuous_fderiv (by simp)).clm_apply continuous_const).norm).pow 2
  have hS : Function.support G ⊆ fundamentalConfigurationInterior b := by
    intro X hX
    apply tsupport_cuttingUnwrapWave_interior b hw f hf
    by_contra hn
    apply hX
    change ‖fderiv ℝ F X d‖ ^ 2 = 0
    rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hEq : f.toFun = extendConfigurationCellWave b F := funext (fun X ↦ (cuttingUnwrapWave_lift b hw f hf X).symm)
  have hDer (X : Configuration b) : coordinateDerivative b f.toFun p X = fderiv ℝ F (liftConfiguration b X) d := by
    rw [hEq, coordinateDerivative_extendConfigurationCellWave b (hasCompactSupport_cuttingUnwrapWave b hw f hf)
      (tsupport_cuttingUnwrapWave_interior b hw f hf)]
    rfl
  change (∫ X, G X) = _
  rw [← integral_liftConfiguration_eq_of_support b hG.aestronglyMeasurable hS, SmoothTest.jet, norm_toLp_complex_sq]
  exact integral_congr_ae (Eventually.of_forall (fun X ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hDer X).symm))

/-- The unwrapped wave keeps the exact pair form with the original torus
interaction evaluated on its chart. -/
theorem integral_cuttingUnwrapWave_pairEnergy (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) :
    (∫ X, v.pairEnergy b (projectConfiguration b X) * ‖cuttingUnwrapWave b f X‖ ^ 2) =
       ∫ X, v.pairEnergy b X * ‖f.jet.1 X‖ ^ 2 := by
  let F (X : LiftedConfiguration b) := v.pairEnergy b (projectConfiguration b X) * ‖cuttingUnwrapWave b f X‖ ^ 2
  have hP : Measurable (projectConfiguration b) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact AddCircle.measurable_mk'.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hF : Measurable F :=
    ((v.measurable_pairEnergy b).comp hP).mul ((contDiff_cuttingUnwrapWave b hw f hf).continuous.norm.pow 2).measurable
  have hS : Function.support F ⊆ fundamentalConfigurationInterior b := by
    intro X hX
    apply tsupport_cuttingUnwrapWave_interior b hw f hf
    apply subset_closure
    intro hZ
    exact hX (by simp only [F, hZ, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero])
  change (∫ X, F X) = _
  rw [← integral_liftConfiguration_eq_of_support b hF.aestronglyMeasurable hS]
  apply integral_congr_ae
  filter_upwards [f.memLp.coeFn_toLp] with X hX
  change f.jet.1 X = f.toFun X at hX
  simp only [F, hX, project_liftConfiguration, cuttingUnwrapWave_lift b hw f hf]

end
end BoseEinstein
