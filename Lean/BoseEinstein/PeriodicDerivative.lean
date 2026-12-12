import BoseEinstein.Kinetic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integration of periodic derivatives

The translation invariance of the configuration measure makes the integral
of a smooth periodic derivative vanish. Differentiation under the integral
is justified by a compact set containing the translated lifts.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped Topology

noncomputable section

private def liftedCube (b : Box) : Set (LiftedConfiguration b) :=
  Set.Icc 0 (fun _ _ ↦ b.side.val)

private theorem liftConfiguration_mem_cube (b : Box) (X : Configuration b) :
    liftConfiguration b X ∈ liftedCube b :=
  ⟨fun i j ↦ (liftedCoordinate_mem_Ico b.side (X i j)).1,
    fun i j ↦ (liftedCoordinate_mem_Ico b.side (X i j)).2.le⟩

private theorem integrable_comp_liftConfiguration (b : Box) {F : LiftedConfiguration b → ℂ}
    (hF : Continuous F) : Integrable (F ∘ liftConfiguration b) (volume : Measure (Configuration b)) := by
  have : IsFiniteMeasure (volume : Measure (Configuration b)) :=
    ⟨by rw [configuration_volume_univ]; exact ENNReal.ofReal_lt_top⟩
  have hc : IsCompact (liftedCube b) := isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hF.continuousOn
  exact (integrable_const C).mono' (hF.measurable.comp (measurable_liftConfiguration b)).aestronglyMeasurable
    (Eventually.of_forall fun X ↦ hC _ (liftConfiguration_mem_cube b X))

theorem integrable_of_contDiff_lift (b : Box) {f : Configuration b → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : LiftedConfiguration b ↦ f (projectConfiguration b X))) :
    Integrable f (volume : Measure (Configuration b)) := by
  have h := integrable_comp_liftConfiguration b hf.continuous
  change Integrable (fun X ↦ f (projectConfiguration b (liftConfiguration b X))) (volume : Measure (Configuration b)) at h
  simpa only [project_liftConfiguration] using h

theorem integrable_coordinateDerivative (b : Box) {f : Configuration b → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : LiftedConfiguration b ↦ f (projectConfiguration b X))) (p : Direction b) :
    Integrable (coordinateDerivative b f p) (volume : Measure (Configuration b)) :=
  integrable_comp_liftConfiguration b ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)

private theorem projectConfiguration_add (b : Box) (X Y : LiftedConfiguration b) :
    projectConfiguration b (X + Y) = projectConfiguration b X + projectConfiguration b Y := by
  funext i j
  exact AddCircle.coe_add (p := b.side.val) (X i j) (Y i j)

theorem integral_coordinateDerivative_eq_zero (b : Box) {f : Configuration b → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : LiftedConfiguration b ↦ f (projectConfiguration b X))) (p : Direction b) :
    (∫ X, coordinateDerivative b f p X ∂(volume : Measure (Configuration b))) = 0 := by
  let e : LiftedConfiguration b := Pi.single p.1 (Pi.single p.2 1)
  let fLift (Y : LiftedConfiguration b) := f (projectConfiguration b Y)
  let A (t : ℝ) (X : Configuration b) := liftConfiguration b X + t • e
  let F (t : ℝ) (X : Configuration b) := fLift (A t X)
  let D (t : ℝ) (X : Configuration b) := fderiv ℝ fLift (A t X) e
  have hD : Continuous (fun Y ↦ fderiv ℝ fLift Y e) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hmeas (t : ℝ) : Measurable (A t) := (measurable_liftConfiguration b).add measurable_const
  have hD0 : D 0 = coordinateDerivative b f p := by
    funext X
    simp only [D, A, e, zero_smul, add_zero, coordinateDerivative, fLift]
  have hF0 : F 0 = f := by
    funext X
    simp only [F, A, fLift, zero_smul, add_zero, project_liftConfiguration]
  have hderiv (X : Configuration b) (t : ℝ) : HasDerivAt (F · X) (D t X) t := by
    have hA : HasDerivAt (A · X) e t := by
      simpa only [A, one_smul] using ((hasDerivAt_id' t).smul_const e).const_add (liftConfiguration b X)
    exact ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hA
  let K := liftedCube b ×ˢ Set.Icc (-1 : ℝ) 1
  let shift (z : LiftedConfiguration b × ℝ) := z.1 + z.2 • e
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hShift : Continuous shift := continuous_fst.add (continuous_snd.smul continuous_const)
  obtain ⟨C, hC⟩ := (hK.image hShift).exists_bound_of_continuousOn hD.continuousOn
  have hbound (X : Configuration b) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : ‖D t X‖ ≤ C :=
    hC _ ⟨(liftConfiguration b X, t), ⟨liftConfiguration_mem_cube b X, ht⟩, rfl⟩
  have : IsFiniteMeasure (volume : Measure (Configuration b)) :=
    ⟨by rw [configuration_volume_univ]; exact ENNReal.ofReal_lt_top⟩
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (Configuration b))) (F := F) (F' := D) (x₀ := (0 : ℝ))
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t ↦ (hf.continuous.measurable.comp (hmeas t)).aestronglyMeasurable)
    (hF0.symm ▸ integrable_of_contDiff_lift b hf)
    ((hD.measurable.comp (hmeas 0)).aestronglyMeasurable)
    (Eventually.of_forall hbound) (integrable_const C)
    (Eventually.of_forall fun X t _ ↦ hderiv X t)).2
  have hconstant : (fun t ↦ ∫ X, F t X ∂(volume : Measure (Configuration b))) =
      fun _ : ℝ ↦ ∫ X, f X ∂(volume : Measure (Configuration b)) := by
    let _ := configurationVolume_isAddHaarMeasure b
    funext t
    have htranslate (X : Configuration b) : F t X = f (X + projectConfiguration b (t • e)) := by
      simp only [F, fLift, A, projectConfiguration_add, project_liftConfiguration]
    simp_rw [htranslate]
    exact integral_add_right_eq_self f _
  rw [hconstant, hD0] at hd
  exact hd.unique (hasDerivAt_const 0 _)

end
end BoseEinstein
