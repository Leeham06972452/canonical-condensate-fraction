import BoseEinstein.BridgePartition
import BoseEinstein.CuttingRetainedForm
import BoseEinstein.CuttingSeamSmoothForm

/-!
# The cut wave on the two factors of the label partition

The original position measure splits into the product measures of the
two outputs. At a fixed discarded configuration, the left slice is
exactly the smooth Dirichlet form trial.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

private theorem measurable_smoothTest_wave {b : Box} {v : Interaction} (f : SmoothTest b v) :
    Measurable f.toFun := by
  have h := (f.smooth.continuous.measurable.comp (measurable_liftConfiguration b))
  simpa only [Function.comp_def, project_liftConfiguration] using h

private theorem exists_bound_smoothTest_wave {b : Box} {v : Interaction} (f : SmoothTest b v) :
    ∃ C : ℝ, ∀ X, ‖f.toFun X‖ ≤ C := by
  let K : Set (LiftedConfiguration b) := Icc 0 (fun _ _ ↦ b.side.val)
  obtain ⟨C, hC⟩ := (show IsCompact K from isCompact_Icc).exists_bound_of_continuousOn
    f.smooth.continuous.continuousOn
  refine ⟨C, fun X ↦ ?_⟩
  have hx : liftConfiguration b X ∈ K := ⟨fun i j ↦ (liftedCoordinate_mem_Ico b.side (X i j)).1,
    fun i j ↦ (liftedCoordinate_mem_Ico b.side (X i j)).2.le⟩
  exact (project_liftConfiguration b X) ▸ hC (liftConfiguration b X) hx

/-- A branch of the wave with coordinates grouped by retained and discarded labels. -/
def cuttingProductWave (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v) :
    Configuration ⟨n, b.side⟩ × Configuration ⟨m, b.side⟩ → ℂ :=
  (cuttingSmoothTest b v hw f (cuttingAssignment e)).toFun ∘ (splitPi e.symm).symm

theorem measurable_cuttingProductWave (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v) :
    Measurable (cuttingProductWave b v e hw f) :=
  (measurable_smoothTest_wave _).comp (splitPi e.symm).symm.measurable

theorem exists_bound_cuttingProductWave (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v) :
    ∃ C : ℝ, ∀ X, ‖cuttingProductWave b v e hw f X‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_smoothTest_wave (cuttingSmoothTest b v hw f (cuttingAssignment e))
  exact ⟨C, fun X ↦ hC ((splitPi e.symm).symm X)⟩

private theorem project_mergeCutCoordinates_lifts (b : Box) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) (X : Configuration ⟨n, b.side⟩) (Y : Configuration ⟨m, b.side⟩) :
    projectConfiguration b (mergeCutCoordinates e (liftConfiguration ⟨n, b.side⟩ X) (liftConfiguration ⟨m, b.side⟩ Y)) =
      (splitPi e.symm).symm (X, Y) := by
  apply (splitPi e.symm).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i j
    rw [splitPi_fst_apply]
    change (((mergeCutCoordinates e (liftConfiguration ⟨n, b.side⟩ X) (liftConfiguration ⟨m, b.side⟩ Y))
      (e.symm (Sum.inl i)) j : ℝ) : AddCircle b.side.val) = X i j
    simp only [mergeCutCoordinates, Equiv.apply_symm_apply, Sum.elim_inl]
    exact congrFun (congrFun (project_liftConfiguration ⟨n, b.side⟩ X) i) j
  · funext i j
    rw [splitPi_snd_apply]
    change (((mergeCutCoordinates e (liftConfiguration ⟨n, b.side⟩ X) (liftConfiguration ⟨m, b.side⟩ Y))
      (e.symm (Sum.inr i)) j : ℝ) : AddCircle b.side.val) = Y i j
    simp only [mergeCutCoordinates, Equiv.apply_symm_apply, Sum.elim_inr]
    exact congrFun (congrFun (project_liftConfiguration ⟨m, b.side⟩ Y) i) j

/-- The left section of the labelled product wave is the retained Dirichlet trial. -/
theorem cuttingProductWave_left_slice (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (X : Configuration ⟨n, b.side⟩) (Y : Configuration ⟨m, b.side⟩) :
    cuttingProductWave b v e hw f (X, Y) =
      (cuttingRetainedSmoothTest b v e hw f (liftConfiguration ⟨m, b.side⟩ Y)).toFun X := by
  let A : Box := ⟨n, b.side⟩
  let D : Box := ⟨m, b.side⟩
  let ψ (Z : LiftedConfiguration b) := f.toFun (projectConfiguration b Z)
  let X' := liftConfiguration A X
  let Y' := liftConfiguration D Y
  have hX : X' ∈ fundamentalConfigurationBox A :=
    mem_univ_pi.2 (fun i ↦ mem_univ_pi.2 (fun j ↦ liftedCoordinate_mem_Ico b.side (X i j)))
  change (cuttingSmoothTest b v hw f (cuttingAssignment e)).toFun ((splitPi e.symm).symm (X, Y)) =
    cuttingRetainedSlice b e w ψ Y' X'
  rw [cuttingRetainedSlice_eq_liftedBranch b e w ψ Y' X' hX, ← cuttingAssignedWave_lift,
    ← cuttingSmoothTest_toFun b v hw f (cuttingAssignment e)]
  change _ = (cuttingSmoothTest b v hw f (cuttingAssignment e)).toFun
    (projectConfiguration b (mergeCutCoordinates e (liftConfiguration A X) (liftConfiguration D Y)))
  rw [project_mergeCutCoordinates_lifts b e X Y]

theorem integral_cuttingProductWave_norm_sq (b : Box) (v : Interaction) {n m : ℕ}
    (e : Fin b.particles ≃ Fin n ⊕ Fin m) {w : ℝ} (hw : 0 < w) (f : SmoothTest b v) :
    (∫ XY, ‖cuttingProductWave b v e hw f XY‖ ^ 2
      ∂(volume : Measure (Configuration ⟨n, b.side⟩)).prod (volume : Measure (Configuration ⟨m, b.side⟩))) =
      ‖(cuttingSmoothTest b v hw f (cuttingAssignment e)).jet.1‖ ^ 2 := by
  let g := cuttingSmoothTest b v hw f (cuttingAssignment e)
  rw [SmoothTest.jet, norm_toLp_complex_sq]
  have h := (measurePreserving_splitPi (volume : Measure (Torus b.side)) e.symm).symm.integral_comp'
    (fun X ↦ ‖g.toFun X‖ ^ 2)
  exact h

end
end BoseEinstein
