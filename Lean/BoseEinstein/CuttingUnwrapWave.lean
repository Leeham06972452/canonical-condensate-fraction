import BoseEinstein.CuttingDirichletCore
import BoseEinstein.IdealAnnulusPhysicalCellTrace

/-!
# Lifting smooth interior form trials into Euclidean space
-/

namespace BoseEinstein

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem cuttingInteriorCube_subset_fundamental (b : Box) {w : ℝ} (hw : 0 < w) :
    Icc (fun _ _ ↦ w / 2 : LiftedConfiguration b) (fun _ _ ↦ b.side.val - w / 2) ⊆
      fundamentalConfigurationInterior b := by
  intro X hX i j
  have h₁ := hX.1 i j
  have h₂ := hX.2 i j
  exact ⟨by linarith, by linarith⟩

private theorem lift_project_eq_in_cuttingInterior (b : Box) {X : LiftedConfiguration b}
    (hX : X ∈ fundamentalConfigurationInterior b) :
    liftConfiguration b (projectConfiguration b X) = X := by
  funext i j
  exact liftedCoordinate_project_of_mem_Ico b.side ⟨(hX i j).1.le, (hX i j).2⟩

private theorem cuttingDirichletSupport_lift (b : Box) {w : ℝ} (hw : 0 < w)
    {X : Configuration b} (hX : X ∈ cuttingDirichletSupport b w) :
    liftConfiguration b X ∈ Icc (fun _ _ ↦ w / 2 : LiftedConfiguration b) (fun _ _ ↦ b.side.val - w / 2) := by
  obtain ⟨Y, hY, rfl⟩ := hX
  rwa [lift_project_eq_in_cuttingInterior b (cuttingInteriorCube_subset_fundamental b hw hY)]

/-- Lift an interior torus wave to its fundamental cube and extend by zero. -/
def cuttingUnwrapWave (b : Box) {v : Interaction} (f : SmoothTest b v) : LiftedConfiguration b → ℂ :=
  (fundamentalConfigurationInterior b).indicator (f.toFun ∘ projectConfiguration b)

private theorem support_cuttingUnwrapWave_interiorCube (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) :
    Function.support (cuttingUnwrapWave b f) ⊆
      Icc (fun _ _ ↦ w / 2 : LiftedConfiguration b) (fun _ _ ↦ b.side.val - w / 2) := by
  classical
  intro X hX
  have hI : X ∈ fundamentalConfigurationInterior b := by
    by_contra h
    exact hX (indicator_of_notMem h _)
  have hN : projectConfiguration b X ∈ Function.support f.toFun := by
    change f.toFun (projectConfiguration b X) ≠ 0
    change cuttingUnwrapWave b f X ≠ 0 at hX
    simpa only [cuttingUnwrapWave, indicator_of_mem hI, Function.comp_apply] using hX
  have hL := cuttingDirichletSupport_lift b hw (hf (subset_closure hN))
  rwa [lift_project_eq_in_cuttingInterior b hI] at hL

theorem tsupport_cuttingUnwrapWave_interiorCube (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) :
    tsupport (cuttingUnwrapWave b f) ⊆
      Icc (fun _ _ ↦ w / 2 : LiftedConfiguration b) (fun _ _ ↦ b.side.val - w / 2) :=
  closure_minimal (support_cuttingUnwrapWave_interiorCube b hw f hf) isClosed_Icc

theorem tsupport_cuttingUnwrapWave_interior (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) :
    tsupport (cuttingUnwrapWave b f) ⊆ fundamentalConfigurationInterior b :=
  (tsupport_cuttingUnwrapWave_interiorCube b hw f hf).trans (cuttingInteriorCube_subset_fundamental b hw)

theorem hasCompactSupport_cuttingUnwrapWave (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) :
    HasCompactSupport (cuttingUnwrapWave b f) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_cuttingUnwrapWave_interiorCube b hw f hf)

theorem contDiff_cuttingUnwrapWave (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w)
    (f : SmoothTest b v) (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) :
    ContDiff ℝ smoothOrder (cuttingUnwrapWave b f) := by
  classical
  apply contDiff_iff_contDiffAt.2
  intro X
  by_cases hX : X ∈ fundamentalConfigurationInterior b
  · apply (f.smooth.contDiffAt (x := X)).congr_of_eventuallyEq
    filter_upwards [(isOpen_fundamentalConfigurationInterior b).mem_nhds hX] with Y hY
    exact indicator_of_mem hY _
  · have hZ : X ∉ tsupport (cuttingUnwrapWave b f) := fun h ↦ hX (tsupport_cuttingUnwrapWave_interior b hw f hf h)
    have hn := (isClosed_tsupport (cuttingUnwrapWave b f)).isOpen_compl.mem_nhds hZ
    apply (contDiffAt_const : ContDiffAt ℝ smoothOrder (fun _ : LiftedConfiguration b ↦ (0 : ℂ)) X).congr_of_eventuallyEq
    filter_upwards [hn] with Y hY
    exact Function.notMem_support.1 (fun h ↦ hY (subset_closure h))

theorem project_mem_allowed_of_cuttingUnwrapWave (b : Box) {v : Interaction} (f : SmoothTest b v)
    {X : LiftedConfiguration b} (hX : X ∈ tsupport (cuttingUnwrapWave b f)) :
    projectConfiguration b X ∈ v.allowed b := by
  have hP : Continuous (projectConfiguration b) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (AddCircle.continuous_mk' b.side.val).comp ((continuous_apply j).comp (continuous_apply i))
  have hSup : Function.support (cuttingUnwrapWave b f) ⊆
      Function.support (f.toFun ∘ projectConfiguration b) := by
    intro Y hY
    by_contra hz
    apply hY
    exact indicator_apply_eq_zero.mpr (fun _ ↦ Function.notMem_support.1 hz)
  exact f.support_allowed ((closure_mono hSup).trans (tsupport_comp_subset_preimage f.toFun hP) hX)

theorem cuttingUnwrapWave_lift (b : Box) {v : Interaction} {w : ℝ} (hw : 0 < w) (f : SmoothTest b v)
    (hf : tsupport f.toFun ⊆ cuttingDirichletSupport b w) (X : Configuration b) :
    cuttingUnwrapWave b f (liftConfiguration b X) = f.toFun X := by
  classical
  by_cases h : f.toFun X = 0
  · have h' : (f.toFun ∘ projectConfiguration b) (liftConfiguration b X) = 0 := by
      simpa only [Function.comp_apply, project_liftConfiguration] using h
    rw [cuttingUnwrapWave, h]
    exact indicator_apply_eq_zero.mpr (fun _ ↦ h')
  · have hL := cuttingDirichletSupport_lift b hw (hf (subset_closure h))
    rw [cuttingUnwrapWave, indicator_of_mem (cuttingInteriorCube_subset_fundamental b hw hL),
      Function.comp_apply, project_liftConfiguration]

theorem cuttingUnwrapWave_permute (b : Box) {v : Interaction} (f : SmoothTest b v)
    (hf : ∀ (σ : Equiv.Perm (Fin b.particles)) X, f.toFun (relabelConfiguration b σ X) = f.toFun X)
    (σ : Equiv.Perm (Fin b.particles)) (X : LiftedConfiguration b) :
    cuttingUnwrapWave b f (X ∘ σ) = cuttingUnwrapWave b f X := by
  classical
  have hI : X ∘ σ ∈ fundamentalConfigurationInterior b ↔ X ∈ fundamentalConfigurationInterior b := by
    constructor
    · intro h i j
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i) j
    · intro h i j
      exact h (σ i) j
  have hP : projectConfiguration b (X ∘ σ) = relabelConfiguration b σ (projectConfiguration b X) := by
    funext i j
    rw [relabelConfiguration_apply]
    rfl
  by_cases h : X ∈ fundamentalConfigurationInterior b
  · simp only [cuttingUnwrapWave, indicator_of_mem h, indicator_of_mem (hI.2 h), Function.comp_apply, hP, hf]
  · simp only [cuttingUnwrapWave, indicator_of_notMem h, indicator_of_notMem (fun hx ↦ h (hI.1 hx))]

end
end BoseEinstein
