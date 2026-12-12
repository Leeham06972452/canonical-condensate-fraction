import BoseEinstein.CuttingNumberSectors
import BoseEinstein.CuttingUnwrapForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A fixed Dirichlet cell for one reserve particle
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

set_option maxHeartbeats 850000 in
/-- A one-particle reserve cube has a positive Dirichlet partition function
for either interaction. -/
theorem cuttingDirichletPartitionFunction_pos_singleton (L : SideLength) (v : Interaction) (T : Temperature) :
    0 < cuttingDirichletPartitionFunction ⟨1, L⟩ v (L.val / 2) T := by
  let b : Box := ⟨1, L⟩
  let c : LiftedConfiguration b := fun _ _ ↦ L.val / 2
  let χ : ContDiffBump c := ⟨L.val / 16, L.val / 8, div_pos L.property (by norm_num), by linarith [L.property]⟩
  let F (X : LiftedConfiguration b) : ℂ := χ X
  let K : Set (LiftedConfiguration b) :=
    Icc (fun _ _ ↦ L.val / 4) (fun _ _ ↦ L.val - L.val / 4)
  have hF : ContDiff ℝ smoothOrder F := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hFχ : tsupport F ⊆ tsupport χ := by
    apply closure_mono
    intro X hX hzero
    apply hX
    change (χ X : ℂ) = 0
    change χ X = 0 at hzero
    rw [hzero, Complex.ofReal_zero]
  have hFS : tsupport F ⊆ K := by
    intro X hX
    have h := hFχ hX
    rw [χ.tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at h
    have hc (i : Fin b.particles) (j : Fin 3) : |X i j - L.val / 2| ≤ L.val / 8 := by
      change |(X - c) i j| ≤ L.val / 8
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm ((X - c) i) j).trans ((norm_le_pi_norm (X - c) i).trans h)
    exact ⟨fun i j ↦ by linarith [(abs_le.1 (hc i j)).1, L.property],
      fun i j ↦ by linarith [(abs_le.1 (hc i j)).2, L.property]⟩
  have hK : HasCompactSupport F := isCompact_Icc.of_isClosed_subset (isClosed_tsupport F) hFS
  have hC : tsupport F ⊆ fundamentalConfigurationInterior b := by
    intro X hX i j
    have h := hFS hX
    have h₁ : L.val / 4 ≤ X i j := h.1 i j
    have h₂ : X i j ≤ L.val - L.val / 4 := h.2 i j
    exact ⟨by linarith [L.property], by linarith [L.property]⟩
  have hPair (X : LiftedConfiguration b) (_ : X ∈ tsupport F) (i j : Fin b.particles) (hij : i ≠ j) :
      confinementRange v < torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j) :=
    False.elim (hij (Subsingleton.elim i j))
  let f := euclideanCellSmoothTest b v F hF hK hC hPair
  have hf (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      f.toFun (relabelConfiguration b σ X) = f.toFun X := by
    congr 1
    funext i
    rw [relabelConfiguration_apply, Subsingleton.elim (σ i) i]
  have hSup : tsupport f.toFun ⊆ cuttingDirichletSupport b (L.val / 2) := by
    refine (tsupport_extendConfigurationCellWave_subset b hK).trans ?_
    unfold cuttingDirichletSupport
    rw [show L.val / 2 / 2 = L.val / 4 by ring]
    exact image_mono hFS
  let J := f.toBosonicFormTrial hf
  let U : cuttingDirichletDomain b v (L.val / 2) :=
    ⟨J.val, Submodule.le_topologicalClosure _
      ⟨J, Submodule.subset_span ⟨f, hf, hSup, rfl⟩, rfl⟩⟩
  let ψ := cuttingDirichletWave b v (L.val / 2) U
  have hψ : ψ.val = f.jet.1 :=
    congrArg Prod.fst ((hilbertJetEquiv b).apply_symm_apply f.jet)
  have hI : Integrable (fun X ↦ ‖F X‖ ^ 2) := by
    have h : MemLp F 2 (volume : Measure (LiftedConfiguration b)) := hF.continuous.memLp_of_hasCompactSupport hK
    exact h.integrable_norm_pow (by norm_num)
  have hOne : F c = 1 := by
    change (χ c : ℂ) = 1
    rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), Complex.ofReal_one]
  have hNZ : (∫ X, ‖F X‖ ^ 2) ≠ 0 := by
    intro hz
    have h := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hI).1 hz
    have heq : (fun X ↦ ‖F X‖ ^ 2) = (fun _ ↦ (0 : ℝ)) :=
      ((hF.continuous.norm.pow 2).ae_eq_iff_eq (volume : Measure (LiftedConfiguration b)) continuous_const).1 h
    have h := congrFun heq c
    rw [hOne, norm_one, one_pow] at h
    exact one_ne_zero h
  have hψNZ : ‖ψ‖ ^ 2 ≠ 0 := by
    change ‖ψ.val‖ ^ 2 ≠ 0
    rw [hψ, SmoothTest.jet, norm_toLp_complex_sq]
    change (∫ X, ‖F (liftConfiguration b X)‖ ^ 2) ≠ 0
    have hMeas : AEStronglyMeasurable (fun X : LiftedConfiguration b ↦ ‖F X‖ ^ 2) volume :=
      (hF.continuous.norm.pow 2).aestronglyMeasurable
    rw [integral_liftConfiguration_eq_of_support b hMeas]
    · exact hNZ
    · intro X hX
      apply hC
      apply subset_closure
      intro hz
      exact hX (by simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  rcases isEmpty_or_nonempty (CuttingDirichletIndex b v (L.val / 2)) with hEmpty | hNonempty
  · have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      ((cuttingDirichletBasis b v (L.val / 2)).repr ψ)
    have hz := h.tsum_eq
    rw [tsum_empty, LinearIsometryEquiv.norm_map, ENNReal.toReal_ofNat, Real.rpow_two] at hz
    exact False.elim (hψNZ hz.symm)
  · exact @partitionFunction_pos _ hNonempty _ _ (cuttingDirichletPartitionFunction_le b v (L.val / 2) T).1

end
end BoseEinstein
