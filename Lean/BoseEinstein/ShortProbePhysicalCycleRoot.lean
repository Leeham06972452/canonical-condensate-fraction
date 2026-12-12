import BoseEinstein.ShortProbeCyclePinnedTransport
import BoseEinstein.ShortProbePinnedSparseRoot

/-! The exact weighted physical phase marginal on one free canonical cycle. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.PathCutoff (meshTime)
open scoped ENNReal BigOperators
open private endpointKernel_shortProbeDiagonalEndpoints from BoseEinstein.ShortProbePinnedDiagonalRoot

noncomputable section

private theorem branchProbeOccupation_chronological_slot (b : Box) (d : {t : ℝ // 0 < t})
    (σ : Equiv.Perm (Fin b.particles)) (D : Set (Torus b.side)) (p : LoopPathSample b)
    (c : Bool) (i : Fin b.particles) :
    branchProbeOccupation ⟨1, b.side⟩ D ((fixedTwoCutChronologicalPaths b d 1 σ p).2 (c, i)) 0 =
      branchProbeOccupation b D (if c then firstOccupationBranch b d.val p else secondOccupationBranch b d.val σ p) i := by
  -- Expand only the elementary path argument, keeping its numbered slot explicit.
  let a := (fixedTwoCutChronologicalPaths b d 1 σ p).2 (c, i)
  let q := if c then firstOccupationBranch b d.val p else secondOccupationBranch b d.val σ p
  let f (s : Time) := D.indicator (fun _ ↦ (1 : ℝ)) (a s 0)
  have hPoint (s : Time) : f (if c then reverseTime s else s) = D.indicator (fun _ ↦ (1 : ℝ)) (q s i) := by
    exact congrArg (D.indicator (fun _ ↦ (1 : ℝ)))
      (fixedTwoCutChronologicalPaths_one_apply b d σ p i s c)
  change (∫ s, f s) = ∫ s : Time, D.indicator (fun _ ↦ (1 : ℝ)) (q s i)
  calc
    _ = ∫ s, f (if c then reverseTime s else s) := by
      cases c
      · rfl
      · exact (unitInterval.measurePreserving_symm.integral_comp
          unitInterval.symmMeasurableEquiv.measurableEmbedding f).symm
    _ = _ := integral_congr_ae (.of_forall hPoint)

set_option maxHeartbeats 1000000 in
/-- The original free canonical half-branch phase and summed occupation
become the same phase and the full occupation on a heat-scaled diagonal bridge. -/
theorem lintegral_finRotate_weightedPhase_eq_pinned (b : Box) (d : {t : ℝ // 0 < t})
    (n : ℕ) (hn : (List.replicate n d).length + 1 = 2 * b.particles)
    (field : ℝ) {D U : Set (Torus b.side)} (hD : MeasurableSet D) (hU : MeasurableSet U)
    (i : Fin b.particles) (s : Time) (c : Bool) :
    let B : Box := ⟨1, b.side⟩
    let lengths := List.replicate n d
    let t := (openArmChainDuration d lengths).val
    let σ := finRotate b.particles
    let q := meshTime (shortProbeCycleSlotIndex hn (c, i)) (if c then reverseTime s else s)
    (∫⁻ p, U.indicator (fun _ ↦ (1 : ℝ≥0∞))
      ((if c then firstOccupationBranch b d.val p else secondOccupationBranch b d.val σ p) s i) *
      ENNReal.ofReal (Real.exp (field * shortCycleOccupationTime b d.val σ D p))
      ∂freePermutationLoopMeasure b d.val σ) =
      ∫⁻ x, freeTorusHeatKernel b.side t 0 0 * ∫⁻ ω,
        U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω q 0) *
          ENNReal.ofReal (Real.exp (field * shortProbePinnedAction b.side t (D.indicator 1) ω))
        ∂freePinnedPathLaw B t (shortProbeDiagonalEndpoints b.side x) := by
  intro B lengths t σ q
  let I := Fin (lengths.length + 1)
  let J := shortProbeCycleSlotIndex hn
  let j₀ := J (c, i)
  let s₀ := if c then reverseTime s else s
  let occ (a : I → ConfigurationPath 1 b.side) := d.val * ∑ j, branchProbeOccupation B D (a j) 0
  let F (a : I → ConfigurationPath 1 b.side) := U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a j₀ s₀ 0) *
    ENNReal.ofReal (Real.exp (field * occ a))
  have hEval : Measurable (fun ω : ConfigurationPath 1 b.side ↦ ω s₀ 0) :=
    (measurable_pi_apply 0).comp (continuous_eval_const s₀).measurable
  have hOcc : Measurable occ := (Finset.measurable_sum _ (fun j _ ↦
    (measurable_branchProbeOccupation B hD 0).comp (measurable_pi_apply j))).const_mul d.val
  have hF : Measurable F := ((measurable_const.indicator hU).comp (hEval.comp (measurable_pi_apply j₀))).mul
    (hOcc.const_mul field).exp.ennreal_ofReal
  have hTransfer := lintegral_freePermutationLoopMeasure_finRotate_cutPinned b d n hn hF
  have hMatch (p : LoopPathSample b) :
      occ (fun j ↦ (fixedTwoCutChronologicalPaths b d 1 σ p).2 (J.symm j)) =
        shortCycleOccupationTime b d.val σ D p := by
    unfold occ shortCycleOccupationTime
    congr 1
    rw [← Equiv.sum_comp J, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Equiv.symm_apply_apply]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro j _
      exact branchProbeOccupation_chronological_slot b d σ D p true j
    · apply Finset.sum_congr rfl
      intro j _
      exact branchProbeOccupation_chronological_slot b d σ D p false j
  have hAction (ω : ConfigurationPath 1 b.side) :
      occ (fun j ↦ openArmChainPiece B lengths.length (openArmChainCut B d lengths ω) j) =
        shortProbePinnedAction b.side t (D.indicator 1) ω := by
    have hBound (z : Torus b.side) : ‖D.indicator (1 : Torus b.side → ℝ) z‖ ≤ 1 := by
      by_cases h : z ∈ D <;> simp [h]
    have hAct : Measurable (D.indicator (1 : Torus b.side → ℝ)) := measurable_const.indicator hD
    have hA := shortProbePinnedAction_eq_equal_cut_sum b.side d n hAct hBound ω
    change _ = shortProbePinnedAction b.side (openArmChainDuration d (List.replicate n d)).val (D.indicator 1) ω
    rw [openArmChainDuration_replicate, hA]
    unfold occ
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards with u
    have hPiece := openArmChainPiece_apply_cut B d lengths ω j u
    rw [show openArmChainPieceTime d lengths j u = meshTime j u from
      openArmChainPieceTime_replicate_eq_meshTime d n j u] at hPiece
    exact congrArg (fun x : Configuration B ↦ D.indicator 1 (x 0)) hPiece
  refine (lintegral_congr (fun p ↦ ?_)).trans (hTransfer.trans ?_)
  · unfold F
    rw [hMatch]
    dsimp only
    have hJ : (shortProbeCycleSlotIndex hn).symm j₀ = (c, i) := J.symm_apply_apply _
    rw [hJ, show (fixedTwoCutChronologicalPaths b d 1 (finRotate b.particles) p).2 (c, i) s₀ 0 = _ from
      fixedTwoCutChronologicalPaths_one_apply b d σ p i s c]
  · apply lintegral_congr
    intro x
    rw [endpointKernel_shortProbeDiagonalEndpoints]
    congr 1
    apply lintegral_congr
    intro ω
    unfold F
    rw [hAction]
    have hPiece := openArmChainPiece_apply_cut B d lengths ω j₀ s₀
    rw [show openArmChainPieceTime d lengths j₀ s₀ = q from
      openArmChainPieceTime_replicate_eq_meshTime d n j₀ s₀] at hPiece
    exact congrArg (fun z : Configuration B ↦
      U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z 0) *
        ENNReal.ofReal (Real.exp (field * shortProbePinnedAction b.side t (D.indicator 1) ω))) hPiece

end
end BoseEinstein
