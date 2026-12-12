import BoseEinstein.SparseProbeWarmBathEvenMesh
import BoseEinstein.SparseProbeWarmOrientedBathBudget

/-! Direct arm bins in the phase and direction of the unchanged bath. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece sparseWarmPieceSlot sparseWarmDirectNoise sparseWholePeriodDirectArms_apply
  from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The actual arm bin path in the old bath's chronological direction. -/
def sparseWholePeriodDirectBathBinPath [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y : Fin 2 → Point)
    (h : SparseWarmPiece s) {m : ℕ} (j : Fin m) (β : Bridge.Noise) : ConfigurationPath 1 b.side :=
  let a := sparseRootArmIndex s root h.1
  let phase := (sparseWarmPieceSlot s root h).1
  let j' := if phase then j.rev else j
  let path := (openArmPinnedSamplePath b.side s.armDuration.val
    (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z a.2), y h.1, β)).comp
    (sparseProbeBridgeBinTime (s.sparseWholePeriodAnchorBinStart a h.2 j')
      (s.sparseWholePeriodAnchorBinEnd a h.2 j') (s.sparseWholePeriodAnchorBin_le a h.2 j'))
  if a.2 = phase then reverseConfigurationPath 1 b.side path else path

theorem measurable_sparseWholePeriodDirectBathBinPath [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y : Fin 2 → Point)
    (h : SparseWarmPiece s) {m : ℕ} (j : Fin m) :
    Measurable (s.sparseWholePeriodDirectBathBinPath root z y h j) := by
  let a := sparseRootArmIndex s root h.1
  let phase := (sparseWarmPieceSlot s root h).1
  let j' := if phase then j.rev else j
  let t := sparseProbeBridgeBinTime (s.sparseWholePeriodAnchorBinStart a h.2 j')
    (s.sparseWholePeriodAnchorBinEnd a h.2 j') (s.sparseWholePeriodAnchorBin_le a h.2 j')
  let P (β : Bridge.Noise) := openArmPinnedSamplePath b.side s.armDuration.val
    (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z a.2), y h.1, β)
  let Q (p : ConfigurationPath 1 b.side) := p.comp t
  have hP : Measurable P := (measurable_openArmPinnedSamplePath b.side s.armDuration.val).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hQ : Continuous Q := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp (continuous_fst.prodMk (t.continuous.comp continuous_snd))
  change Measurable (fun β ↦ if a.2 = phase then reverseConfigurationPath 1 b.side (Q (P β)) else Q (P β))
  by_cases hEq : a.2 = phase
  · simp only [hEq, ite_true]
    exact (reverseConfigurationPath_continuous 1 b.side).measurable.comp (hQ.measurable.comp hP)
  · simp only [hEq, ite_false]
    exact hQ.measurable.comp hP

/-- The aligned direct bin is exactly the reconstructed new trajectory
at each normalized time of the unchanged old bath bin. -/
theorem sparseWholePeriodDirectSampleBathBin_read [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) (x : Torus b.side)
    (y : Fin 2 → Point) (β : Bridge.Noise × Bridge.Noise)
    (h : SparseWarmPiece s) {m : ℕ} (j : Fin m) (q : Time) :
    let phase := (sparseWarmPieceSlot s root h).1
    (s.reconstruct (s.sparseWholePeriodDirectSample root z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β))).2
      (sparseWarmPieceSlot s root h)
      (sparseProbeWarmBathChronologicalTime phase (sparseProbeBridgeBinTime
        (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
        (sparseProbePhaseMeshTime_le j) q)) 0 =
      s.sparseWholePeriodDirectBathBinPath root z y h j (sparseWarmDirectNoise β h.1) q 0 := by
  intro phase
  let a := sparseRootArmIndex s root h.1
  let t := sparseProbeWarmBathChronologicalTime phase (sparseProbeBridgeBinTime
    (sparseProbePhaseMeshTime m j.castSucc) (sparseProbePhaseMeshTime m j.succ)
    (sparseProbePhaseMeshTime_le j) q)
  change (s.reconstruct (s.sparseWholePeriodDirectSample root z ξ (fun _ ↦ y 0) (fun _ ↦ y 1) (x, β))).2
    (s.edgeIndex (.inl (a, h.2))) t 0 = _
  rw [s.sparseWholePeriod_reconstruct_armPiece]
  change s.sparseWholePeriodDirectArms root z (y 0) (y 1) β a
    (openArmChainPieceTime s.halfTime s.lengths h.2 t) 0 = _
  rw [sparseWholePeriodDirectArms_apply s root z y β h.1, s.sparseWholePeriod_directArm_piece]
  have hRead := s.sparseWholePeriodAnchorBin_alignedBathTime a h.2 phase j q
  change s.sparseWholePeriodAnchorPieceTime a h.2 t = _ at hRead
  rw [hRead]
  unfold sparseWholePeriodDirectBathBinPath
  dsimp only
  by_cases hEq : a.2 = phase
  · simp only [a, phase] at hEq
    simp only [a, phase, hEq, ite_true, reverseConfigurationPath_apply, ContinuousMap.comp_apply]
  · simp only [a, phase] at hEq
    simp only [a, phase, hEq, ite_false, ContinuousMap.comp_apply]

end
end BoseEinstein.OpenArmWholePeriodStitch
