import BoseEinstein.SparseProbeWarmDirectBathChart

/-! Joint measurability for a warm bin whose retained old anchor and
uniform new root vary together. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece sparseWarmPieceSlot from BoseEinstein.SparseProbeWarmSelfContactUnion
open private staticProbeCenteredDisplacement from BoseEinstein.StaticProbeRootCenteredGeometry

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

theorem measurable_sparseWholePeriodAnchor (root : s.Active) (d : Bool) :
    Measurable (fun z : s.RootRemovedExposed root → Torus b.side ↦ s.sparseWholePeriodAnchor root z d) :=
  (measurable_pi_apply 0).comp ((s.measurable_freezePins (root, d)).fst.comp
    ((s.measurable_sparseRootInsert root).comp (measurable_const.prodMk measurable_id)))

theorem measurable_sparseWholePeriodCenteredEnd_joint [Subsingleton s.Active] (root : s.Active) (d : Fin 2) :
    Measurable (fun p : (s.RootRemovedExposed root → Torus b.side) × Torus b.side ↦
      s.sparseWholePeriodCenteredEnd root p.1 d p.2) := by
  let a := sparseRootArmIndex s root d
  let y (p : (s.RootRemovedExposed root → Torus b.side) × Torus b.side) := s.sparseWholePeriodAnchor root p.1 a.2
  have hy : Measurable y := (s.measurable_sparseWholePeriodAnchor root a.2).comp measurable_fst
  apply ((measurePreserving_localTorusPositionLift b.side).measurable.comp hy).add
  apply Measurable.of_eval
  intro j
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc b.side.val (-b.side.val / 2)).measurable.comp
    (((measurable_pi_apply j).comp measurable_snd).sub ((measurable_pi_apply j).comp hy)))

set_option maxHeartbeats 1500000 in
/-- The actual proposal bin depends measurably on the old fixed pins,
the new root, and the new independent noise. -/
theorem measurable_sparseWholePeriodDirectBathBinPath_centered_joint [Subsingleton s.Active] (root : s.Active)
    (h : SparseWarmPiece s) {m : ℕ} (j : Fin m) :
    Measurable (fun p : (s.RootRemovedExposed root → Torus b.side) × Torus b.side × Bridge.Noise ↦
      s.sparseWholePeriodDirectBathBinPath root p.1 (fun d ↦ s.sparseWholePeriodCenteredEnd root p.1 d p.2.1)
        h j p.2.2) := by
  let a := sparseRootArmIndex s root h.1
  let phase := (sparseWarmPieceSlot s root h).1
  let j' := if phase then j.rev else j
  let t := sparseProbeBridgeBinTime (s.sparseWholePeriodAnchorBinStart a h.2 j')
    (s.sparseWholePeriodAnchorBinEnd a h.2 j') (s.sparseWholePeriodAnchorBin_le a h.2 j')
  let Ω := (s.RootRemovedExposed root → Torus b.side) × Torus b.side × Bridge.Noise
  let F (p : Ω) := openArmPinnedSamplePath b.side s.armDuration.val
    (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root p.1 a.2),
      s.sparseWholePeriodCenteredEnd root p.1 h.1 p.2.1, p.2.2)
  have hU : Measurable (fun p : Ω ↦ localTorusPositionLift b.side (s.sparseWholePeriodAnchor root p.1 a.2)) :=
    (measurePreserving_localTorusPositionLift b.side).measurable.comp
      ((s.measurable_sparseWholePeriodAnchor root a.2).comp measurable_fst)
  let G (p : Ω) : (s.RootRemovedExposed root → Torus b.side) × Torus b.side := (p.1, p.2.1)
  have hG : Measurable G := measurable_fst.prodMk measurable_snd.fst
  have hV : Measurable (fun p : Ω ↦ s.sparseWholePeriodCenteredEnd root p.1 h.1 p.2.1) := by
    change Measurable ((fun p : (s.RootRemovedExposed root → Torus b.side) × Torus b.side ↦
      s.sparseWholePeriodCenteredEnd root p.1 h.1 p.2) ∘ G)
    exact (s.measurable_sparseWholePeriodCenteredEnd_joint root h.1).comp hG
  have hF : Measurable F := (measurable_openArmPinnedSamplePath b.side s.armDuration.val).comp
    (hU.prodMk (hV.prodMk measurable_snd.snd))
  let Q (p : ConfigurationPath 1 b.side) := p.comp t
  have hQ : Continuous Q := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp (continuous_fst.prodMk (t.continuous.comp continuous_snd))
  change Measurable (fun p ↦ if a.2 = phase then reverseConfigurationPath 1 b.side (Q (F p)) else Q (F p))
  by_cases hEq : a.2 = phase
  · simp only [hEq, ite_true]
    exact (reverseConfigurationPath_continuous 1 b.side).measurable.comp (hQ.measurable.comp hF)
  · simp only [hEq, ite_false]
    exact hQ.measurable.comp hF

end
end BoseEinstein.OpenArmWholePeriodStitch
