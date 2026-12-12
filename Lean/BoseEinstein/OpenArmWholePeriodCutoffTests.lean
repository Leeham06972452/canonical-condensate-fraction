import BoseEinstein.OpenArmWholePeriodCutoffGraph
import BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw

/-! # The actual whole-period tests justify the interaction cutoff -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal BigOperators Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)

theorem freezeMutualDeficit_eq_zero_of_isDiag (v : Interaction) (e : s.MutualEdge F) (he : e.IsDiag)
    (u : e.toFinset → s.FreezeArm) : s.freezeMutualDeficit F v e u = 0 := by
  unfold freezeMutualDeficit freezeMutualTimes openArmCanonicalPairDeficit
  dsimp only
  rw [openArmAggregateComparisonTimes_pairWeight_eq_prod,
    s.freezeMutualComparisons_eq_empty_of_isDiag F e he, Finset.prod_empty, sub_self]

/-- Omitted pairs have zero deficit for the physically confined lifts
whose observed anchors satisfy the original count cap. -/
theorem freezeMutualDeficit_eq_zero_of_not_mem_cutoff (v : Interaction) (r : ℝ) (cap : ℕ)
    (hRange : confinementRange v ≤ r) (z : s.ExposedArray) (u : RemainingArm F → s.FreezeArm)
    (hAnchor : ∀ j, openArmPhysicalAnchor b.side (u j) = s.observedFreezeAnchor F z j)
    (hConf : ∀ j, (u j).2.2.2 ∈ openArmConfined s.armDuration.val (u j).2.1 (u j).2.2.1 (10 * r))
    (hCap : ∀ j, (s.freezeAnchorNeighbors F r z j).card ≤ cap)
    (e : s.MutualEdge F) (he : e ∉ s.freezeCutoffEdges F r cap z) :
    s.freezeMutualDeficit F v e (fun j ↦ u j.val) = 0 := by
  by_cases hDiag : e.IsDiag
  · exact s.freezeMutualDeficit_eq_zero_of_isDiag F v e hDiag _
  · have hDist : 21 * r < torusDistance b.side (s.observedFreezeAnchor F z e.out.1)
        (s.observedFreezeAnchor F z e.out.2) :=
      lt_of_not_ge fun d ↦ he ((s.mem_freezeCutoffEdges F r cap z e).mpr ⟨hDiag, d, hCap _, hCap _⟩)
    have h (j : RemainingArm F) : openArmPinnedSamplePath b.side s.armDuration.val (u j).2 ∈
        deletionArmConfined b.side (s.observedFreezeAnchor F z j) (10 * r) := by
      intro q
      rw [openArmPinnedSamplePath_apply, ← hAnchor j]
      exact torusDistance_projected_leg_le_of_confined b.side (hConf j) q
    exact openArmCanonicalPairDeficit_eq_zero_of_anchorDistance b.side v (s.freezeMutualTimes F e)
      ((s.freezeMutualTimes_phase_ae_overlap_zero F e).mono (fun _ hp ↦ ⟨0, hp⟩)) _ _ _
      (h e.out.1) (h e.out.2) (by linarith only [hDist, hRange])

theorem physicalFreezeMutualDensity_eq_cutoff_product (v : Interaction) (r : ℝ) (cap : ℕ)
    (hRange : confinementRange v ≤ r) (z : s.PhysicalFreezeBranchRecord F) (u : RemainingArm F → s.FreezeArm)
    (hAnchor : ∀ j, openArmPhysicalAnchor b.side (u j) = s.observedFreezeAnchor F z.1.1 j)
    (hConf : ∀ j, (u j).2.2.2 ∈ openArmConfined s.armDuration.val (u j).2.1 (u j).2.2.1 (10 * r))
    (hCap : ∀ j, (s.freezeAnchorNeighbors F r z.1.1 j).card ≤ cap) :
    s.physicalFreezeMutualDensity F v (z, u) = ∏ e ∈ s.freezeCutoffEdges F r cap z.1.1,
      ENNReal.ofReal (1 - s.freezeMutualDeficit F v e (fun j ↦ u j.val)) := by
  unfold physicalFreezeMutualDensity
  rw [s.freezePairDensity_eq_complements]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro e _ he
  rw [s.freezeMutualDeficit_eq_zero_of_not_mem_cutoff F v r cap hRange z.1.1 u hAnchor hConf hCap e he,
    sub_zero, ENNReal.ofReal_one]

theorem liftedFreezeArmKernel_anchor_ae (z : s.LiftedExterior) (j : RemainingArm F) :
    ∀ᵐ a ∂s.liftedFreezeArmKernel j.val z,
      a.1 = s.freezeArmIndex j.val ∧ openArmPhysicalAnchor b.side a = s.observedFreezeAnchor F z.1 j := by
  change ∀ᵐ a ∂s.freezeArmKernel j.val (s.projectLiftedExterior z), _
  exact (s.freezeArmKernel_pins_ae j.val (s.projectLiftedExterior z)).mono (fun _ ha ↦ ⟨ha.1, ha.2.1⟩)

variable [Fintype s.Exterior]

/-- The surviving `ArmPass` test supplies confinement and exactly the
50r observed anchor cap used to define the graph. -/
theorem confinement_and_cap_of_physicalAllowed (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
    (z : s.PhysicalFreezeBranchRecord F) (j : RemainingArm F) (a : s.FreezeArm)
    (hAnchor : openArmPhysicalAnchor b.side a = s.observedFreezeAnchor F z.1.1 j)
    (hAllowed : a ∈ (s.physicalFreezeGeometry r reg clearance cap visitors fill).allowedArms
      Finset.univ F s.physicalFreezeEnds fill z j) :
    a.2.2.2 ∈ openArmConfined s.armDuration.val a.2.1 a.2.2.1 (10 * r) ∧
      (s.freezeAnchorNeighbors F r z.1.1 j).card ≤ cap := by
  classical
  let G := s.physicalFreezeGeometry r reg clearance cap visitors fill
  let D := splitArmRecord F (s.physicalFreezeEnds z.1) z.2 (fun _ ↦ fill)
  let C := G.recordedContext z.1 F (s.physicalFreezeEnds z.1) fill z.2
  let q := (a, s.physicalFreezeEnds z.1 j.val.1 j.val.2)
  have hPass : ¬ C.initialArmBad q := (hAllowed (Finset.mem_univ _)).1
  have hConf : ¬ C.armUnconfined a := fun h ↦ hPass (Or.inr (Or.inl h))
  have hCount : ¬ C.anchorCap < (C.originalAnchors.filter (C.anchorNeighbor a)).card :=
    fun h ↦ hPass (Or.inr (Or.inr (Or.inr (Or.inl h))))
  refine ⟨not_not.mp hConf, ?_⟩
  refine (Finset.card_le_card_of_injOn s.physicalFreezeAnchor (t := C.originalAnchors.filter (C.anchorNeighbor a))
    ?_ (fun _ _ _ _ h ↦ s.physicalFreezeAnchor_injective h)).trans (Nat.le_of_not_gt hCount)
  intro j' hj'
  have hDist : torusDistance b.side (s.observedFreezeAnchor F z.1.1 j) ((s.freezePins j' z.1.1).1 0) ≤ 50 * r :=
    (Finset.mem_filter.mp hj').2
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩
  · change s.physicalFreezeVertexPhase (s.physicalFreezeAnchor a.1) =
      s.physicalFreezeVertexPhase (s.physicalFreezeAnchor j') ∧
        torusDistance b.side (openArmPhysicalAnchor b.side a)
          (s.physicalFreezeVertex (z.1, D) (s.physicalFreezeAnchor j')) ≤ 50 * r
    rw [s.physicalFreezeAnchor_phase, s.physicalFreezeAnchor_phase, s.physicalFreezeVertex_anchor, hAnchor]
    exact ⟨rfl, hDist⟩

end
end BoseEinstein.OpenArmWholePeriodStitch
