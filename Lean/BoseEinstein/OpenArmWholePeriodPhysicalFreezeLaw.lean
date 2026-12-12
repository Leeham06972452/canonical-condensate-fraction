import BoseEinstein.OpenArmWholePeriodPhysicalFreezeGeometry

/-! # Canonical whole-period freezing branches and their physical record -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open private measurable_freezeRecordDensity measurable_freezePairDensity
  measurable_freezeIndividualDensity freezeIndividualDensity_le_one
  from BoseEinstein.OpenArmWholePeriodFreezeSlices
open scoped ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The mark in the fully lifted sample is the same exposed vertex on both sides. -/
def physicalFreezeEnds (z : s.LiftedExterior) : s.Active → Fin 2 → Torus b.side :=
  s.freezeMarkPosition (s.projectLiftedExterior z)

theorem measurable_physicalFreezeEnds : Measurable s.physicalFreezeEnds :=
  s.measurable_freezeMarkPosition.comp s.measurable_projectLiftedExterior

theorem physicalFreezeEnds_shared (z : s.LiftedExterior) (i : s.Active) :
    s.physicalFreezeEnds z i 0 = s.physicalFreezeEnds z i 1 :=
  s.freezeMarkPosition_shared (s.projectLiftedExterior z) i

def physicalFreezeRecord (p : s.LiftedFreezeSample) : s.PhysicalFreezeRecords :=
  fun i side ↦ (p.2 (i, side), s.physicalFreezeEnds p.1 i side)

theorem measurable_physicalFreezeRecord : Measurable s.physicalFreezeRecord := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun side ↦ ?_
  exact ((measurable_pi_apply (i, side)).comp measurable_snd).prodMk
    ((measurable_pi_apply side).comp
      ((measurable_pi_apply i).comp (s.measurable_physicalFreezeEnds.comp measurable_fst)))

abbrev PhysicalFreezeBranchRecord (F : Finset s.Active) :=
  s.LiftedExterior × (FrozenArm F → s.FreezeArm)

abbrev PhysicalFreezeBranchSample (F : Finset s.Active) :=
  s.PhysicalFreezeBranchRecord F × (RemainingArm F → s.FreezeArm)

private def dropExteriorLifts (F : Finset s.Active) (z : s.PhysicalFreezeBranchRecord F) :
    s.FreezeExterior × (FrozenArm F → s.FreezeArm) :=
  (s.projectLiftedExterior z.1, z.2)

private theorem measurable_dropExteriorLifts (F : Finset s.Active) :
    Measurable (s.dropExteriorLifts F) :=
  (s.measurable_projectLiftedExterior.comp measurable_fst).prodMk measurable_snd

def physicalFreezeRecordDensity (F : Finset s.Active) (v : Interaction) (fill : s.FreezeArm)
    (z : s.PhysicalFreezeBranchRecord F) : ℝ≥0∞ :=
  s.freezeRecordDensity F v fill (s.dropExteriorLifts F z)

def physicalFreezeUnaryDensity (F : Finset s.Active) (v : Interaction) (j : RemainingArm F)
    (p : s.PhysicalFreezeBranchRecord F × s.FreezeArm) : ℝ≥0∞ :=
  s.freezeIndividualDensity F v j (s.dropExteriorLifts F p.1, p.2)

def physicalFreezeMutualDensity (F : Finset s.Active) (v : Interaction)
    (p : s.PhysicalFreezeBranchSample F) : ℝ≥0∞ :=
  s.freezePairDensity F v (s.dropExteriorLifts F p.1, p.2)

theorem measurable_physicalFreezeRecordDensity (F : Finset s.Active) (v : Interaction)
    (fill : s.FreezeArm) : Measurable (s.physicalFreezeRecordDensity F v fill) :=
  (measurable_freezeRecordDensity s F v fill).comp (s.measurable_dropExteriorLifts F)

theorem measurable_physicalFreezeUnaryDensity (F : Finset s.Active) (v : Interaction)
    (j : RemainingArm F) : Measurable (s.physicalFreezeUnaryDensity F v j) :=
  (measurable_freezeIndividualDensity s F v j).comp
    (((s.measurable_dropExteriorLifts F).comp measurable_fst).prodMk measurable_snd)

theorem physicalFreezeUnaryDensity_le_one (F : Finset s.Active) (v : Interaction)
    (j : RemainingArm F) (p : s.PhysicalFreezeBranchRecord F × s.FreezeArm) :
    s.physicalFreezeUnaryDensity F v j p ≤ 1 :=
  freezeIndividualDensity_le_one s F v j _

theorem measurable_physicalFreezeMutualDensity (F : Finset s.Active) (v : Interaction) :
    Measurable (s.physicalFreezeMutualDensity F v) :=
  (measurable_freezePairDensity s F v).comp
    (((s.measurable_dropExteriorLifts F).comp measurable_fst).prodMk measurable_snd)

theorem liftedFreezeWeight_eq_branchFactors (F : Finset s.Active) (v : Interaction)
    (fill : s.FreezeArm) (p : s.LiftedFreezeSample) :
    let q := exposeFrozenArmArray F p
    s.liftedFreezeWeight v p =
      (∏ j, s.physicalFreezeUnaryDensity F v j (q.1, q.2 j)) *
        (s.physicalFreezeRecordDensity F v fill q.1 * s.physicalFreezeMutualDensity F v q) :=
  s.freezeWeight_eq_factors F v fill (s.projectLiftedFreezeSample p)

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]

/-- The reference law with the canonical pinned heat and interaction weight. -/
def fullyLiftedFreezeMeasure (v : Interaction) : Measure s.LiftedFreezeSample :=
  (s.liftedExteriorMeasure ⊗ₘ openArmProductKernel s.liftedFreezeArmKernel).withDensity
    (s.liftedFreezeWeight v)

/-- The round-stabilized frozen labels of the actual eligible arms. -/
def physicalFreezeTerminal (r u clearance : ℝ) (anchorCap visitorCap : ℕ) (fill : s.FreezeArm) :
    s.LiftedFreezeSample → Finset s.Active :=
  (s.physicalFreezeGeometry r u clearance anchorCap visitorCap fill).terminalSet
    Finset.univ s.physicalFreezeEnds

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem physicalFreezeTerminal_eq_context (r u clearance : ℝ) (anchorCap visitorCap : ℕ)
    (fill : s.FreezeArm) (p : s.LiftedFreezeSample) :
    s.physicalFreezeTerminal r u clearance anchorCap visitorCap fill p =
      ((s.physicalFreezeSampledLayout r u clearance anchorCap visitorCap).context
        (p.1, s.physicalFreezeRecord p)).rules.final Finset.univ (s.physicalFreezeRecord p) :=
  (s.physicalFreezeGeometry r u clearance anchorCap visitorCap fill).final_eq_context
    p.1 Finset.univ (s.physicalFreezeRecord p)

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem physicalFreezeTerminal_fill_eq (r u clearance : ℝ) (anchorCap visitorCap : ℕ)
    (fill fill' : s.FreezeArm) :
    s.physicalFreezeTerminal r u clearance anchorCap visitorCap fill =
      s.physicalFreezeTerminal r u clearance anchorCap visitorCap fill' := by
  funext p
  rw [s.physicalFreezeTerminal_eq_context, s.physicalFreezeTerminal_eq_context]

/-- On a fixed terminal branch, the actual frozen record carries its
canonical weight. The surviving arms are sampled in their individual tests
and weighted by their residual mutual interactions. -/
def physicalFreezeBranchLaw (v : Interaction) (r u clearance : ℝ) (anchorCap visitorCap : ℕ)
    (F : Finset s.Active) (fill : s.FreezeArm) : Measure (s.PhysicalFreezeBranchSample F) :=
  let G := s.physicalFreezeGeometry r u clearance anchorCap visitorCap fill
  let record := s.liftedExteriorMeasure ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦
    s.liftedFreezeArmKernel j.val)
  let live := (openArmProductKernel (fun j : RemainingArm F ↦ s.liftedFreezeArmKernel j.val)).comap
    Prod.fst measurable_fst
  let survivor := live.withDensity (fun z y ↦
    (univ.pi (G.allowedArms Finset.univ F s.physicalFreezeEnds fill z)).indicator
      (fun a ↦ ∏ j, s.physicalFreezeUnaryDensity F v j (z, a j)) y)
  (((record.restrict (G.validRecords Finset.univ F s.physicalFreezeEnds fill)).withDensity
    (s.physicalFreezeRecordDensity F v fill)) ⊗ₘ survivor).withDensity (s.physicalFreezeMutualDensity F v)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 700000 in
theorem map_restrict_physicalFreezeBranchLaw (v : Interaction) (r u clearance : ℝ)
    (anchorCap visitorCap : ℕ) (F : Finset s.Active) (fill : s.FreezeArm) :
    (((s.fullyLiftedFreezeMeasure v).restrict
      {p | s.physicalFreezeTerminal r u clearance anchorCap visitorCap fill p = F}).map
        (exposeFrozenArmArray F)) = s.physicalFreezeBranchLaw v r u clearance anchorCap visitorCap F fill := by
  let G := s.physicalFreezeGeometry r u clearance anchorCap visitorCap fill
  exact G.map_weighted_restrict_terminalSet_eq (Finset.subset_univ F)
    s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
    s.liftedExteriorMeasure s.liftedFreezeArmKernel
    (s.physicalFreezeUnaryDensity F v) (s.measurable_physicalFreezeUnaryDensity F v)
    (s.physicalFreezeUnaryDensity_le_one F v)
    (s.measurable_physicalFreezeRecordDensity F v fill) (s.measurable_physicalFreezeMutualDensity F v)
    (fun p _ ↦ s.liftedFreezeWeight_eq_branchFactors F v fill p)

theorem physicalFreezeBranchLaw_fill_eq (v : Interaction) (r u clearance : ℝ)
    (anchorCap visitorCap : ℕ) (F : Finset s.Active) (fill fill' : s.FreezeArm) :
    s.physicalFreezeBranchLaw v r u clearance anchorCap visitorCap F fill =
      s.physicalFreezeBranchLaw v r u clearance anchorCap visitorCap F fill' := by
  rw [← s.map_restrict_physicalFreezeBranchLaw, ← s.map_restrict_physicalFreezeBranchLaw,
    s.physicalFreezeTerminal_fill_eq r u clearance anchorCap visitorCap fill fill']

/-- Retain the terminal set and both parts of the actual fully lifted record. -/
def observePhysicalFreeze (r u clearance : ℝ) (anchorCap visitorCap : ℕ) (fill : s.FreezeArm) :
    s.LiftedFreezeSample → FreezeOutcome s.LiftedExterior s.FreezeArm (Finset.univ : Finset s.Active) :=
  (s.physicalFreezeGeometry r u clearance anchorCap visitorCap fill).observe Finset.univ s.physicalFreezeEnds

theorem map_observePhysicalFreeze_eq_sum (v : Interaction) (r u clearance : ℝ)
    (anchorCap visitorCap : ℕ) (fill : s.FreezeArm) :
    (s.fullyLiftedFreezeMeasure v).map (s.observePhysicalFreeze r u clearance anchorCap visitorCap fill) =
      ∑ F : (Finset.univ : Finset s.Active).powerset,
        (s.physicalFreezeBranchLaw v r u clearance anchorCap visitorCap F.val fill).map
          (tagFreezeOutcome Finset.univ F) := by
  let G := s.physicalFreezeGeometry r u clearance anchorCap visitorCap fill
  exact G.map_observe_eq_sum Finset.univ s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
    (s.fullyLiftedFreezeMeasure v) (fun F ↦ s.physicalFreezeBranchLaw v r u clearance anchorCap visitorCap F.val fill)
    (fun F ↦ s.map_restrict_physicalFreezeBranchLaw v r u clearance anchorCap visitorCap F.val fill)

end
end BoseEinstein.OpenArmWholePeriodStitch
