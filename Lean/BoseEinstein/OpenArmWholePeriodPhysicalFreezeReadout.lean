import BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw

/-! # Reading the canonical trajectory from its physical freezing records -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.Bridge (leg)

noncomputable section

/-- The strict joints in a cut are the right endpoints of the preceding
elementary leg. -/
theorem openArmNumberedChain_joint_cut (b : Box) (last : {t : ℝ // 0 < t})
    (lengths : List {t : ℝ // 0 < t}) (ω : ConfigurationPath b.particles b.side)
    (j : Fin lengths.length) :
    (openArmNumberedChain b lengths.length (openArmChainCut b last lengths ω)).1 j =
      ω (openArmChainPieceTime last lengths j.castSucc 1) := by
  induction lengths generalizing ω with
  | nil => exact Fin.elim0 j
  | cons first tail ih =>
      let u := subperiodCutTime first.val (openArmChainDuration last tail).val
        first.property (openArmChainDuration last tail).property
      let q := openArmChainCut b last (first :: tail) ω
      let a := (openArmChainFlatten b tail.length q.2.2).1
      let E := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (tail.length + 1) ↦ Configuration b) 0
      have hE := E.apply_symm_apply (q.1, openArmJointCoordinates b tail.length a)
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · have h := congrArg Prod.fst hE
        change (E.symm (ω u, openArmJointCoordinates b tail.length a)) 0 = ω u at h
        change (E.symm (ω u, openArmJointCoordinates b tail.length a)) 0 = ω (prefixTime u 1)
        rwa [prefixTime_one]
      · have h := congrArg (fun y ↦ y.2 j) hE
        change E.symm (q.1, openArmJointCoordinates b tail.length a) ((0 : Fin (tail.length + 1)).succAbove j) =
          openArmJointCoordinates b tail.length a j at h
        have hCast : (Fin.succ j).castSucc = (Fin.castSucc j).succ := rfl
        rw [hCast]
        change E.symm (ω u, openArmJointCoordinates b tail.length a) j.succ =
          ω (suffixTime u (openArmChainPieceTime last tail j.castSucc 1))
        rw [Fin.succAbove_zero] at h
        exact h.trans (ih (ω.comp (suffixTime u)) j)

namespace OpenArmWholePeriodStitch

open OpenArmFreezeContext
open private freezeHalfPiece reconstruct_freeze_slot from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private physicalLift from BoseEinstein.OpenArmWholePeriodPhysicalFreezeGeometry
open private armStart armEnd armVertex armOffset from BoseEinstein.OpenArmWholePeriodStitchFibres

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

def reconstructPhysicalFreeze (p : s.LiftedFreezeSample) :
    LabelledEndpoints b × WholePeriodPathArray b :=
  s.reconstruct (s.projectFreezeSample (s.projectLiftedFreezeSample p))

theorem measurable_reconstructPhysicalFreeze : Measurable s.reconstructPhysicalFreeze :=
  s.measurable_reconstruct.comp (s.measurable_projectFreezeSample.comp s.measurable_projectLiftedFreezeSample)

theorem physicalFreezeMark_index (i : s.Active) (side : Fin 2) :
    s.physicalFreezeVertexIndex (s.physicalFreezeMark i side) = (true, i.val) := by
  let a := s.freezeArmIndex (i, side)
  have hi : a.1 = i := rfl
  cases ha : a.2
  · change (if a.2 then armEnd s a else armStart s a).val = _
    simp [ha, armStart, armVertex, armOffset, hi]
  · change (if a.2 then armEnd s a else armStart s a).val = _
    simp [ha, armEnd, armVertex, armOffset, hi]

theorem physicalFreezeMark_vertex (p : s.LiftedFreezeSample) (i : s.Active) (side : Fin 2) :
    s.physicalFreezeVertex (p.1, s.physicalFreezeRecord p) (s.physicalFreezeMark i side) =
      s.physicalFreezeEnds p.1 i side := by
  let a := s.freezeArmIndex (i, side)
  change p.1.1 (if a.2 then armEnd s a else armStart s a) = (s.freezePins a p.1.1).2 0
  cases ha : a.2 <;> simp [freezePins, armEndpoints, ha]

def physicalFreezeAnchorPosition (z : s.LiftedExterior) (a : s.Arm) : Torus b.side :=
  z.1 (if a.2 then armStart s a else armEnd s a)

theorem physicalFreezeAnchor_vertex (p : s.LiftedFreezeSample) (a : s.Arm) :
    s.physicalFreezeVertex (p.1, s.physicalFreezeRecord p) (s.physicalFreezeAnchor a) =
      s.physicalFreezeAnchorPosition p.1 a := rfl

private theorem physicalFreezeAnchorPosition_eq_pin (z : s.LiftedExterior) (a : s.Arm) :
    s.physicalFreezeAnchorPosition z a = (s.freezePins a z.1).1 0 := by
  cases ha : a.2 <;> simp [physicalFreezeAnchorPosition, freezePins, armEndpoints, ha]

/-- A sampled tagged lift has the label and projected pins used by the
physical rule at its own site. -/
def PhysicalFreezeArmFits (j : s.Active × Fin 2) (p : s.LiftedExterior × s.FreezeArm) : Prop :=
  p.2.1 = s.freezeArmIndex j ∧
    openArmPhysicalAnchor b.side p.2 = s.physicalFreezeAnchorPosition p.1 (s.freezeArmIndex j) ∧
    localTorusPositionProject b.side p.2.2.2.1 = s.physicalFreezeEnds p.1 j.1 j.2

private theorem measurableSet_physicalFreezeArmFits [DiscreteMeasurableSpace s.Arm] (j : s.Active × Fin 2) :
    MeasurableSet {p | s.PhysicalFreezeArmFits j p} := by
  let a := s.freezeArmIndex j
  have hAnchor : Measurable (fun p : s.LiftedExterior × s.FreezeArm ↦ openArmPhysicalAnchor b.side p.2) :=
    (continuous_localTorusPositionProject b.side).measurable.comp measurable_snd.snd.fst
  have hStart : Measurable (fun p : s.LiftedExterior × s.FreezeArm ↦ s.physicalFreezeAnchorPosition p.1 a) :=
    (measurable_pi_apply _).comp measurable_fst.fst
  have hTerminal : Measurable (fun p : s.LiftedExterior × s.FreezeArm ↦
      localTorusPositionProject b.side p.2.2.2.1) :=
    (continuous_localTorusPositionProject b.side).measurable.comp measurable_snd.snd.snd.fst
  have hEnd : Measurable (fun p : s.LiftedExterior × s.FreezeArm ↦ s.physicalFreezeEnds p.1 j.1 j.2) :=
    (measurable_pi_apply j.2).comp
      ((measurable_pi_apply j.1).comp (s.measurable_physicalFreezeEnds.comp measurable_fst))
  exact (measurable_snd.fst (measurableSet_singleton a)).inter
    ((measurableSet_eq_fun hAnchor hStart).inter (measurableSet_eq_fun hTerminal hEnd))

theorem liftedFreezeArmKernel_fits_ae (j : s.Active × Fin 2) (z : s.LiftedExterior) :
    ∀ᵐ a ∂s.liftedFreezeArmKernel j z, s.PhysicalFreezeArmFits j (z, a) := by
  rw [liftedFreezeArmKernel, ProbabilityTheory.Kernel.comap_apply]
  exact (s.freezeArmKernel_pins_ae j (s.projectLiftedExterior z)).mono fun a h ↦
    ⟨h.1, h.2.1.trans (s.physicalFreezeAnchorPosition_eq_pin z _).symm, h.2.2⟩

/-- The positions used in freezing agree with the canonical phase and
particle-label endpoint coordinates for every vertex. -/
theorem physicalFreezeVertex_eq_reconstruct (p : s.LiftedFreezeSample)
    (v : s.PhysicalFreezeVertex) :
    s.physicalFreezeVertex (p.1, s.physicalFreezeRecord p) v =
      wholePeriodVertexPosition b s.first (s.reconstructPhysicalFreeze p).1
        (s.physicalFreezeVertexIndex v) := by
  let q := s.projectFreezeSample (s.projectLiftedFreezeSample p)
  let y : s.JointArray := fun a ↦ (s.cutArm (q.2.2 a)).1
  have h : s.vertexRecords (s.reconstructPhysicalFreeze p).1 = (y, p.1.1) :=
    s.vertexRecords.apply_symm_apply _
  rcases v with ⟨a, j⟩ | e
  · have hv := s.vertexRecords_joint (s.reconstructPhysicalFreeze p).1 a j
    rw [h] at hv
    exact hv
  · have hv := s.vertexRecords_exposed (s.reconstructPhysicalFreeze p).1 e
    rw [h] at hv
    exact hv

/-- An internal cut vertex is the projection of its own lifted
chronological preceding piece at its right endpoint. -/
theorem physicalFreezeJoint_eq_projectedLift (p : s.LiftedFreezeSample)
    (a : s.Arm) (j : Fin s.lengths.length) :
    s.physicalFreezeVertex (p.1, s.physicalFreezeRecord p) (.inl (a, j)) =
      localTorusPositionProject b.side
        (s.physicalFreezePath (p.1, s.physicalFreezeRecord p) (.inl (a, j.castSucc)) 1) := by
  let z := p.2 (s.freezeArmIndex.symm a)
  have h := openArmNumberedChain_joint_cut ⟨1, b.side⟩ s.halfTime s.lengths (s.chronologicalFreezeArm a z) j
  change (s.cutArm (s.chronologicalFreezeArm a z)).1 j = _ at h
  change (s.cutArm (s.chronologicalFreezeArm a z)).1 j 0 = _
  rw [congrFun h 0]
  cases ha : a.2 <;>
    simpa only [chronologicalFreezeArm, ha, Bool.false_eq_true, ite_false, ite_true,
      reverseConfigurationPath, ContinuousMap.comp_apply, physicalFreezePath, physicalFreezeRecord, physicalLift, z,
      freezePieceClock, ContinuousMap.coe_mk] using
        openArmPinnedSamplePath_apply b.side s.armDuration.val z.2
          (s.freezePieceClock (a, j.castSucc) 1)

/-- The projected physical path read by freezing is the reconstructed
canonical elementary half leg at the same local time. -/
theorem physicalFreezePath_eq_reconstruct (p : s.LiftedFreezeSample)
    (piece : s.PhysicalFreezePiece) (t : Time) :
    localTorusPositionProject b.side
        (s.physicalFreezePath (p.1, s.physicalFreezeRecord p) piece t) =
      (s.reconstructPhysicalFreeze p).2 (s.edgeIndex piece) t 0 := by
  change _ = (s.reconstruct (s.projectFreezeSample (s.projectLiftedFreezeSample p))).2
    (s.edgeIndex piece) t 0
  rw [reconstruct_freeze_slot s, Equiv.symm_apply_apply]
  rcases piece with ⟨a, j⟩ | e
  · simp only [Sum.elim_inl, s.freezeHalfPiece_eq_clock, ContinuousMap.comp_apply]
    exact (openArmPinnedSamplePath_apply b.side s.armDuration.val
      (p.2 (s.freezeArmIndex.symm a)).2 (s.freezePieceClock (a, j) t)).symm
  · exact (openArmPinnedSamplePath_apply b.side s.halfTime.val (p.1.2 e) t).symm

def reconstructPhysicalFreezeBranch (F : Finset s.Active) (p : s.PhysicalFreezeBranchSample F) :
    LabelledEndpoints b × WholePeriodPathArray b :=
  s.reconstructPhysicalFreeze ((exposeFrozenArmArray F).symm p)

theorem measurable_reconstructPhysicalFreezeBranch (F : Finset s.Active) :
    Measurable (s.reconstructPhysicalFreezeBranch F) :=
  s.measurable_reconstructPhysicalFreeze.comp (exposeFrozenArmArray F).symm.measurable

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]

set_option synthInstance.maxHeartbeats 120000 in
/-- The canonical weighted law is supported on physically compatible
arm tags and pins. -/
theorem fullyLiftedFreezeMeasure_fits_ae (v : Interaction) :
    ∀ᵐ p ∂s.fullyLiftedFreezeMeasure v, ∀ j, s.PhysicalFreezeArmFits j (p.1, p.2 j) := by
  let μ := s.liftedExteriorMeasure ⊗ₘ openArmProductKernel s.liftedFreezeArmKernel
  have h : ∀ᵐ p : s.LiftedFreezeSample ∂μ, ∀ j, s.PhysicalFreezeArmFits j (p.1, p.2 j) := by
    apply Measure.ae_compProd_of_ae_ae
    · simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun j ↦ ?_
      let project (p : s.LiftedFreezeSample) := (p.1, p.2 j)
      have hProject : Measurable project := measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
      exact hProject (s.measurableSet_physicalFreezeArmFits j)
    · filter_upwards with z
      rw [ae_all_iff]
      intro j
      change ∀ᵐ a ∂Measure.pi (fun j ↦ s.liftedFreezeArmKernel j z), s.PhysicalFreezeArmFits j (z, a j)
      exact (measurePreserving_eval (fun j ↦ s.liftedFreezeArmKernel j z) j).quasiMeasurePreserving.ae
        (s.liftedFreezeArmKernel_fits_ae j z)
  exact (withDensity_absolutelyContinuous μ (s.liftedFreezeWeight v)).ae_le h

set_option synthInstance.maxHeartbeats 120000 in
omit [DiscreteMeasurableSpace s.Arm] in
theorem fullyLiftedFreezeMeasure_exteriorFits_ae (v : Interaction) :
    ∀ᵐ p ∂s.fullyLiftedFreezeMeasure v, ∀ q, s.ExteriorLiftFits q p.1 := by
  let μ := s.liftedExteriorMeasure ⊗ₘ openArmProductKernel s.liftedFreezeArmKernel
  have h : ∀ᵐ p : s.LiftedFreezeSample ∂μ, ∀ q, s.ExteriorLiftFits q p.1 := by
    apply Measure.ae_compProd_of_ae_ae
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun q ↦ (s.measurableSet_exteriorLiftFits q).preimage measurable_fst)
    · filter_upwards [s.liftedExteriorMeasure_fits_ae] with z hz
      exact ae_of_all _ (fun _ ↦ hz)
  exact (withDensity_absolutelyContinuous μ (s.liftedFreezeWeight v)).ae_le h

/-- Reading a branch back to the original chronological path record
recovers exactly the restricted canonical lifted law. -/
theorem map_physicalFreezeBranchLaw_reconstruct (v : Interaction) (r u clearance : ℝ)
    (anchorCap visitorCap : ℕ) (F : Finset s.Active) (fill : s.FreezeArm) :
    (s.physicalFreezeBranchLaw v r u clearance anchorCap visitorCap F fill).map
        (s.reconstructPhysicalFreezeBranch F) =
      ((s.fullyLiftedFreezeMeasure v).restrict
        {p | s.physicalFreezeTerminal r u clearance anchorCap visitorCap fill p = F}).map
          s.reconstructPhysicalFreeze := by
  rw [← s.map_restrict_physicalFreezeBranchLaw v r u clearance anchorCap visitorCap F fill,
    Measure.map_map (s.measurable_reconstructPhysicalFreezeBranch F) (exposeFrozenArmArray F).measurable]
  congr 1
  funext p
  exact congrArg s.reconstructPhysicalFreeze ((exposeFrozenArmArray F).symm_apply_apply p)

/-- Summing the chronological readouts of the actual frozen branches
recovers the original fixed canonical law. -/
theorem map_fixedTwoCutLoopMeasure_eq_sum_physicalFreezeBranches (v : Interaction)
    (r u clearance : ℝ) (anchorCap visitorCap : ℕ) (fill : s.FreezeArm) :
    (fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second).map
      (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second) =
      ∑ F : (Finset.univ : Finset s.Active).powerset,
        (s.physicalFreezeBranchLaw v r u clearance anchorCap visitorCap F.val fill).map
          (s.reconstructPhysicalFreezeBranch F.val) := by
  let S : Finset s.Active := Finset.univ
  let E (F : S.powerset) := {p | s.physicalFreezeTerminal r u clearance anchorCap visitorCap fill p = F.val}
  let G := s.physicalFreezeGeometry r u clearance anchorCap visitorCap fill
  have hE (F : S.powerset) : MeasurableSet (E F) :=
    G.measurableSet_terminalSet_eq (Finset.mem_powerset.mp F.property)
      s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
  have hDisjoint : Pairwise (fun F H ↦ Disjoint (E F) (E H)) := by
    intro F H h
    apply disjoint_left.mpr
    intro p hp hq
    exact h (Subtype.ext (hp.symm.trans hq))
  have hCover : (⋃ F : S.powerset, E F) = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨⟨s.physicalFreezeTerminal r u clearance anchorCap visitorCap fill p,
      Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, rfl⟩
  have hSum : s.fullyLiftedFreezeMeasure v = Measure.sum
      (fun F : S.powerset ↦ (s.fullyLiftedFreezeMeasure v).restrict (E F)) := by
    rw [← Measure.restrict_iUnion hDisjoint hE, hCover, Measure.restrict_univ]
  rw [s.map_fixedTwoCutLoopMeasure_eq_fullyLiftedFreeze]
  change (s.fullyLiftedFreezeMeasure v).map s.reconstructPhysicalFreeze = _
  simp_rw [s.map_physicalFreezeBranchLaw_reconstruct]
  rw [← Measure.sum_fintype]
  change _ = Measure.sum
    (fun F : S.powerset ↦ ((s.fullyLiftedFreezeMeasure v).restrict (E F)).map s.reconstructPhysicalFreeze)
  rw [← Measure.map_sum s.measurable_reconstructPhysicalFreeze.aemeasurable, ← hSum]

end OpenArmWholePeriodStitch
end
end BoseEinstein
