import BoseEinstein.OpenArmWholePeriodLiftedMeasure
import BoseEinstein.OpenArmDynamicFreezeLaw
import BoseEinstein.OpenArmSubperiodPhysicalPieces

/-! # Physical frozen and surviving slices of the whole-period arm law -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open private armStart armEnd armVertex armOffset from BoseEinstein.OpenArmWholePeriodStitchFibres
open scoped ENNReal BigOperators

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The terminal mark positions are fixed by the exposed vertices. -/
def freezeMarkPosition (z : s.FreezeExterior) (i : s.Active) (d : Fin 2) : Torus b.side :=
  (s.freezePins (s.freezeArmIndex (i, d)) z.1).2 0

theorem measurable_freezeMarkPosition : Measurable s.freezeMarkPosition :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun d ↦ (measurable_pi_apply 0).comp
    ((s.measurable_freezePins (s.freezeArmIndex (i, d))).snd.comp measurable_fst)

/-- The incoming and outgoing lifts of an eligible closed mark share its
original phase-zero vertex. -/
theorem freezeMarkPosition_shared (z : s.FreezeExterior) (i : s.Active) :
    s.freezeMarkPosition z i 0 = s.freezeMarkPosition z i 1 := by
  change z.1 (armEnd s (i, true)) = z.1 (armStart s (i, false))
  apply congrArg z.1
  apply Subtype.ext
  simp [armEnd, armStart, armVertex, armOffset]

private def freezeHalfPiece (a : s.Arm × Fin (s.lengths.length + 1)) (p : s.FreezeArm) :
    ConfigurationPath 1 b.side :=
  (s.cutArm (s.chronologicalFreezeArm a.1 p)).2 a.2

private theorem measurable_freezeHalfPiece (a : s.Arm × Fin (s.lengths.length + 1)) :
    Measurable (s.freezeHalfPiece a) :=
  (measurable_pi_apply a.2).comp (s.measurable_cutArm.snd.comp (s.measurable_chronologicalFreezeArm a.1))

private abbrev BranchRecord (F : Finset s.Active) := s.FreezeExterior × (FrozenArm F → s.FreezeArm)

private def freezePieceOwner (F : Finset s.Active)
    (slot : (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior) : Option (RemainingArm F) :=
  match slot with
  | .inr _ => none
  | .inl a =>
    let j := s.freezeArmIndex.symm a.1
    if hj : j.1 ∈ F then none else some ⟨j, hj⟩

private def readFreezePiece (F : Finset s.Active)
    (slot : (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior)
    (p : s.BranchRecord F × (Unit ⊕ s.FreezeArm)) : ConfigurationPath 1 b.side :=
  match slot with
  | .inr z => p.1.1.2 z
  | .inl a =>
    let j := s.freezeArmIndex.symm a.1
    if hj : j.1 ∈ F then s.freezeHalfPiece a (p.1.2 ⟨j, hj⟩)
    else p.2.elim (fun _ ↦ ContinuousMap.const _ 0) (s.freezeHalfPiece a)

private theorem measurable_readFreezePiece (F : Finset s.Active)
    (slot : (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior) :
    Measurable (s.readFreezePiece F slot) := by
  rcases slot with a | z
  · unfold readFreezePiece
    dsimp only
    split
    · exact (s.measurable_freezeHalfPiece a).comp ((measurable_pi_apply _).comp measurable_fst.snd)
    · exact (measurable_const.sumElim (s.measurable_freezeHalfPiece a)).comp measurable_snd
  · exact (measurable_pi_apply z).comp measurable_fst.fst.snd

/-- Read the original physical half-leg at each label from its exterior,
recorded frozen arm, or single surviving arm. -/
def physicalFreezeHalfPieces (F : Finset s.Active) (phase : Bool) :
    PhysicalPieces (b := b) F s.FreezeArm s.FreezeExterior (fun _ ↦ Unit) where
  owner i _ := s.freezePieceOwner F (s.edgeIndex.symm (phase, i))
  read i _ := s.readFreezePiece F (s.edgeIndex.symm (phase, i))
  read_measurable i _ := s.measurable_readFreezePiece F (s.edgeIndex.symm (phase, i))

private theorem reconstruct_freeze_slot (p : s.FreezeSample) (slot : Bool × Fin b.particles) :
    (s.reconstruct (s.projectFreezeSample p)).2 slot =
      (s.edgeIndex.symm slot).elim (fun a ↦ s.freezeHalfPiece a (p.2 (s.freezeArmIndex.symm a.1)))
        p.1.2 := by
  let R := (s.reconstruct (s.projectFreezeSample p)).2
  have h := s.pathRecords.apply_symm_apply
    ((fun a ↦ (s.cutArm ((s.projectFreezeSample p).2.2 a)).2), p.1.2)
  cases hSlot : s.edgeIndex.symm slot with
  | inl a =>
      have hAddress : s.edgeIndex (.inl a) = slot := by
        rw [← hSlot, Equiv.apply_symm_apply]
      have hRead : (s.pathRecords R).1 a.1 a.2 = s.freezeHalfPiece a (p.2 (s.freezeArmIndex.symm a.1)) :=
        congrArg (fun q : s.PieceArray × s.ExteriorArray ↦ q.1 a.1 a.2) h
      change (splitPi s.edgeIndex R).1 a = _ at hRead
      rw [splitPi_fst_apply, hAddress] at hRead
      exact hRead
  | inr z =>
      have hAddress : s.edgeIndex (.inr z) = slot := by
        rw [← hSlot, Equiv.apply_symm_apply]
      have hRead : (s.pathRecords R).2 z = p.1.2 z :=
        congrArg (fun q : s.PieceArray × s.ExteriorArray ↦ q.2 z) h
      change (splitPi s.edgeIndex R).2 z = _ at hRead
      rw [splitPi_snd_apply, hAddress] at hRead
      exact hRead

private def freezeHalfConfiguration (p : s.FreezeSample) (phase : Bool) : ConfigurationPath b.particles b.side :=
  (openArmSingletonPathEquiv b).symm (fun i ↦ (s.reconstruct (s.projectFreezeSample p)).2 (phase, i))

private theorem freezeHalfConfiguration_piecePath (F : Finset s.Active) (p : s.FreezeSample)
    (phase : Bool) (i : Fin b.particles) (u : Unit) :
    let q := exposeFrozenArmArray F p
    (subperiodArmInterval i u).piecePath b i (s.freezeHalfConfiguration p phase) =
      (s.physicalFreezeHalfPieces F phase).path i u q.1 q.2 := by
  intro q
  have htime (t : Time) : (subperiodArmInterval i u).globalTime t = t := by
    apply Subtype.ext
    change 0 + (1 - 0) * (t : ℝ) = t
    ring
  have hCut : (subperiodArmInterval i u).piecePath b i (s.freezeHalfConfiguration p phase) =
      (s.reconstruct (s.projectFreezeSample p)).2 (phase, i) := by
    apply ContinuousMap.ext
    intro t
    funext j
    rw [Fin.eq_zero j]
    simp only [OpenArmCutInterval.piecePath_apply, freezeHalfConfiguration,
      openArmSingletonPathEquiv_symm_apply, htime]
  rw [hCut, s.reconstruct_freeze_slot p (phase, i)]
  simp only [PhysicalPieces.path, physicalFreezeHalfPieces]
  cases hSlot : s.edgeIndex.symm (phase, i) with
  | inl a =>
      let j := s.freezeArmIndex.symm a.1
      by_cases hj : j.1 ∈ F
      · simp only [Sum.elim_inl, readFreezePiece, freezePieceOwner, ← show j = s.freezeArmIndex.symm a.1 from rfl,
          hj, dite_true]
        rfl
      · simp only [Sum.elim_inl, readFreezePiece, freezePieceOwner, ← show j = s.freezeArmIndex.symm a.1 from rfl,
          hj, dite_false, Sum.elim_inr]
        rfl
  | inr z => rfl

private abbrev BranchSurvivors (F : Finset s.Active) := RemainingArm F → s.FreezeArm

def freezeHalfFactor (F : Finset s.Active) (phase : Bool) (v : Interaction)
    (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)))
    (q : s.BranchRecord F) (y : s.BranchSurvivors F) : ℝ≥0∞ :=
  (s.physicalFreezeHalfPieces F phase).factor subperiodArmInterval v s.halfTime.val j q y

def freezeRecordDensity (F : Finset s.Active) (v : Interaction) (fill : s.FreezeArm)
    (q : s.BranchRecord F) : ℝ≥0∞ :=
  s.armHeat q.1.1 *
    (s.freezeHalfFactor F true v (.inl ()) q (fun _ ↦ fill) *
      s.freezeHalfFactor F false v (.inl ()) q (fun _ ↦ fill))

def freezeIndividualDensity (F : Finset s.Active) (v : Interaction) (j : RemainingArm F)
    (q : s.BranchRecord F × s.FreezeArm) : ℝ≥0∞ :=
  s.freezeHalfFactor F true v (.inr (.inl j)) q.1 (fun _ ↦ q.2) *
    s.freezeHalfFactor F false v (.inr (.inl j)) q.1 (fun _ ↦ q.2)

def freezePairDensity (F : Finset s.Active) (v : Interaction)
    (q : s.BranchRecord F × s.BranchSurvivors F) : ℝ≥0∞ :=
  (∏ e, s.freezeHalfFactor F true v (.inr (.inr e)) q.1 q.2) *
    ∏ e, s.freezeHalfFactor F false v (.inr (.inr e)) q.1 q.2

/-- The original whole-period density factors in any proposed frozen
coordinates. The same physical comparisons appear on both sides. -/
theorem freezeWeight_eq_factors (F : Finset s.Active) (v : Interaction) (fill : s.FreezeArm)
    (p : s.FreezeSample) :
    let q := exposeFrozenArmArray F p
    s.freezeWeight v p =
      (∏ j, s.freezeIndividualDensity F v j (q.1, q.2 j)) *
        (s.freezeRecordDensity F v fill q.1 * s.freezePairDensity F v q) := by
  intro q
  let factor (phase : Bool) := s.freezeHalfFactor F phase v
  let unary (phase : Bool) := ∏ j, factor phase (.inr (.inl j)) q.1 (fun _ ↦ q.2 j)
  let frozen (phase : Bool) := factor phase (.inl ()) q.1 (fun _ ↦ fill)
  let pairs (phase : Bool) := ∏ e, factor phase (.inr (.inr e)) q.1 q.2
  have hHalf (phase : Bool) : interactionPathWeight b v s.halfTime.val (s.freezeHalfConfiguration p phase) =
      unary phase * (frozen phase * pairs phase) := by
    dsimp only [unary, frozen, pairs, factor, freezeHalfFactor]
    convert! (s.physicalFreezeHalfPieces F phase).interactionPathWeight_eq_factors subperiodArmInterval v
      s.halfTime.property.le subperiodArmInterval_cover (s.freezeHalfConfiguration p phase) q.1 q.2 fill
      (s.freezeHalfConfiguration_piecePath F p phase) using 1
    congr!
  have hUnary : (∏ j, s.freezeIndividualDensity F v j (q.1, q.2 j)) = unary true * unary false :=
    Finset.prod_mul_distrib
  have hReorder (h a b c d e f : ℝ≥0∞) :
      h * ((a * (b * c)) * (d * (e * f))) = (a * d) * ((h * (b * e)) * (c * f)) := by ac_rfl
  change s.armHeat p.1.1 *
      (interactionPathWeight b v s.halfTime.val (s.freezeHalfConfiguration p true) *
        interactionPathWeight b v s.halfTime.val (s.freezeHalfConfiguration p false)) = _
  rw [hHalf true, hHalf false, hUnary]
  exact hReorder _ _ _ _ _ _ _

variable {P V : Type*} [DecidableEq P] [DecidableEq V]

/-- The exact branch law with the frozen record, individual surviving
factors, and mutual interactions separated. -/
def physicalFreezeSliceLaw [Fintype s.Exposed] [Fintype s.Exterior]
    (v : Interaction) (G : OpenArmDynamicFreezeGeometry s.FreezeExterior s.Active s.Arm P V b.side)
    (S F : Finset s.Active) (fill : s.FreezeArm) :
    Measure (s.BranchRecord F × s.BranchSurvivors F) :=
  let record := s.freezeExteriorMeasure ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ s.freezeArmKernel j.val)
  let live := (openArmProductKernel (fun j : RemainingArm F ↦ s.freezeArmKernel j.val)).comap Prod.fst measurable_fst
  let survivor := live.withDensity (fun z y ↦
    (univ.pi (G.allowedArms S F s.freezeMarkPosition fill z)).indicator
      (fun a ↦ ∏ j, s.freezeIndividualDensity F v j (z, a j)) y)
  (((record.restrict (G.validRecords S F s.freezeMarkPosition fill)).withDensity (s.freezeRecordDensity F v fill))
    ⊗ₘ survivor).withDensity (s.freezePairDensity F v)

private theorem measurable_freezeHalfFactor (F : Finset s.Active) (phase : Bool) (v : Interaction)
    (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F))) :
    Measurable (fun p : s.BranchRecord F × s.BranchSurvivors F ↦ s.freezeHalfFactor F phase v j p.1 p.2) :=
  (s.physicalFreezeHalfPieces F phase).measurable_factor subperiodArmInterval v s.halfTime.val j

private theorem measurable_freezeRecordDensity (F : Finset s.Active) (v : Interaction) (fill : s.FreezeArm) :
    Measurable (s.freezeRecordDensity F v fill) := by
  let put (z : s.BranchRecord F) : s.BranchRecord F × s.BranchSurvivors F := (z, fun _ ↦ fill)
  have hPut : Measurable put := measurable_id.prodMk measurable_const
  have hHeat : Measurable (fun z : s.BranchRecord F ↦ s.armHeat z.1.1) :=
    s.measurable_armHeat.comp measurable_fst.fst
  have hRecord (phase : Bool) : Measurable (fun z : s.BranchRecord F ↦
      s.freezeHalfFactor F phase v (.inl ()) z (fun _ ↦ fill)) := by
    change Measurable ((fun p : s.BranchRecord F × s.BranchSurvivors F ↦
      s.freezeHalfFactor F phase v (.inl ()) p.1 p.2) ∘ put)
    exact (s.measurable_freezeHalfFactor F phase v (.inl ())).comp hPut
  unfold freezeRecordDensity
  exact hHeat.mul ((hRecord true).mul (hRecord false))

private theorem measurable_freezePairDensity (F : Finset s.Active) (v : Interaction) :
    Measurable (s.freezePairDensity F v) :=
  (Finset.measurable_prod _ (fun e _ ↦ s.measurable_freezeHalfFactor F true v (.inr (.inr e)))).mul
    (Finset.measurable_prod _ (fun e _ ↦ s.measurable_freezeHalfFactor F false v (.inr (.inr e))))

private theorem measurable_freezeIndividualDensity (F : Finset s.Active) (v : Interaction)
    (j : RemainingArm F) : Measurable (s.freezeIndividualDensity F v j) := by
  let insertArm (p : s.BranchRecord F × s.FreezeArm) : s.BranchRecord F × s.BranchSurvivors F :=
    (p.1, fun _ ↦ p.2)
  have hInsertArm : Measurable insertArm := measurable_fst.prodMk (Measurable.of_eval fun _ ↦ measurable_snd)
  have hUnary (phase : Bool) :
      Measurable (fun p : s.BranchRecord F × s.FreezeArm ↦
        s.freezeHalfFactor F phase v (.inr (.inl j)) p.1 (fun _ ↦ p.2)) := by
    change Measurable ((fun p : s.BranchRecord F × s.BranchSurvivors F ↦
      s.freezeHalfFactor F phase v (.inr (.inl j)) p.1 p.2) ∘ insertArm)
    exact (s.measurable_freezeHalfFactor F phase v (.inr (.inl j))).comp hInsertArm
  unfold freezeIndividualDensity
  exact (hUnary true).mul (hUnary false)

private theorem freezeIndividualDensity_le_one (F : Finset s.Active) (v : Interaction)
    (j : RemainingArm F) (p : s.BranchRecord F × s.FreezeArm) : s.freezeIndividualDensity F v j p ≤ 1 :=
  mul_le_one'
    ((s.physicalFreezeHalfPieces F true).factor_le_one subperiodArmInterval v s.halfTime.val (.inr (.inl j)) p.1
      (fun _ ↦ p.2))
    ((s.physicalFreezeHalfPieces F false).factor_le_one subperiodArmInterval v s.halfTime.val (.inr (.inl j)) p.1
      (fun _ ↦ p.2))

variable [Fintype P] [Fintype V] [DiscreteMeasurableSpace s.Arm] [Fintype s.Exposed] [Fintype s.Exterior]

set_option maxHeartbeats 700000 in
/-- The lifted physical law on the actual freezing event has exactly the
record and surviving-arm slice law. The input geometry specifies the tests
and may read the actual exterior and previously frozen records. -/
theorem map_restrict_physicalFreezeSliceLaw
    (v : Interaction) (G : OpenArmDynamicFreezeGeometry s.FreezeExterior s.Active s.Arm P V b.side)
    {S F : Finset s.Active} (hFS : F ⊆ S) (fill : s.FreezeArm) :
    (((s.freezeExteriorMeasure ⊗ₘ openArmProductKernel s.freezeArmKernel).withDensity (s.freezeWeight v)).restrict
      {p | G.terminalSet S s.freezeMarkPosition p = F}).map (exposeFrozenArmArray F) =
        s.physicalFreezeSliceLaw v G S F fill := by
  unfold physicalFreezeSliceLaw
  exact G.map_weighted_restrict_terminalSet_eq hFS s.freezeMarkPosition s.measurable_freezeMarkPosition fill
    s.freezeExteriorMeasure s.freezeArmKernel (s.freezeIndividualDensity F v)
    (s.measurable_freezeIndividualDensity F v) (s.freezeIndividualDensity_le_one F v)
    (W := s.freezeWeight v) (D := s.freezeRecordDensity F v fill) (J := s.freezePairDensity F v)
    (s.measurable_freezeRecordDensity F v fill) (s.measurable_freezePairDensity F v)
    (fun p _ ↦ s.freezeWeight_eq_factors F v fill p)

/-- Record and tag all mutually exclusive physical freezing outcomes. -/
theorem map_observe_physicalFreeze_eq_sum
    (v : Interaction) (G : OpenArmDynamicFreezeGeometry s.FreezeExterior s.Active s.Arm P V b.side)
    (S : Finset s.Active) (fill : s.FreezeArm) :
    ((s.freezeExteriorMeasure ⊗ₘ openArmProductKernel s.freezeArmKernel).withDensity (s.freezeWeight v)).map
      (G.observe S s.freezeMarkPosition) =
      ∑ F : S.powerset, (s.physicalFreezeSliceLaw v G S F.val fill).map (tagFreezeOutcome S F) := by
  apply G.map_observe_eq_sum S s.freezeMarkPosition s.measurable_freezeMarkPosition fill
  intro F
  exact s.map_restrict_physicalFreezeSliceLaw v G (Finset.mem_powerset.mp F.property) fill

end
end BoseEinstein.OpenArmWholePeriodStitch
