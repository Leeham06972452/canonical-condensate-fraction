import BoseEinstein.OpenArmWholePeriodExteriorLifts
import BoseEinstein.OpenArmWholePeriodSurvivorClocks
import BoseEinstein.OpenArmLocalVertexFreezeLaw

/-! # Physical freezing geometry of the fully lifted whole-period sample -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.Bridge (leg)
open private armStart armEnd exteriorStart exteriorEnd from BoseEinstein.OpenArmWholePeriodStitchFibres

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

abbrev PhysicalFreezePiece := (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior

abbrev PhysicalFreezeVertex := (s.Arm × Fin s.lengths.length) ⊕ s.Exposed

abbrev PhysicalFreezeRecords := OpenArmPhysicalFreezeRecord s.Active s.Arm b.side

/-- Each vertex keeps its original leg label and cut phase, including the
strict internal joints of either arm. -/
def physicalFreezeVertexIndex : s.PhysicalFreezeVertex ≃ Bool × Fin b.particles :=
  (s.jointIndex.sumCongr (Equiv.refl _)).trans (wholePeriodArmJointVertices s.eligible)

def physicalFreezeVertexPhase (v : s.PhysicalFreezeVertex) : Fin 3 :=
  if (s.physicalFreezeVertexIndex v).1 then 0 else 1

def physicalFreezeAnchor (a : s.Arm) : s.PhysicalFreezeVertex :=
  .inr (if a.2 then armStart s a else armEnd s a)

def physicalFreezeMark (i : s.Active) (side : Fin 2) : s.PhysicalFreezeVertex :=
  let a := s.freezeArmIndex (i, side)
  .inr (if a.2 then armEnd s a else armStart s a)

def physicalFreezeAnchorVertices : Finset s.PhysicalFreezeVertex :=
  Finset.univ.image s.physicalFreezeAnchor

def physicalFreezeExteriorPieces [Fintype s.Exterior] : Finset s.PhysicalFreezePiece :=
  Finset.univ.image Sum.inr

def physicalFreezeExteriorVertices [Fintype s.Exterior] : Finset s.PhysicalFreezeVertex :=
  (Finset.univ.image fun q ↦ Sum.inr (exteriorStart s q)) ∪
    (Finset.univ.image fun q ↦ Sum.inr (exteriorEnd s q))

def physicalFreezeArmPieces (i : s.Active) (side : Fin 2) : Finset s.PhysicalFreezePiece :=
  Finset.univ.image (fun j ↦ Sum.inl (s.freezeArmIndex (i, side), j))

def physicalFreezeArmVertices (i : s.Active) (side : Fin 2) : Finset s.PhysicalFreezeVertex :=
  insert (s.physicalFreezeAnchor (s.freezeArmIndex (i, side)))
    (insert (s.physicalFreezeMark i side)
      (Finset.univ.image (fun j ↦ Sum.inl (s.freezeArmIndex (i, side), j))))

/-- The local intervals of the anchor-to-mark clock on a full arm. -/
def physicalFreezeElementaryIntervals : Finset (Set ℝ) := by
  classical
  exact Finset.univ.image (fun j : Fin (s.lengths.length + 1) ↦
    Icc ((j.val : ℝ) * s.halfTime.val) (((j.val : ℝ) + 1) * s.halfTime.val))

/-- The exposed vertices are read directly from the fixed record. A
strict cut joint is read from its own lifted arm. -/
def physicalFreezeVertex (z : s.LiftedExterior × s.PhysicalFreezeRecords) :
    s.PhysicalFreezeVertex → Torus b.side
  | .inl (a, j) =>
      (s.cutArm (s.chronologicalFreezeArm a (z.2 (s.freezeArmIndex.symm a).1
        (s.freezeArmIndex.symm a).2).1)).1 j 0
  | .inr v => z.1.1 v

private theorem measurable_recordArm (a : s.Arm) :
    Measurable (fun z : s.LiftedExterior × s.PhysicalFreezeRecords ↦
      (z.2 (s.freezeArmIndex.symm a).1 (s.freezeArmIndex.symm a).2).1) :=
  ((measurable_pi_apply (s.freezeArmIndex.symm a).2).comp
    ((measurable_pi_apply (s.freezeArmIndex.symm a).1).comp measurable_snd)).fst

theorem measurable_physicalFreezeVertex (v : s.PhysicalFreezeVertex) :
    Measurable (fun z : s.LiftedExterior × s.PhysicalFreezeRecords ↦ s.physicalFreezeVertex z v) := by
  rcases v with ⟨a, j⟩ | e
  · exact (measurable_pi_apply 0).comp ((measurable_pi_apply j).comp
      (s.measurable_cutArm.fst.comp ((s.measurable_chronologicalFreezeArm a).comp (s.measurable_recordArm a))))
  · exact (measurable_pi_apply e).comp measurable_fst.fst

private def physicalLift (t : ℝ) (p : OpenArmPinnedSample) : C(Time, Fin 3 → ℝ) :=
  leg t p.1 p.2.1 p.2.2

/-- Read the exterior lift or cut the exact chronological portion of
the appropriate whole-period lift. -/
def physicalFreezePath (z : s.LiftedExterior × s.PhysicalFreezeRecords) :
    s.PhysicalFreezePiece → C(Time, Fin 3 → ℝ)
  | .inl (a, j) =>
      (physicalLift s.armDuration.val
        (z.2 (s.freezeArmIndex.symm a).1 (s.freezeArmIndex.symm a).2).1.2).comp
          (s.freezePieceClock (a, j))
  | .inr q => physicalLift s.halfTime.val (z.1.2 q)

theorem measurable_physicalFreezePath_eval (p : s.PhysicalFreezePiece) (t : Time) :
    Measurable (fun z : s.LiftedExterior × s.PhysicalFreezeRecords ↦ s.physicalFreezePath z p t) := by
  rcases p with ⟨a, j⟩ | q
  · exact (continuous_openArmPinnedEval s.armDuration.val (fun _ ↦ s.freezePieceClock (a, j) t) 0).measurable.comp
      (s.measurable_recordArm a).snd
  · exact (continuous_openArmPinnedEval s.halfTime.val (fun _ ↦ t) 0).measurable.comp
      ((measurable_pi_apply q).comp measurable_fst.snd)

variable [Fintype s.Exterior]

/-- Geometry of the canonical lift. The two ball-count caps and the
regularity scale are parameters of the physical freezing rule. -/
def physicalFreezeLayout (r u clearance : ℝ) (anchorCap visitorCap : ℕ) :
    OpenArmPhysicalFreezeLayout s.Active s.Arm s.PhysicalFreezePiece s.PhysicalFreezeVertex b.side where
  duration := s.armDuration.val
  r := r
  u := u
  clearance := clearance
  clock := openArmElapsedClock s.armDuration.val
  elementaryIntervals := fun _ ↦ s.physicalFreezeElementaryIntervals
  anchorId := s.physicalFreezeAnchor
  vertexPosition := fun _ ↦ 0
  vertexPhase := s.physicalFreezeVertexPhase
  markId := s.physicalFreezeMark
  markPhase := 0
  originalAnchors := s.physicalFreezeAnchorVertices
  exteriorPieces := s.physicalFreezeExteriorPieces
  exteriorVertices := s.physicalFreezeExteriorVertices
  armPieces i side _ := s.physicalFreezeArmPieces i side
  armVertices i side _ := s.physicalFreezeArmVertices i side
  piecePath := fun _ _ ↦ 0
  pieceInterval := fun _ ↦ Icc 0 s.halfTime.val
  anchorCap := anchorCap
  visitorCap := visitorCap

def physicalFreezeSampledLayout (r u clearance : ℝ) (anchorCap visitorCap : ℕ) :
    OpenArmSampledFreezeLayout (s.LiftedExterior × s.PhysicalFreezeRecords)
      s.Active s.Arm s.PhysicalFreezePiece s.PhysicalFreezeVertex b.side where
  layout := s.physicalFreezeLayout r u clearance anchorCap visitorCap
  vertex := s.physicalFreezeVertex
  path := s.physicalFreezePath
  pieceClock := fun _ ↦ openArmElapsedClock s.halfTime.val
  measurable_vertex := s.measurable_physicalFreezeVertex
  measurable_path_eval := s.measurable_physicalFreezePath_eval

/-- The actual freeze rule has exposed anchor positions and reads
internal cut vertices and paths only after their owners freeze. -/
def physicalFreezeGeometry (r u clearance : ℝ) (anchorCap visitorCap : ℕ) (fill : s.FreezeArm) :
    OpenArmLocalVertexFreezeGeometry s.LiftedExterior s.Active s.Arm
      s.PhysicalFreezePiece s.PhysicalFreezeVertex b.side where
  sampled := s.physicalFreezeSampledLayout r u clearance anchorCap visitorCap
  baseline := fun _ _ ↦ (fill, 0)
  anchor_eq := by
    intro z d e v hv
    change v ∈ s.physicalFreezeAnchorVertices at hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
    rfl
  vertex_eq := by
    intro z F d e h v hv
    change s.physicalFreezeVertex (z, d) v = s.physicalFreezeVertex (z, e) v
    rcases v with ⟨a, j⟩ | v
    · simp only [openArmFrozenVertexIds, physicalFreezeSampledLayout, physicalFreezeLayout,
        Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        physicalFreezeExteriorVertices, physicalFreezeArmVertices, physicalFreezeAnchor, physicalFreezeMark,
        Finset.mem_insert, Finset.mem_image, Sum.inr_ne_inl, Sum.inl_ne_inr, exists_false, false_or,
        Sum.inl.injEq, Prod.mk.injEq] at hv
      obtain ⟨i, hi, side, piece, heq, _⟩ := hv
      subst a
      simp only [physicalFreezeVertex, Equiv.symm_apply_apply, h i hi]
    · rfl
  path_eq := by
    intro z F d e h p hp
    change s.physicalFreezePath (z, d) p = s.physicalFreezePath (z, e) p
    rcases p with ⟨a, j⟩ | p
    · simp only [openArmFrozenPieceIds, physicalFreezeSampledLayout, physicalFreezeLayout,
        Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        physicalFreezeExteriorPieces, physicalFreezeArmPieces, Finset.mem_image,
        Sum.inr_ne_inl, exists_false, false_or, Sum.inl.injEq, Prod.mk.injEq] at hp
      obtain ⟨i, hi, side, piece, heq, _⟩ := hp
      subst a
      simp only [physicalFreezePath, Equiv.symm_apply_apply, h i hi]
    · rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
