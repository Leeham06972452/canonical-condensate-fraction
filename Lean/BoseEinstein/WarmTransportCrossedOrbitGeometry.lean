import BoseEinstein.WarmTransportCrossedOrbitVertices
import BoseEinstein.WarmTransportCrossedOrbitSelection
import BoseEinstein.OpenArmFreezeContextReindex

/-! The recorded physical geometry and freeze history do not depend on the original free names. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory MarkedSegment Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}
  (p : WholePeriodCanonicalRawBranch b T k) (a a' : p.Left) (c c' : p.Right)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "s" => p.crossedStitch a c
local notation "s'" => p.crossedStitch a' c'
local notation "E[" h "]" => p.warmTransportCrossedOrbitLiftedEquiv a a' c c' h
local notation "piece[" h "]" => p.warmTransportCrossedOrbitPieceEquiv a a' c c' h
local notation "vertex[" h "]" => p.warmTransportCrossedOrbitVertexEquiv a a' c c' h
local notation "J" => OpenArmWholePeriodStitch.physicalFreezeSampledLayout (s) r reg clearance cap visitors
local notation "J'" => OpenArmWholePeriodStitch.physicalFreezeSampledLayout (s') r reg clearance cap visitors

attribute [local ext] OpenArmFreezeContext

set_option maxHeartbeats 1700000 in
/-- The sampled freeze contexts are exactly equal after reindexing the
actual original physical vertex and elementary piece addresses. -/
theorem warmTransportCrossedOrbit_sampledContext (h : (s).closure = (s').closure)
    (z : (s).LiftedExterior) (d : (s).PhysicalFreezeRecords) :
    (J').context (E[h] z, d) = ((J).context (z, d)).reindex (piece[h]) (vertex[h]) := by
  have hAnchor (a₀ : (s).Arm) := p.warmTransportCrossedOrbit_anchorId a a' c c' h a₀
  have hMark (i : (p.stitch).Active) (j : Fin 2) := p.warmTransportCrossedOrbit_markId a a' c c' h i j
  have hPhase (j : (s).PhysicalFreezeVertex) := p.warmTransportCrossedOrbit_vertexPhase a a' c c' h j
  have hPos (j : (s).PhysicalFreezeVertex) := p.warmTransportCrossedOrbit_physicalVertex a a' c c' h z d j
  have hPath (j : (s).PhysicalFreezePiece) := p.warmTransportCrossedOrbit_physFreezePath a a' c c' h z d j
  ext1
  all_goals first | rfl | skip
  case originalAnchors => exact (p.warmTransportCrossedOrbit_anchorVertices a a' c c' h).symm
  case exteriorPieces => exact (p.warmTransportCrossedOrbit_exteriorPieces a a' c c' h).symm
  case exteriorVertices => exact (p.warmTransportCrossedOrbit_exteriorVertices a a' c c' h).symm
  case armPieces =>
    funext i j q
    exact (p.warmTransportCrossedOrbit_armPieces a a' c c' h i j).symm
  case armVertices =>
    funext i j q
    exact (p.warmTransportCrossedOrbit_armVertices a a' c c' h i j).symm
  case anchorNeighbor =>
    funext u j'
    let e := vertex[h]
    obtain ⟨j, rfl⟩ := e.surjective j'
    change ((s').physicalFreezeVertexPhase ((s').physicalFreezeAnchor u.1) =
      (s').physicalFreezeVertexPhase (e j) ∧ torusDistance b.side (openArmPhysicalAnchor b.side u)
        ((s').physicalFreezeVertex (E[h] z, d) (e j)) ≤ 50 * r) =
      ((s).physicalFreezeVertexPhase ((s).physicalFreezeAnchor u.1) =
      (s).physicalFreezeVertexPhase (e.symm (e j)) ∧ torusDistance b.side (openArmPhysicalAnchor b.side u)
        ((s).physicalFreezeVertex (z, d) (e.symm (e j))) ≤ 50 * r)
    erw [e.symm_apply_apply, ← hAnchor u.1, hPhase ((s).physicalFreezeAnchor u.1), hPhase j, hPos j]
  case anchorTooClose =>
    funext u j'
    let e := vertex[h]
    obtain ⟨j, rfl⟩ := e.surjective j'
    change (((s').physicalFreezeAnchor u.1 ≠ e j ∧
      (s').physicalFreezeVertexPhase ((s').physicalFreezeAnchor u.1) =
        (s').physicalFreezeVertexPhase (e j)) ∧ torusDistance b.side (openArmPhysicalAnchor b.side u)
        ((s').physicalFreezeVertex (E[h] z, d) (e j)) ≤ clearance) =
      (((s).physicalFreezeAnchor u.1 ≠ e.symm (e j) ∧
      (s).physicalFreezeVertexPhase ((s).physicalFreezeAnchor u.1) =
        (s).physicalFreezeVertexPhase (e.symm (e j))) ∧ torusDistance b.side (openArmPhysicalAnchor b.side u)
        ((s).physicalFreezeVertex (z, d) (e.symm (e j))) ≤ clearance)
    erw [e.symm_apply_apply, ← hAnchor u.1, hPhase ((s).physicalFreezeAnchor u.1), hPhase j, hPos j]
    have hNe : (vertex[h] ((s).physicalFreezeAnchor u.1) ≠ e j) = ((s).physicalFreezeAnchor u.1 ≠ j) :=
      propext (not_congr (e.apply_eq_iff_eq))
    erw [hNe]
  case visits =>
    funext u j'
    let e := piece[h]
    obtain ⟨j, rfl⟩ := e.surjective j'
    simp only [OpenArmSampledFreezeLayout.context, OpenArmPhysicalFreezeLayout.context,
      OpenArmFreezeContext.reindex, OpenArmWholePeriodStitch.physicalFreezeSampledLayout,
      OpenArmWholePeriodStitch.physicalFreezeLayout]
    erw [e.symm_apply_apply, hPath j]
    rfl
  case pieceIrregular =>
    funext j'
    let e := piece[h]
    obtain ⟨j, rfl⟩ := e.surjective j'
    simp only [OpenArmSampledFreezeLayout.context, OpenArmPhysicalFreezeLayout.context,
      OpenArmFreezeContext.reindex, OpenArmWholePeriodStitch.physicalFreezeSampledLayout,
      OpenArmWholePeriodStitch.physicalFreezeLayout]
    erw [e.symm_apply_apply, hPath j]
    rfl
  case frozenVertexTooClose =>
    funext i j q w'
    let e := vertex[h]
    obtain ⟨w, rfl⟩ := e.surjective w'
    simp only [OpenArmSampledFreezeLayout.context, OpenArmPhysicalFreezeLayout.context,
      OpenArmFreezeContext.reindex, OpenArmWholePeriodStitch.physicalFreezeSampledLayout,
      OpenArmWholePeriodStitch.physicalFreezeLayout]
    erw [e.symm_apply_apply, ← hAnchor q.1.1, ← hMark i j,
      hPhase ((s).physicalFreezeAnchor q.1.1), hPhase w, hPos w]
    have hNe (x : (s).PhysicalFreezeVertex) : (vertex[h] x ≠ e w) = (x ≠ w) :=
      propext (not_congr (e.apply_eq_iff_eq))
    erw [hNe ((s).physicalFreezeAnchor q.1.1), hNe ((s).physicalFreezeMark i j)]
    rfl

variable (F : Finset (p.stitch).Active) (fill : (p.stitch).FreezeArm)

local notation "Z" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord (s) F
local notation "M[" h "]" => p.warmTransportCrossedOrbitFreezeEquiv a a' c c' h F
local notation "G" => OpenArmWholePeriodStitch.physicalFreezeGeometry (s) r reg clearance cap visitors fill
local notation "G'" => OpenArmWholePeriodStitch.physicalFreezeGeometry (s') r reg clearance cap visitors fill
local notation "valid" => OpenArmLocalVertexFreezeGeometry.validRecords G Finset.univ F
  (OpenArmWholePeriodStitch.physicalFreezeEnds (s)) fill
local notation "valid'" => OpenArmLocalVertexFreezeGeometry.validRecords G' Finset.univ F
  (OpenArmWholePeriodStitch.physicalFreezeEnds (s')) fill
local notation "allow" => OpenArmLocalVertexFreezeGeometry.allowedArms G Finset.univ F
  (OpenArmWholePeriodStitch.physicalFreezeEnds (s)) fill
local notation "allow'" => OpenArmLocalVertexFreezeGeometry.allowedArms G' Finset.univ F
  (OpenArmWholePeriodStitch.physicalFreezeEnds (s')) fill

set_option maxHeartbeats 1750000 in
/-- The observed final frozen history and individual survivor tests agree
throughout the fixed physical crossing. -/
theorem warmTransportCrossedOrbit_recordedSections (h : (s).closure = (s').closure) (z : Z) :
    ((M[h] z) ∈ valid' ↔ z ∈ valid) ∧ ∀ j, allow' (M[h] z) j = allow z j := by
  let ends := (s).physicalFreezeEnds z.1
  let ends' := (s').physicalFreezeEnds (E[h] z.1)
  have he : ends' = ends := funext fun i ↦ funext fun j ↦
    p.warmTransportCrossedOrbit_physicalFreezeEnds a a' c c' h z.1 i j
  let d := splitArmRecord F ends z.2 (fun _ ↦ fill)
  let d' := splitArmRecord F ends' z.2 (fun _ ↦ fill)
  have hd : d' = d := congrArg (fun v ↦ splitArmRecord F v z.2 (fun _ ↦ fill)) he
  have hC := p.warmTransportCrossedOrbit_sampledContext a a' c c' r reg clearance cap visitors h z.1 d
  let C := (J).context (z.1, d)
  let C' := (J').context (E[h] z.1, d')
  have hr : C' = C.reindex (piece[h]) (vertex[h]) := by
    change (J').context (E[h] z.1, d') = _
    erw [hd]
    exact hC
  have hS := C.reindex_recordedSections (piece[h]) (vertex[h]) Finset.univ F ends fill z.2
  constructor
  · change z.2 ∈ C'.recordedSectionValid Finset.univ F ends' fill ↔
      z.2 ∈ C.recordedSectionValid Finset.univ F ends fill
    erw [he, hr]
    exact hS.1
  · intro j
    change C'.recordedSectionArmAllowed Finset.univ F ends' fill z.2 j =
      C.recordedSectionArmAllowed Finset.univ F ends fill z.2 j
    erw [he, hr]
    exact hS.2 j

set_option maxHeartbeats 1750000 in
/-- The exact warm closed selection measure depends only on the physical
crossing, with both original-name assignments free in its counting fibre. -/
theorem map_warmTransportPhysicalClosedRecordLaw_crossedOrbit (h : (s).closure = (s').closure)
    (v : Interaction) (q : ℝ) (sel : RemainingArm F → Bool) :
    ((s).warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill q sel).map M[h] =
      (s').warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill q sel :=
  p.map_warmTransportPhysicalClosedRecordLaw_eq_of_orbitTests a a' c c' F v r reg clearance cap visitors fill
    h q sel (fun z ↦ (p.warmTransportCrossedOrbit_recordedSections a a' c c' r reg clearance cap visitors F fill h z).1)
    (fun z ↦ (p.warmTransportCrossedOrbit_recordedSections a a' c c' r reg clearance cap visitors F fill h z).2)

end
end BoseEinstein.WholePeriodCanonicalRawBranch
