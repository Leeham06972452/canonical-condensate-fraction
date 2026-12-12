import BoseEinstein.OpenArmWholePeriodCanonicalFrozenInteraction

/-! Transported physical clocks and tested vertices in a whole-period assignment fibre. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private armStart armEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private freezeMark_eq_rootExposed from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private exteriorStart exteriorEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private canonicalFibreExteriorEnd_val canonicalFibreVertexRename_eq_of_nonMark phaseZero_exterior_source_outside
  phaseZero_exterior_target_outside from BoseEinstein.OpenArmWholePeriodCanonicalAnchorPrior
open private canonicalFibrePhysicalArmEquiv_eq_of_frozen from BoseEinstein.OpenArmWholePeriodCanonicalFrozenInteraction
open private openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "t'" => s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
local notation "eA" => s.canonicalFibrePhysicalArmEquiv D a c hFree
local notation "eI" => s.canonicalFibreMarkEquiv D a c hFree
local notation "eV" => s.canonicalFibreExposedEquiv D a c hFree
local notation "eP" => s.canonicalFibreExteriorEquiv D a c hFree
local notation "L" => s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen

/-- The same original anchor, mark, exterior vertex, or strict arm joint
in the relinked recording coordinates. -/
def canonicalFibreFreezeVertexEquiv : s.PhysicalFreezeVertex ≃ (s').PhysicalFreezeVertex :=
  ((eA).prodCongr (Equiv.refl (Fin s.lengths.length))).sumCongr eV

/-- The same original elementary lifted piece in the relinked recording
coordinates. -/
def canonicalFibreFreezePieceEquiv : s.PhysicalFreezePiece ≃ (s').PhysicalFreezePiece :=
  ((eA).prodCongr (Equiv.refl (Fin (s.lengths.length + 1)))).sumCongr eP

local notation "V" => s.canonicalFibreFreezeVertexEquiv D hFree a c
local notation "P" => s.canonicalFibreFreezePieceEquiv D hFree a c

theorem canonicalFibreFreezeVertexEquiv_anchor (j : s.Arm) :
    V (s.physicalFreezeAnchor j) = (s').physicalFreezeAnchor (eA j) :=
  congrArg Sum.inr (s.canonicalFibrePhysicalArm_anchor D a c hFree j)

theorem canonicalFibreFreezeVertexEquiv_mark (i : s.Active) (d : Fin 2) :
    V (s.physicalFreezeMark i d) = (s').physicalFreezeMark (eI i) d := by
  change Sum.inr (eV (if (s.freezeArmIndex (i, d)).2 then armEnd s (s.freezeArmIndex (i, d)) else armStart s (s.freezeArmIndex (i, d)))) = _
  rw [freezeMark_eq_rootExposed s (s.freezeArmIndex (i, d))]
  change Sum.inr (eV (s.rootExposedVertex i)) = Sum.inr
    (if ((s').freezeArmIndex (eI i, d)).2 then armEnd (s') ((s').freezeArmIndex (eI i, d))
      else armStart (s') ((s').freezeArmIndex (eI i, d)))
  rw [freezeMark_eq_rootExposed (s') ((s').freezeArmIndex (eI i, d)), s.canonicalFibreExposedEquiv_root D a c hFree i]
  rfl

theorem canonicalFibreFreezeVertexPhase_eq (p : s.PhysicalFreezeVertex) :
    (s').physicalFreezeVertexPhase (V p) = s.physicalFreezeVertexPhase p := by
  rcases p with ⟨j, i⟩ | q
  · let ℓ : Fin (halfPieces k) := ⟨i.val + 1, by have h := i.isLt; have hL := s.lengths_length; omega⟩
    have h := congrArg Prod.fst (s.canonicalFibreStitch_armSlot D a c hFree j ℓ)
    change (if (wholePeriodArmJointAddress (s').closure k (s').Active ((s').jointIndex (eA j, i))).1 then 0 else 1) =
      (if (wholePeriodArmJointAddress s.closure k s.Active (s.jointIndex (j, i))).1 then 0 else 1)
    exact congrArg (fun d : Bool ↦ if d then 0 else 1) h
  · change (if (s.canonicalFibreVertexRename D a q.val).1 then 0 else 1) =
      (if q.val.1 then 0 else 1 : Fin 3)
    rcases q with ⟨⟨d, j⟩, _⟩
    cases d <;> rfl

theorem canonicalFibreFreezeAnchorVertices_map :
    s.physicalFreezeAnchorVertices.map (V).toEmbedding = (s').physicalFreezeAnchorVertices := by
  ext p
  simp only [Finset.mem_map, physicalFreezeAnchorVertices, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨eA i, (s.canonicalFibreFreezeVertexEquiv_anchor D hFree a c i).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := (eA).surjective j
    exact ⟨s.physicalFreezeAnchor i, ⟨i, rfl⟩, s.canonicalFibreFreezeVertexEquiv_anchor D hFree a c i⟩

private theorem canonicalFibreFreezeVertexEquiv_exteriorStart (q : s.Exterior) :
    V (.inr (exteriorStart s q)) = .inr (exteriorStart (s') (eP q)) := by
  apply congrArg Sum.inr
  apply Subtype.ext
  exact canonicalFibreVertexRename_eq_of_nonMark s D a hFree q.val (phaseZero_exterior_source_outside s q)

private theorem canonicalFibreFreezeVertexEquiv_exteriorEnd (q : s.Exterior) :
    V (.inr (exteriorEnd s q)) = .inr (exteriorEnd (s') (eP q)) := by
  apply congrArg Sum.inr
  apply Subtype.ext
  exact (canonicalFibreVertexRename_eq_of_nonMark s D a hFree _ (phaseZero_exterior_target_outside s q)).trans
    (canonicalFibreExteriorEnd_val s D a c hFree q).symm

variable [Fintype s.Exterior]

theorem canonicalFibreFreezeExteriorVertices_map :
    s.physicalFreezeExteriorVertices.map (V).toEmbedding = (s').physicalFreezeExteriorVertices := by
  ext p
  simp only [physicalFreezeExteriorVertices, Finset.mem_map, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩ | ⟨q, rfl⟩, rfl⟩
    · exact Or.inl ⟨eP q, (s.canonicalFibreFreezeVertexEquiv_exteriorStart D hFree a c q).symm⟩
    · exact Or.inr ⟨eP q, (s.canonicalFibreFreezeVertexEquiv_exteriorEnd D hFree a c q).symm⟩
  · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · obtain ⟨p, rfl⟩ := (eP).surjective q
      exact ⟨.inr (exteriorStart s p), Or.inl ⟨p, rfl⟩, s.canonicalFibreFreezeVertexEquiv_exteriorStart D hFree a c p⟩
    · obtain ⟨p, rfl⟩ := (eP).surjective q
      exact ⟨.inr (exteriorEnd s p), Or.inr ⟨p, rfl⟩, s.canonicalFibreFreezeVertexEquiv_exteriorEnd D hFree a c p⟩

theorem canonicalFibreFreezeExteriorPieces_map :
    s.physicalFreezeExteriorPieces.map (P).toEmbedding = (s').physicalFreezeExteriorPieces := by
  ext p
  simp only [physicalFreezeExteriorPieces, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨eP q, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨p, rfl⟩ := (eP).surjective q
    exact ⟨.inr p, ⟨p, rfl⟩, rfl⟩

omit [Fintype s.Exterior] in
include hFrozen in
private theorem canonicalFibreFreezeArmPieces_map (i : s.Active) (hi : i ∈ F) (d : Fin 2) :
    (s.physicalFreezeArmPieces i d).map (P).toEmbedding = (s').physicalFreezeArmPieces i d := by
  ext p
  simp only [physicalFreezeArmPieces, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  have hA := canonicalFibrePhysicalArmEquiv_eq_of_frozen s D t hFree hFrozen a c (s.freezeArmIndex (i, d)) hi
  have hP (j : Fin (s.lengths.length + 1)) : P (.inl (s.freezeArmIndex (i, d), j)) = .inl ((s').freezeArmIndex (i, d), j) := by
    change Sum.inl (eA (s.freezeArmIndex (i, d)), j) = _
    rw [hA]
    rfl
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, (hP j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨.inl (s.freezeArmIndex (i, d), j), ⟨j, rfl⟩, hP j⟩

omit [Fintype s.Exterior] in
include hFrozen in
private theorem canonicalFibreFreezeArmVertices_map (i : s.Active) (hi : i ∈ F) (d : Fin 2) :
    (s.physicalFreezeArmVertices i d).map (V).toEmbedding = (s').physicalFreezeArmVertices i d := by
  have hA := canonicalFibrePhysicalArmEquiv_eq_of_frozen s D t hFree hFrozen a c (s.freezeArmIndex (i, d)) hi
  have hAnchor := s.canonicalFibreFreezeVertexEquiv_anchor D hFree a c (s.freezeArmIndex (i, d))
  rw [hA] at hAnchor
  have hi' : eI i = i := Subtype.ext (s.fibreOutgoingLegPerm_eq_of_recorded D a _ (hFrozen i hi))
  have hMark := s.canonicalFibreFreezeVertexEquiv_mark D hFree a c i d
  rw [hi'] at hMark
  have hP (j : Fin s.lengths.length) : V (.inl (s.freezeArmIndex (i, d), j)) = .inl ((s').freezeArmIndex (i, d), j) := by
    change Sum.inl (eA (s.freezeArmIndex (i, d)), j) = _
    rw [hA]
    rfl
  ext p
  simp only [physicalFreezeArmVertices, Finset.mem_map, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, rfl | rfl | ⟨j, rfl⟩, rfl⟩
    · exact Or.inl hAnchor
    · exact Or.inr (Or.inl hMark)
    · exact Or.inr (Or.inr ⟨j, (hP j).symm⟩)
  · rintro (rfl | rfl | ⟨j, rfl⟩)
    · exact ⟨_, Or.inl rfl, hAnchor⟩
    · exact ⟨_, Or.inr (Or.inl rfl), hMark⟩
    · exact ⟨_, Or.inr (Or.inr ⟨j, rfl⟩), hP j⟩

variable (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "lay" => s.physicalFreezeLayout r reg clearance cap visitors
local notation "lay'" => physicalFreezeLayout (s.canonicalFibreStitch D a c hFree) r reg clearance cap visitors
local notation "obs" => fun x y z ↦ openRootRecordedSample s t x y fill z
local notation "obs'" => fun x y z ↦ openRootRecordedSample (s') (t') x y fill (L z)

include hFrozen in
/-- A freezing round on already revealed names sees exactly the same
physical pieces in each measured fibre. -/
theorem canonicalFibreFrozenPieceIds_map (G : Finset s.Active) (hG : G ⊆ F)
    (d : s.PhysicalFreezeRecords) (d' : (s').PhysicalFreezeRecords) :
    (openArmFrozenPieceIds lay G d).map (P).toEmbedding = openArmFrozenPieceIds lay' G d' := by
  ext p
  simp only [openArmFrozenPieceIds, physicalFreezeLayout, Finset.mem_map, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, h | ⟨i, hi, j, hj⟩, rfl⟩
    · exact Or.inl (by rw [← s.canonicalFibreFreezeExteriorPieces_map D hFree a c]; exact Finset.mem_map.mpr ⟨q, h, rfl⟩)
    · refine Or.inr (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩)
      rw [← s.canonicalFibreFreezeArmPieces_map D t hFree hFrozen a c i (hG hi) j]
      exact Finset.mem_map.mpr ⟨q, hj, rfl⟩
  · rintro (h | h)
    · rw [← s.canonicalFibreFreezeExteriorPieces_map D hFree a c] at h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp h
      exact ⟨q, Or.inl hq, rfl⟩
    · obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
      rw [← s.canonicalFibreFreezeArmPieces_map D t hFree hFrozen a c i (hG hi) j] at hj
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hj
      exact ⟨q, Or.inr ⟨i, hi, j, hq⟩, rfl⟩

include hFrozen in
/-- The same already revealed physical vertices appear in every fibre. -/
theorem canonicalFibreFrozenVertexIds_map (G : Finset s.Active) (hG : G ⊆ F)
    (d : s.PhysicalFreezeRecords) (d' : (s').PhysicalFreezeRecords) :
    (openArmFrozenVertexIds lay G d).map (V).toEmbedding = openArmFrozenVertexIds lay' G d' := by
  ext p
  simp only [openArmFrozenVertexIds, physicalFreezeLayout, Finset.mem_map, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, h | ⟨i, hi, j, hj⟩, rfl⟩
    · exact Or.inl (by rw [← s.canonicalFibreFreezeExteriorVertices_map D hFree a c]; exact Finset.mem_map.mpr ⟨q, h, rfl⟩)
    · refine Or.inr (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩)
      rw [← s.canonicalFibreFreezeArmVertices_map D t hFree hFrozen a c i (hG hi) j]
      exact Finset.mem_map.mpr ⟨q, hj, rfl⟩
  · rintro (h | h)
    · rw [← s.canonicalFibreFreezeExteriorVertices_map D hFree a c] at h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp h
      exact ⟨q, Or.inl hq, rfl⟩
    · obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
      rw [← s.canonicalFibreFreezeArmVertices_map D t hFree hFrozen a c i (hG hi) j] at hj
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hj
      exact ⟨q, Or.inr ⟨i, hi, j, hq⟩, rfl⟩

omit [Fintype s.Exterior] in
private theorem canonicalFibreRecordedSample_freezeArm_eq (x y : Torus b.side) (z : Z)
    (i : s.Active) (hi : i ∈ F) (d : Fin 2) : ((obs' x y z).2 i d).1 = ((obs x y z).2 i d).1 := by
  simp only [openRootRecordedSample, splitArmRecord, dite_eq_left hi]
  change (if h : i ∈ F then z.2 ⟨(i, d), h⟩ else fill) = z.2 ⟨(i, d), hi⟩
  rw [dite_eq_left hi]

omit [Fintype s.Exterior] in
theorem canonicalFibreFreezeVertex_exposed_eq (x y : Torus b.side) (z : Z) (q : s.Exposed) :
    (s').physicalFreezeVertex (obs' x y z) (V (.inr q)) = s.physicalFreezeVertex (obs x y z) (.inr q) := by
  have h := s.canonicalFibreExposed_insertRoot D a c hFree t.root x z.1.1
  let V₀ := MeasurableEquiv.piCongrLeft (fun _ : (s').RootRemovedExposed (eI t.root) ↦ Torus b.side)
    (s.canonicalFibreRootRemovedExposedEquiv D a c hFree t.root)
  change (((s').splitRootExposed (eI t.root)).symm (x, V₀ z.1.1)) (eV q) = ((s.splitRootExposed t.root).symm (x, z.1.1)) q
  rw [← h]
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- Every visible vertex retains its actual position, including strict
internal joints whose owners have already frozen. -/
theorem canonicalFibreFreezeVertex_frozen_eq (x y : Torus b.side) (z : Z) (G : Finset s.Active) (hG : G ⊆ F)
    (q : s.PhysicalFreezeVertex) (hq : q ∈ openArmFrozenVertexIds lay G (obs x y z).2) :
    (s').physicalFreezeVertex (obs' x y z) (V q) = s.physicalFreezeVertex (obs x y z) q := by
  rcases q with ⟨j, i⟩ | q
  · simp only [openArmFrozenVertexIds, physicalFreezeLayout, physicalFreezeExteriorVertices,
      physicalFreezeArmVertices, physicalFreezeAnchor, physicalFreezeMark, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image, Sum.inr_ne_inl, Sum.inl_ne_inr,
      exists_false, false_or, Sum.inl.injEq, Prod.mk.injEq] at hq
    obtain ⟨m, hm, d, k, hJ, _⟩ := hq
    subst j
    have hA := canonicalFibrePhysicalArmEquiv_eq_of_frozen s D t hFree hFrozen a c (s.freezeArmIndex (m, d)) (hG hm)
    change (s').physicalFreezeVertex (obs' x y z) (.inl (eA (s.freezeArmIndex (m, d)), i)) = _
    rw [hA]
    have hRead := s.canonicalFibreRecordedSample_freezeArm_eq D t hFree hFrozen hSelected a c fill x y z m (hG hm) d
    simp only [physicalFreezeVertex, show (s').freezeArmIndex.symm (s.freezeArmIndex (m, d)) = (m, d) from
      ((s').freezeArmIndex).symm_apply_apply _, Equiv.symm_apply_apply, hRead]
    rfl
  · exact s.canonicalFibreFreezeVertex_exposed_eq D t hFree hFrozen hSelected a c fill x y z q

/-- Each visible piece retains its physical lifted path with its
original chronological clock. -/
theorem canonicalFibreFreezePath_frozen_eq (x y : Torus b.side) (z : Z) (G : Finset s.Active) (hG : G ⊆ F)
    (q : s.PhysicalFreezePiece) (hq : q ∈ openArmFrozenPieceIds lay G (obs x y z).2) :
    (s').physicalFreezePath (obs' x y z) (P q) = s.physicalFreezePath (obs x y z) q := by
  rcases q with ⟨j, i⟩ | q
  · simp only [openArmFrozenPieceIds, physicalFreezeLayout, physicalFreezeExteriorPieces,
      physicalFreezeArmPieces, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Sum.inr_ne_inl, exists_false, false_or, Sum.inl.injEq, Prod.mk.injEq] at hq
    obtain ⟨m, hm, d, k, hJ, _⟩ := hq
    subst j
    have hA := canonicalFibrePhysicalArmEquiv_eq_of_frozen s D t hFree hFrozen a c (s.freezeArmIndex (m, d)) (hG hm)
    change (s').physicalFreezePath (obs' x y z) (.inl (eA (s.freezeArmIndex (m, d)), i)) = _
    rw [hA]
    have hRead := s.canonicalFibreRecordedSample_freezeArm_eq D t hFree hFrozen hSelected a c fill x y z m (hG hm) d
    simp only [physicalFreezePath, show (s').freezeArmIndex.symm (s.freezeArmIndex (m, d)) = (m, d) from
      ((s').freezeArmIndex).symm_apply_apply _, Equiv.symm_apply_apply, hRead]
    rfl
  · change (s').physicalFreezePath (obs' x y z) (.inr (eP q)) = _
    simp only [physicalFreezePath]
    congr 1

end
end BoseEinstein.OpenArmWholePeriodStitch
