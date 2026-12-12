import BoseEinstein.OpenArmWholePeriodCanonicalFreezeGeometry

/-! The physical freezing tests on the shared whole-period recorded geometry. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private armStart armEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private frozenCollection from BoseEinstein.OpenArmIterativeFreezeTests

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
local notation "eV" => s.canonicalFibreFreezeVertexEquiv D hFree a c
local notation "eP" => s.canonicalFibreFreezePieceEquiv D hFree a c
local notation "L" => s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen

/-- Change only the physical arm tag of an anchored lifted sample. -/
def canonicalFibreRetagArm (p : s.FreezeArm) : (s').FreezeArm := (eA p.1, p.2)

local notation "retag" => s.canonicalFibreRetagArm D hFree a c

variable [Fintype s.Exterior]
variable (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "H" => s.physicalFreezeSampledLayout r reg clearance cap visitors
local notation "J" => physicalFreezeSampledLayout (s.canonicalFibreStitch D a c hFree) r reg clearance cap visitors
local notation "obs" => fun x y z ↦ openRootRecordedSample s t x y fill z
local notation "obs'" => fun x y z ↦ openRootRecordedSample (s') (t') x y fill (L z)

private theorem transport_filter_card {U W : Type*} (e : U ≃ W) (S : Finset U) (p : U → Prop) (q : W → Prop)
    (h : ∀ x ∈ S, q (e x) ↔ p x) : ((S.map e.toEmbedding).filter q).card = (S.filter p).card := by
  rw [← Finset.card_map (s := S.filter p) e.toEmbedding]
  congr 1
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq, exists_eq_right]
  exact and_congr_right (h x)

private theorem transport_exists_mem {U W : Type*} (e : U ≃ W) (S : Finset U) (p : U → Prop) (q : W → Prop)
    (h : ∀ x ∈ S, q (e x) ↔ p x) : (∃ y ∈ S.map e.toEmbedding, q y) ↔ ∃ x ∈ S, p x := by
  constructor
  · rintro ⟨y, hy, hQ⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact ⟨x, hx, (h x hx).mp hQ⟩
  · rintro ⟨x, hx, hP⟩
    exact ⟨e x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, (h x hx).mpr hP⟩

set_option maxHeartbeats 1400000 in
/-- The initial arm tests use the same physical lifting, anchors, and
same-phase clearance comparisons after the canonical relinking. -/
theorem canonicalFibreInitialArmBad_iff (x y : Torus b.side) (z : Z) (p : s.FreezeArm) (ξ : Torus b.side) :
    ((J).context (obs' x y z)).initialArmBad (retag p, ξ) ↔
      ((H).context (obs x y z)).initialArmBad (p, ξ) := by
  let C := (H).context (obs x y z)
  let C' := (J).context (obs' x y z)
  have hPos (q : s.PhysicalFreezeVertex) (hq : q ∈ s.physicalFreezeAnchorVertices) :
      (s').physicalFreezeVertex (obs' x y z) (eV q) = s.physicalFreezeVertex (obs x y z) q := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact s.canonicalFibreFreezeVertex_exposed_eq D t hFree hFrozen hSelected a c fill x y z
      (if i.2 then armStart s i else armEnd s i)
  have hNeighbor (q : s.PhysicalFreezeVertex) (hq : q ∈ s.physicalFreezeAnchorVertices) :
      C'.anchorNeighbor (retag p) (eV q) ↔ C.anchorNeighbor p q := by
    change ((s').physicalFreezeVertexPhase ((s').physicalFreezeAnchor (eA p.1)) = (s').physicalFreezeVertexPhase (eV q) ∧
      torusDistance b.side (openArmPhysicalAnchor b.side p) ((s').physicalFreezeVertex (obs' x y z) (eV q)) ≤ 50 * r) ↔ _
    rw [← s.canonicalFibreFreezeVertexEquiv_anchor D hFree a c p.1, s.canonicalFibreFreezeVertexPhase_eq D hFree a c,
      s.canonicalFibreFreezeVertexPhase_eq D hFree a c, hPos q hq]
    rfl
  have hClose (q : s.PhysicalFreezeVertex) (hq : q ∈ s.physicalFreezeAnchorVertices) :
      C'.anchorTooClose (retag p) (eV q) ↔ C.anchorTooClose p q := by
    change ((((s').physicalFreezeAnchor (eA p.1) ≠ eV q) ∧
      (s').physicalFreezeVertexPhase ((s').physicalFreezeAnchor (eA p.1)) = (s').physicalFreezeVertexPhase (eV q)) ∧
      torusDistance b.side (openArmPhysicalAnchor b.side p) ((s').physicalFreezeVertex (obs' x y z) (eV q)) ≤ clearance) ↔ _
    rw [← s.canonicalFibreFreezeVertexEquiv_anchor D hFree a c p.1, s.canonicalFibreFreezeVertexPhase_eq D hFree a c,
      s.canonicalFibreFreezeVertexPhase_eq D hFree a c, hPos q hq, (eV).injective.ne_iff]
    rfl
  have hCount : ((s').physicalFreezeAnchorVertices.filter (C'.anchorNeighbor (retag p))).card =
      (s.physicalFreezeAnchorVertices.filter (C.anchorNeighbor p)).card := by
    rw [← s.canonicalFibreFreezeAnchorVertices_map D hFree a c]
    exact transport_filter_card eV _ _ _ hNeighbor
  have hExists : (∃ q ∈ (s').physicalFreezeAnchorVertices, C'.anchorTooClose (retag p) q) ↔
      ∃ q ∈ s.physicalFreezeAnchorVertices, C.anchorTooClose p q := by
    rw [← s.canonicalFibreFreezeAnchorVertices_map D hFree a c]
    exact transport_exists_mem eV _ _ _ hClose
  change (C'.armIrregular (retag p) ∨ C'.armUnconfined (retag p) ∨ C'.endpointFar (retag p) ξ ∨ cap < ((s').physicalFreezeAnchorVertices.filter (C'.anchorNeighbor (retag p))).card ∨
      (∃ q ∈ (s').physicalFreezeAnchorVertices, C'.anchorTooClose (retag p) q)) ↔
    (C.armIrregular p ∨ C.armUnconfined p ∨ C.endpointFar p ξ ∨ cap < (s.physicalFreezeAnchorVertices.filter (C.anchorNeighbor p)).card ∨
      (∃ q ∈ s.physicalFreezeAnchorVertices, C.anchorTooClose p q))
  rw [hCount, hExists]
  rfl

set_option maxHeartbeats 1800000 in
/-- The later tests of the same lifted trajectory against the already
frozen bath are equivalent under the physical relinking of vertices and pieces. -/
theorem canonicalFibreLaterArmBad_iff (x y : Torus b.side) (z : Z) (G : Finset s.Active) (hG : G ⊆ F)
    (i : s.Active) (d : Fin 2) (p : s.FreezeArm) (ξ : Torus b.side) :
    let u := obs x y z
    let u' := obs' x y z
    ((J).context u').laterArmBad (openArmFrozenPieceIds (J).layout G u'.2) (openArmFrozenVertexIds (J).layout G u'.2)
      (eI i) d (retag p, ξ) ↔
      ((H).context u).laterArmBad (openArmFrozenPieceIds (H).layout G u.2) (openArmFrozenVertexIds (H).layout G u.2) i d (p, ξ) := by
  intro u u'
  let C := (H).context u
  let C' := (J).context u'
  let S := openArmFrozenPieceIds (H).layout G u.2
  let S' := openArmFrozenPieceIds (J).layout G u'.2
  let T := openArmFrozenVertexIds (H).layout G u.2
  let T' := openArmFrozenVertexIds (J).layout G u'.2
  have hS : S.map (eP).toEmbedding = S' :=
    s.canonicalFibreFrozenPieceIds_map D t hFree hFrozen a c r reg clearance cap visitors G hG u.2 u'.2
  have hT : T.map (eV).toEmbedding = T' :=
    s.canonicalFibreFrozenVertexIds_map D t hFree hFrozen a c r reg clearance cap visitors G hG u.2 u'.2
  have hVisit (q : s.PhysicalFreezePiece) (hq : q ∈ S) : C'.visits (retag p) (eP q) ↔ C.visits p q := by
    have hRead := s.canonicalFibreFreezePath_frozen_eq D t hFree hFrozen hSelected a c r reg clearance cap visitors fill x y z G hG q hq
    change (∃ ℓ ∈ Icc 0 s.halfTime.val, torusDistance b.side (openArmPhysicalAnchor b.side p)
      (localTorusPositionProject b.side ((s').physicalFreezePath u' (eP q) (openArmElapsedClock s.halfTime.val ℓ))) < 12 * r) ↔ _
    rw [show (s').physicalFreezePath u' (eP q) = s.physicalFreezePath u q from hRead]
    rfl
  have hReg (q : s.PhysicalFreezePiece) (hq : q ∈ S) : C'.pieceIrregular (eP q) ↔ C.pieceIrregular q := by
    have hRead := s.canonicalFibreFreezePath_frozen_eq D t hFree hFrozen hSelected a c r reg clearance cap visitors fill x y z G hG q hq
    change (¬ MarkedSegment.RegularPiece reg
      (fun ℓ ↦ (WithLp.toLp 2 ((s').physicalFreezePath u' (eP q) (openArmElapsedClock s.halfTime.val ℓ)) : Position))
      (Icc 0 s.halfTime.val)) ↔ _
    rw [show (s').physicalFreezePath u' (eP q) = s.physicalFreezePath u q from hRead]
    rfl
  have hClose (q : s.PhysicalFreezeVertex) (hq : q ∈ T) :
      C'.frozenVertexTooClose (eI i) d (retag p, ξ) (eV q) ↔ C.frozenVertexTooClose i d (p, ξ) q := by
    have hPos := s.canonicalFibreFreezeVertex_frozen_eq D t hFree hFrozen hSelected a c r reg clearance cap visitors fill x y z G hG q hq
    change ((((s').physicalFreezeAnchor (eA p.1) ≠ eV q ∧
      (s').physicalFreezeVertexPhase ((s').physicalFreezeAnchor (eA p.1)) = (s').physicalFreezeVertexPhase (eV q)) ∧
      torusDistance b.side (openArmPhysicalAnchor b.side p) ((s').physicalFreezeVertex u' (eV q)) ≤ clearance) ∨
      (((s').physicalFreezeMark (eI i) d ≠ eV q ∧ 0 = (s').physicalFreezeVertexPhase (eV q)) ∧
      torusDistance b.side ξ ((s').physicalFreezeVertex u' (eV q)) ≤ clearance)) ↔ _
    rw [← s.canonicalFibreFreezeVertexEquiv_anchor D hFree a c p.1, ← s.canonicalFibreFreezeVertexEquiv_mark D hFree a c i d,
      s.canonicalFibreFreezeVertexPhase_eq D hFree a c, s.canonicalFibreFreezeVertexPhase_eq D hFree a c,
      (eV).injective.ne_iff, (eV).injective.ne_iff, show (s').physicalFreezeVertex u' (eV q) = s.physicalFreezeVertex u q from hPos]
    rfl
  change C'.laterArmBad S' T' (eI i) d (retag p, ξ) ↔ C.laterArmBad S T i d (p, ξ)
  unfold OpenArmFreezeContext.laterArmBad
  rw [← hS, ← hT, transport_filter_card eP S _ _ hVisit,
    transport_exists_mem eP S _ _ (fun q hq ↦ and_congr (hVisit q hq) (hReg q hq)),
    transport_exists_mem eV T _ _ hClose]
  rfl

/-- The exact surviving arm tests are preserved whenever the physical
trajectory is retagged and the proposed endpoint is attached by name. -/
theorem canonicalFibreArmPass_iff (x y : Torus b.side) (z : Z)
    (i : s.Active) (d : Fin 2) (p : s.FreezeArm) (ξ : Torus b.side) :
    ((J).context (obs' x y z)).ArmPass F (obs' x y z).2 (eI i) d (retag p, ξ) ↔
      ((H).context (obs x y z)).ArmPass F (obs x y z).2 i d (p, ξ) :=
  and_congr (not_congr (s.canonicalFibreInitialArmBad_iff D t hFree hFrozen hSelected a c r reg clearance cap visitors fill x y z p ξ))
    (not_congr (s.canonicalFibreLaterArmBad_iff D t hFree hFrozen hSelected a c r reg clearance cap visitors fill x y z F (fun _ h ↦ h) i d p ξ))

set_option maxHeartbeats 1400000 in
/-- The actual permitted arm set in the crossed branch is the physical
test on the shared recorded geometry evaluated at the assigned mark. -/
theorem canonicalFibreOpenRootAllowedArm_iff (x y : Torus b.side) (z : Z)
    (j : RemainingArm F) (p : s.FreezeArm) :
    let i := (eI).symm j.val.1
    retag p ∈ ((s').openRootPhysicalFreezeGeometry (t').root x r reg clearance cap visitors fill).allowedArms
        Finset.univ F ((s').openRootPhysicalFreezeEnds (t').root x y) fill (L z) j ↔
      ((H).context (obs x y z)).ArmPass F (obs x y z).2 i j.val.2
        (p, s.openRootPhysicalFreezeEnds t.root x y z.1 i j.val.2) := by
  intro i
  change (j.val.1 ∈ Finset.univ → ((J).context (obs' x y z)).ArmPass F (obs' x y z).2 j.val.1 j.val.2
    (retag p, (s').openRootPhysicalFreezeEnds (t').root x y (L z).1 j.val.1 j.val.2)) ↔ _
  simp only [Finset.mem_univ, true_implies]
  have hName : eI i = j.val.1 := (eI).apply_symm_apply _
  have hEnd := s.canonicalFibreOpenRootPhysicalFreezeEnds_eq D t hFree hFrozen hSelected a c x y z i j.val.2
  rw [hName] at hEnd
  rw [hEnd, ← hName]
  exact s.canonicalFibreArmPass_iff D t hFree hFrozen hSelected a c r reg clearance cap visitors fill x y z i j.val.2 p _

end
end BoseEinstein.OpenArmWholePeriodStitch
