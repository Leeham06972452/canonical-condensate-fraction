import BoseEinstein.WarmTransportCrossedOrbitPieces

/-! Physical vertices are read at the same addresses throughout a warm crossing. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private armStart armEnd armVertex exteriorStart exteriorEnd
  from BoseEinstein.OpenArmWholePeriodStitchFibres
open private freezeMark_eq_rootExposed from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}
  (p : WholePeriodCanonicalRawBranch b T k) (a a' : p.Left) (c c' : p.Right)

local notation "s" => p.crossedStitch a c
local notation "s'" => p.crossedStitch a' c'
local notation "E[" h "]" => p.warmTransportCrossedOrbitLiftedEquiv a a' c c' h
local notation "exposed[" h "]" => p.warmTransportCrossedOrbitExposedEquiv a a' c c' h
local notation "exterior[" h "]" => p.warmTransportCrossedOrbitExteriorEquiv a a' c c' h

def warmTransportCrossedOrbitVertexEquiv (h : (s).closure = (s').closure) :
    (s).PhysicalFreezeVertex ≃ (s').PhysicalFreezeVertex :=
  (Equiv.refl ((s).Arm × Fin (s).lengths.length)).sumCongr exposed[h]

local notation "vertex[" h "]" => p.warmTransportCrossedOrbitVertexEquiv a a' c c' h

theorem warmTransportCrossedOrbit_physicalVertex (h : (s).closure = (s').closure)
    (z : (s).LiftedExterior) (d : (s).PhysicalFreezeRecords) (j : (s).PhysicalFreezeVertex) :
    (s').physicalFreezeVertex (E[h] z, d) (vertex[h] j) = (s).physicalFreezeVertex (z, d) j := by
  rcases j with ⟨j, i⟩ | j
  · rfl
  · exact p.warmTransportCrossedOrbit_exposed a a' c c' h z j

theorem warmTransportCrossedOrbit_vertexIndex (h : (s).closure = (s').closure)
    (j : (s).PhysicalFreezeVertex) :
    (s').physicalFreezeVertexIndex (vertex[h] j) = (s).physicalFreezeVertexIndex j := by
  rcases j with ⟨j, i⟩ | j
  · change wholePeriodArmJointVertices (s').eligible (Sum.inl ((s').jointIndex (j, i))) =
      wholePeriodArmJointVertices (s).eligible (Sum.inl ((s).jointIndex (j, i)))
    rw [wholePeriodArmJointVertices_inl, wholePeriodArmJointVertices_inl]
    change wholePeriodArmJointAddress (s').closure k (s).Active ((s).jointIndex (j, i)) =
      wholePeriodArmJointAddress (s).closure k (s).Active ((s).jointIndex (j, i))
    rw [h]
  · rfl

theorem warmTransportCrossedOrbit_vertexPhase (h : (s).closure = (s').closure)
    (j : (s).PhysicalFreezeVertex) :
    (s').physicalFreezeVertexPhase (vertex[h] j) = (s).physicalFreezeVertexPhase j :=
  congrArg (fun (j : Bool × Fin b.particles) ↦ if j.1 then (0 : Fin 3) else 1)
    (p.warmTransportCrossedOrbit_vertexIndex a a' c c' h j)

theorem warmTransportCrossedOrbit_anchorId (h : (s).closure = (s').closure) (j : (s).Arm) :
    vertex[h] ((s).physicalFreezeAnchor j) = (s').physicalFreezeAnchor j := by
  have hP (n : ℕ) : armVertex s j n = armVertex (s') j n := by
    change wholePeriodPieceSlot (s).closure k j.1.val (_ + n) =
      wholePeriodPieceSlot (s').closure k j.1.val (_ + n)
    rw [h]
    rfl
  change Sum.inr (exposed[h] (if j.2 then armStart s j else armEnd s j)) =
    Sum.inr (if j.2 then armStart (s') j else armEnd (s') j)
  apply congrArg Sum.inr
  split_ifs
  · exact Subtype.ext (hP 0)
  · exact Subtype.ext (hP (halfPieces k))

theorem warmTransportCrossedOrbit_markId (h : (s).closure = (s').closure)
    (i : (p.stitch).Active) (d : Fin 2) :
    vertex[h] ((s).physicalFreezeMark i d) = (s').physicalFreezeMark i d := by
  let j := (s).freezeArmIndex (i, d)
  have h₁ := freezeMark_eq_rootExposed s j
  have h₂ := freezeMark_eq_rootExposed (s') j
  change Sum.inr (exposed[h] (if j.2 then armEnd s j else armStart s j)) =
    Sum.inr (if j.2 then armEnd (s') j else armStart (s') j)
  exact congrArg Sum.inr ((congrArg (exposed[h]) h₁).trans ((Subtype.ext rfl).trans h₂.symm))

theorem warmTransportCrossedOrbit_exteriorStart (h : (s).closure = (s').closure) (j : (s).Exterior) :
    exposed[h] (exteriorStart s j) = exteriorStart (s') (exterior[h] j) := by
  apply Subtype.ext
  change (originalWholePeriodEdge (s).closure j.val).1 = (originalWholePeriodEdge (s').closure j.val).1
  rw [h]

theorem warmTransportCrossedOrbit_exteriorEnd (h : (s).closure = (s').closure) (j : (s).Exterior) :
    exposed[h] (exteriorEnd s j) = exteriorEnd (s') (exterior[h] j) := by
  apply Subtype.ext
  change (originalWholePeriodEdge (s).closure j.val).2 = (originalWholePeriodEdge (s').closure j.val).2
  rw [h]

private theorem map_univ_image_equiv {U U' W W' : Type*} [Fintype U] [Fintype U']
    [DecidableEq W] [DecidableEq W']
    (e : U ≃ U') (d : W ≃ W') (f : U → W) (g : U' → W') (h : ∀ u, d (f u) = g (e u)) :
    (Finset.univ.image f).map d.toEmbedding = Finset.univ.image g := by
  ext x
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨e u, (h u).symm⟩
  · rintro ⟨u', rfl⟩
    obtain ⟨u, rfl⟩ := e.surjective u'
    exact ⟨f u, ⟨u, rfl⟩, h u⟩

local notation "piece[" h "]" => p.warmTransportCrossedOrbitPieceEquiv a a' c c' h

theorem warmTransportCrossedOrbit_anchorVertices (h : (s).closure = (s').closure) :
    ((s).physicalFreezeAnchorVertices).map (vertex[h]).toEmbedding = (s').physicalFreezeAnchorVertices := by
  unfold OpenArmWholePeriodStitch.physicalFreezeAnchorVertices
  convert map_univ_image_equiv (Equiv.refl (s).Arm) (vertex[h]) (s).physicalFreezeAnchor
    (s').physicalFreezeAnchor (p.warmTransportCrossedOrbit_anchorId a a' c c' h) using 1
  ext q
  erw [Finset.mem_image]

theorem warmTransportCrossedOrbit_exteriorPieces (h : (s).closure = (s').closure) :
    ((s).physicalFreezeExteriorPieces).map (piece[h]).toEmbedding = (s').physicalFreezeExteriorPieces := by
  unfold OpenArmWholePeriodStitch.physicalFreezeExteriorPieces
  exact map_univ_image_equiv (exterior[h]) (piece[h]) Sum.inr Sum.inr (fun _ ↦ rfl)

theorem warmTransportCrossedOrbit_exteriorVertices (h : (s).closure = (s').closure) :
    ((s).physicalFreezeExteriorVertices).map (vertex[h]).toEmbedding = (s').physicalFreezeExteriorVertices := by
  unfold OpenArmWholePeriodStitch.physicalFreezeExteriorVertices
  erw [Finset.map_union]
  convert congrArg₂ (· ∪ ·)
    (map_univ_image_equiv (exterior[h]) (vertex[h]) (Sum.inr ∘ exteriorStart s) (Sum.inr ∘ exteriorStart (s'))
      (fun j ↦ congrArg Sum.inr (p.warmTransportCrossedOrbit_exteriorStart a a' c c' h j)))
    (map_univ_image_equiv (exterior[h]) (vertex[h]) (Sum.inr ∘ exteriorEnd s) (Sum.inr ∘ exteriorEnd (s'))
      (fun j ↦ congrArg Sum.inr (p.warmTransportCrossedOrbit_exteriorEnd a a' c c' h j))) using 1 <;>
    ext q <;> simp only [Finset.mem_map, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply]

theorem warmTransportCrossedOrbit_armPieces (h : (s).closure = (s').closure)
    (i : (p.stitch).Active) (d : Fin 2) :
    ((s).physicalFreezeArmPieces i d).map (piece[h]).toEmbedding = (s').physicalFreezeArmPieces i d := by
  unfold OpenArmWholePeriodStitch.physicalFreezeArmPieces
  convert map_univ_image_equiv (Equiv.refl (Fin ((s).lengths.length + 1))) (piece[h])
    (fun j ↦ Sum.inl ((s).freezeArmIndex (i, d), j)) (fun j ↦ Sum.inl ((s').freezeArmIndex (i, d), j))
    (fun _ ↦ rfl) using 1
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rfl

theorem warmTransportCrossedOrbit_armVertices (h : (s).closure = (s').closure)
    (i : (p.stitch).Active) (d : Fin 2) :
    ((s).physicalFreezeArmVertices i d).map (vertex[h]).toEmbedding = (s').physicalFreezeArmVertices i d := by
  unfold OpenArmWholePeriodStitch.physicalFreezeArmVertices
  erw [Finset.map_insert, Finset.map_insert]
  convert congrArg₂ insert (p.warmTransportCrossedOrbit_anchorId a a' c c' h ((s).freezeArmIndex (i, d)))
    (congrArg₂ insert (p.warmTransportCrossedOrbit_markId a a' c c' h i d)
      (map_univ_image_equiv (Equiv.refl (Fin (s).lengths.length)) (vertex[h])
        (fun j ↦ Sum.inl ((s).freezeArmIndex (i, d), j)) (fun j ↦ Sum.inl ((s').freezeArmIndex (i, d), j))
        (fun _ ↦ rfl))) using 1
  ext q
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  rfl

end
end BoseEinstein.WholePeriodCanonicalRawBranch
