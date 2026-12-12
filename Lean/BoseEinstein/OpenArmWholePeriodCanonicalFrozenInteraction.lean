import BoseEinstein.OpenArmWholePeriodCanonicalFibreClearance

/-! Transport the actual frozen interaction through the whole-period fibre. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private freezePieceOwner readFreezePiece freezeHalfPiece
  from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private dropExteriorLifts from BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw
open private attachFreezeRecord openRootFreezeRecordInteraction
  from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "t'" => s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
local notation "ρ" => s.fibreClosingRelink D a c
local notation "eA" => s.canonicalFibrePhysicalArmEquiv D a c hFree
local notation "eP" => s.canonicalFibreExteriorEquiv D a c hFree
local notation "L" => s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen

include hFrozen in
private theorem canonicalFibrePhysicalArmEquiv_eq_of_frozen (i : s.Arm) (hi : i.1 ∈ F) : eA i = i := by
  rcases i with ⟨i, d⟩
  cases d
  · rfl
  · apply Prod.ext
    · apply Subtype.ext
      change ρ i.val = i.val
      have hD := hFrozen i hi
      unfold fibreClosingRelink
      rw [Equiv.Perm.mul_apply, s.fibreIncomingLegPerm_eq_of_recorded D c _ hD, s.fibreOutgoingLegPerm_eq_of_recorded D a _ hD]
    · rfl

include hFrozen in
private theorem canonicalFibrePhysicalArmEquiv_mem_frozen_iff (i : s.Arm) : (eA i).1 ∈ F ↔ i.1 ∈ F := by
  constructor
  · intro h
    have hEq : eA (eA i) = eA i := s.canonicalFibrePhysicalArmEquiv_eq_of_frozen D t hFree hFrozen a c (eA i) h
    exact congrArg Prod.fst ((eA).injective hEq) ▸ h
  · intro h
    rw [s.canonicalFibrePhysicalArmEquiv_eq_of_frozen D t hFree hFrozen a c i h]
    exact h

private def canonicalFibrePieceSlot (p : (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior) :
    ((s').Arm × Fin ((s').lengths.length + 1)) ⊕ (s').Exterior :=
  p.elim (fun j ↦ .inl (eA j.1, j.2)) (Sum.inr ∘ eP)

local notation "slot" => s.canonicalFibrePieceSlot D hFree a c

private theorem edgeIndex_canonicalFibrePieceSlot (p : (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior) :
    (s').edgeIndex (slot p) = s.edgeIndex p := by
  rcases p with ⟨j, i⟩ | q
  · change (s').edgeIndex (.inl (eA j, i)) = s.edgeIndex (.inl (j, i))
    erw [(s').edgeIndex_arm, s.edgeIndex_arm]
    exact s.canonicalFibreStitch_armSlot D a c hFree j (i.cast s.pieceCount)
  · rfl

private theorem freezePieceOwner_arm_none_iff (u : OpenArmWholePeriodStitch b k) (F₀ : Finset u.Active)
    (j : u.Arm) (i : Fin (u.lengths.length + 1)) :
    freezePieceOwner u F₀ (.inl (j, i)) = none ↔ j.1 ∈ F₀ := by
  unfold freezePieceOwner
  dsimp only
  have hTag : (u.freezeArmIndex.symm j).1 = j.1 := rfl
  split_ifs <;> simp_all

include hFrozen in
private theorem canonicalFibrePieceSlot_is_frozen (p : (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior) :
    freezePieceOwner (s') F (slot p) = none ↔ freezePieceOwner s F p = none := by
  rcases p with ⟨j, i⟩ | q
  · change freezePieceOwner (s') F (.inl (eA j, i)) = none ↔ freezePieceOwner s F (.inl (j, i)) = none
    have h := s.canonicalFibrePhysicalArmEquiv_mem_frozen_iff D t hFree hFrozen a c j
    exact (freezePieceOwner_arm_none_iff (s') F (eA j) i).trans (h.trans (freezePieceOwner_arm_none_iff s F j i).symm)
  · rfl

private theorem canonicalFibrePieceSlot_read_frozen (p : (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior)
    (h : freezePieceOwner s F p = none) (x y : Torus b.side) (z : Z) :
    readFreezePiece (s') F (slot p) (dropExteriorLifts (s') F (attachFreezeRecord (s') (t').root y F (L z)), .inl ()) =
      readFreezePiece s F p (dropExteriorLifts s F (attachFreezeRecord s t.root x F z), .inl ()) := by
  rcases p with ⟨j, i⟩ | q
  · have hj : j.1 ∈ F := by
      by_contra hn
      change (if hh : j.1 ∈ F then none else some (⟨s.freezeArmIndex.symm j, hh⟩ : RemainingArm F)) = none at h
      rw [dite_eq_right hn] at h
      cases h
    have hE := s.canonicalFibrePhysicalArmEquiv_eq_of_frozen D t hFree hFrozen a c j hj
    change readFreezePiece (s') F (.inl (eA j, i)) _ = readFreezePiece s F (.inl (j, i)) _
    rw [hE]
    change (if hF : j.1 ∈ F then freezeHalfPiece (s') (j, i) ((L z).2 ⟨(s').freezeArmIndex.symm j, hF⟩) else _) =
      (if hF : j.1 ∈ F then freezeHalfPiece s (j, i) (z.2 ⟨s.freezeArmIndex.symm j, hF⟩) else _)
    rw [dite_eq_left hj, dite_eq_left hj]
    rfl
  · change openArmPinnedSamplePath b.side s.halfTime.val
      ((MeasurableEquiv.piCongrLeft (fun _ : (s').Exterior ↦ OpenArmPinnedSample) eP) z.1.2 (eP q)) =
        openArmPinnedSamplePath b.side s.halfTime.val (z.1.2 q)
    congr 1

set_option maxHeartbeats 1600000 in
private theorem canonicalFibreFreezeHalfFactor_frozen (v : Interaction) (fill : s.FreezeArm) (d : Bool)
    (x y : Torus b.side) (z : Z) :
    (s').freezeHalfFactor F d v (.inl ()) (dropExteriorLifts (s') F (attachFreezeRecord (s') (t').root y F (L z))) (fun _ ↦ fill) =
      s.freezeHalfFactor F d v (.inl ()) (dropExteriorLifts s F (attachFreezeRecord s t.root x F z)) (fun _ ↦ fill) := by
  let p := dropExteriorLifts s F (attachFreezeRecord s t.root x F z)
  let p' := dropExteriorLifts (s') F (attachFreezeRecord (s') (t').root y F (L z))
  let H := s.physicalFreezeHalfPieces F d
  let J := (s').physicalFreezeHalfPieces F d
  let u : RemainingArm F → s.FreezeArm := fun _ ↦ fill
  have hSlot (i : Fin b.particles) : (s').edgeIndex.symm (d, i) = slot (s.edgeIndex.symm (d, i)) := by
    apply (s').edgeIndex.injective
    rw [Equiv.apply_symm_apply, s.edgeIndex_canonicalFibrePieceSlot D hFree a c, Equiv.apply_symm_apply]
  have hOwner (i : Fin b.particles) (j : Unit) : J.owner i j = none ↔ H.owner i j = none := by
    change freezePieceOwner (s') F ((s').edgeIndex.symm (d, i)) = none ↔ freezePieceOwner s F (s.edgeIndex.symm (d, i)) = none
    rw [hSlot]
    exact s.canonicalFibrePieceSlot_is_frozen D t hFree hFrozen a c _
  have hPath (i : Fin b.particles) (j : Unit) (h : H.owner i j = none) : J.path i j p' u = H.path i j p u := by
    have h' := (hOwner i j).mpr h
    simp only [PhysicalPieces.path, h', h]
    change readFreezePiece (s') F ((s').edgeIndex.symm (d, i)) (p', .inl ()) =
      readFreezePiece s F (s.edgeIndex.symm (d, i)) (p, .inl ())
    rw [hSlot]
    exact s.canonicalFibrePieceSlot_read_frozen D t hFree hFrozen hSelected a c _ h x y z
  have hCompareNone {J₀ : Type} [DecidableEq J₀] (l r : Option J₀) :
      openArmCutComparisonOwner l r = .inl () ↔ l = none ∧ r = none := by
    cases l <;> cases r <;> simp [openArmCutComparisonOwner]
    split <;> simp
  change J.factor subperiodArmInterval v s.halfTime.val (.inl ()) p' u =
    H.factor subperiodArmInterval v s.halfTime.val (.inl ()) p u
  unfold PhysicalPieces.factor
  apply Finset.prod_congr rfl
  intro e _
  have h := and_congr (hOwner e.1 e.2.2.1) (hOwner e.2.1.val e.2.2.2)
  have hEq : J.comparisonOwner e = .inl () ↔ H.comparisonOwner e = .inl () := by
    simp only [PhysicalPieces.comparisonOwner, hCompareNone]
    exact h
  by_cases he : H.comparisonOwner e = .inl ()
  · rw [ite_eq_left he, ite_eq_left (hEq.mpr he)]
    have hNone : H.owner e.1 e.2.2.1 = none ∧ H.owner e.2.1.val e.2.2.2 = none := by
      simpa only [PhysicalPieces.comparisonOwner, hCompareNone] using he
    simp only [PhysicalPieces.comparison, hPath _ _ hNone.1, hPath _ _ hNone.2]
  · rw [ite_eq_right he, ite_eq_right (fun hJ ↦ he (hEq.mp hJ))]

/-- The actual frozen interaction is a function of the common recorded
paths. No physical path in this factor changes under the two relinkings. -/
theorem canonicalFibreOpenRootFreezeRecordInteraction_eq (v : Interaction) (fill : s.FreezeArm)
    (x y : Torus b.side) (z : Z) :
    openRootFreezeRecordInteraction (s') (t').root y v F fill (L z) =
      openRootFreezeRecordInteraction s t.root x v F fill z := by
  unfold openRootFreezeRecordInteraction
  exact congrArg₂ (· * ·)
    (s.canonicalFibreFreezeHalfFactor_frozen D t hFree hFrozen hSelected a c v fill true x y z)
    (s.canonicalFibreFreezeHalfFactor_frozen D t hFree hFrozen hSelected a c v fill false x y z)

end
end BoseEinstein.OpenArmWholePeriodStitch
