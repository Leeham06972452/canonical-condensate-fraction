import BoseEinstein.OpenArmWholePeriodCanonicalFreezeHistory

/-! Physical within-arm and between-arm interactions under whole-period relinking. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private freezePieceOwner readFreezePiece freezeHalfPiece from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private dropExteriorLifts from BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw
open private attachFreezeRecord from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private canonicalFibrePhysicalArmEquiv_eq_of_frozen canonicalFibrePhysicalArmEquiv_mem_frozen_iff
  canonicalFibrePieceSlot edgeIndex_canonicalFibrePieceSlot canonicalFibrePieceSlot_read_frozen
  from BoseEinstein.OpenArmWholePeriodCanonicalFrozenInteraction

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "t'" => s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
local notation "eA" => s.canonicalFibrePhysicalArmEquiv D a c hFree
local notation "L" => s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "R" => RemainingArm F
local notation "slot" => canonicalFibrePieceSlot s D hFree a c
local notation "retag" => s.canonicalFibreRetagArm D hFree a c

private def canonicalFibreArmNameEquiv : s.Active × Fin 2 ≃ (s').Active × Fin 2 :=
  s.freezeArmIndex.trans ((eA).trans (s').freezeArmIndex.symm)

/-- Follow a surviving physical arm from its old name to its new name. -/
def canonicalFibreSurvivorEquiv : R ≃ RemainingArm ((t').frozen) :=
  Equiv.subtypeEquiv (s.canonicalFibreArmNameEquiv D hFree a c) (fun j ↦
    not_congr (canonicalFibrePhysicalArmEquiv_mem_frozen_iff s D t hFree hFrozen a c (s.freezeArmIndex j)).symm)

local notation "eR" => s.canonicalFibreSurvivorEquiv D t hFree hFrozen hSelected a c

theorem canonicalFibreSurvivorEquiv_arm (j : R) : (s').freezeArmIndex (eR j).val = eA (s.freezeArmIndex j.val) :=
  ((s').freezeArmIndex).apply_symm_apply _

private theorem canonicalFibrePhysicalArmEquiv_side (j : s.Arm) : (eA j).2 = j.2 := by
  rcases j with ⟨i, d⟩
  cases d <;> rfl

private theorem canonicalFibreFreezeHalfPiece_retag (j : s.Arm) (i : Fin (s.lengths.length + 1)) (u : s.FreezeArm) :
    freezeHalfPiece (s') (eA j, i) (retag u) = freezeHalfPiece s (j, i) u := by
  unfold freezeHalfPiece chronologicalFreezeArm
  rw [s.canonicalFibrePhysicalArmEquiv_side D hFree a c j]
  rfl

private theorem canonicalFibrePieceSlot_owner (p : (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior) :
    freezePieceOwner (s') F (slot p) = (freezePieceOwner s F p).map eR := by
  rcases p with ⟨j, i⟩ | q
  · let l := s.freezeArmIndex.symm j
    let l' := (s').freezeArmIndex.symm (eA j)
    have hm : l'.1 ∈ F ↔ l.1 ∈ F := canonicalFibrePhysicalArmEquiv_mem_frozen_iff s D t hFree hFrozen a c j
    change freezePieceOwner (s') F (.inl (eA j, i)) = _
    unfold freezePieceOwner
    dsimp only
    by_cases h : l.1 ∈ F
    · erw [dite_eq_left h, dite_eq_left (hm.mpr h)]
      rfl
    · erw [dite_eq_right h, dite_eq_right (fun he ↦ h (hm.mp he))]
      simp only [Option.map_some]
      congr 1
      apply Subtype.ext
      change l' = (s').freezeArmIndex.symm (eA (s.freezeArmIndex l))
      rw [show s.freezeArmIndex l = j from s.freezeArmIndex.apply_symm_apply j]
  · rfl

private def fibreReadArm {X Y : Type*} (w : X → Y) : Option X → Unit ⊕ Y
  | none => .inl ()
  | some j => .inr (w j)

private theorem fibreReadArm_eq {X Y : Type*} (w : X → Y) (o : Option X) :
    fibreReadArm w o = (match o with | none => .inl () | some j => .inr (w j)) := by cases o <;> rfl

private theorem canonicalFibrePieceSlot_read (p : (s.Arm × Fin (s.lengths.length + 1)) ⊕ s.Exterior)
    (x y : Torus b.side) (z : Z) (w : R → s.FreezeArm) :
    let l := freezePieceOwner s F p
    let l' := freezePieceOwner (s') F (slot p)
    readFreezePiece (s') F (slot p) (dropExteriorLifts (s') F (attachFreezeRecord (s') (t').root y F (L z)),
      fibreReadArm (fun j ↦ retag (w ((eR).symm j))) l') =
      readFreezePiece s F p (dropExteriorLifts s F (attachFreezeRecord s t.root x F z),
        fibreReadArm w l) := by
  intro l l'
  have hL : l' = l.map eR := s.canonicalFibrePieceSlot_owner D t hFree hFrozen hSelected a c p
  rw [hL]
  cases hl : l with
  | none =>
    dsimp only [Option.map_none, fibreReadArm]
    exact canonicalFibrePieceSlot_read_frozen s D t hFree hFrozen hSelected a c p hl x y z
  | some j =>
    simp only [Option.map_some, fibreReadArm, Equiv.symm_apply_apply]
    rcases p with ⟨d, i⟩ | q
    · have hNF : d.1 ∉ F := by
        intro hF
        have hNone : freezePieceOwner s F (.inl (d, i)) = none := by
          change (if h : d.1 ∈ F then none else some (⟨s.freezeArmIndex.symm d, h⟩ : R)) = none
          rw [dite_eq_left hF]
        change freezePieceOwner s F (.inl (d, i)) = some j at hl
        rw [hNone] at hl
        cases hl
      have hNF' : (eA d).1 ∉ F := fun h ↦ hNF ((canonicalFibrePhysicalArmEquiv_mem_frozen_iff s D t hFree hFrozen a c d).mp h)
      change readFreezePiece (s') F (.inl (eA d, i)) (_, .inr (retag (w j))) = _
      unfold readFreezePiece
      dsimp only
      erw [dite_eq_right hNF, dite_eq_right hNF']
      exact s.canonicalFibreFreezeHalfPiece_retag D hFree a c d i (w j)
    · have hNone : (none : Option R) = some j := hl
      cases hNone

set_option maxHeartbeats 1600000 in
/-- Each original physical half-period comparison sees the same two
trajectories. The surviving ownership labels follow the arm equivalence. -/
theorem canonicalFibreFreezeHalfPieces_path_owner (d : Bool) (x y : Torus b.side) (z : Z) (w : R → s.FreezeArm)
    (i : Fin b.particles) (u : Unit) :
    let p := dropExteriorLifts s F (attachFreezeRecord s t.root x F z)
    let p' := dropExteriorLifts (s') F (attachFreezeRecord (s') (t').root y F (L z))
    let H := s.physicalFreezeHalfPieces F d
    let J := (s').physicalFreezeHalfPieces F d
    J.owner i u = (H.owner i u).map eR ∧ J.path i u p' (fun j ↦ retag (w ((eR).symm j))) = H.path i u p w := by
  intro p p' H J
  have hSlot : (s').edgeIndex.symm (d, i) = slot (s.edgeIndex.symm (d, i)) := by
    apply (s').edgeIndex.injective
    rw [Equiv.apply_symm_apply, edgeIndex_canonicalFibrePieceSlot s D hFree a c, Equiv.apply_symm_apply]
  constructor
  · change freezePieceOwner (s') F ((s').edgeIndex.symm (d, i)) = _
    rw [hSlot]
    exact s.canonicalFibrePieceSlot_owner D t hFree hFrozen hSelected a c _
  · unfold PhysicalPieces.path
    simp only [H, J, physicalFreezeHalfPieces, hSlot]
    have h := s.canonicalFibrePieceSlot_read D t hFree hFrozen hSelected a c (s.edgeIndex.symm (d, i)) x y z w
    dsimp only at h
    erw [fibreReadArm_eq, fibreReadArm_eq] at h
    cases hOld : freezePieceOwner s F (s.edgeIndex.symm (d, i)) <;>
      cases hNew : freezePieceOwner (s') F (slot (s.edgeIndex.symm (d, i))) <;>
      simpa only [p, p', hOld, hNew] using h

set_option maxHeartbeats 1600000 in
/-- The original half-period interaction factor in any ownership class
is preserved by the anchored survivor transport. -/
theorem canonicalFibreFreezeHalfFactor_eq (v : Interaction) (d : Bool) (x y : Torus b.side) (z : Z)
    (w : R → s.FreezeArm) (j : Unit ⊕ (R ⊕ Sym2 R)) :
    let p := dropExteriorLifts s F (attachFreezeRecord s t.root x F z)
    let p' := dropExteriorLifts (s') F (attachFreezeRecord (s') (t').root y F (L z))
    (s').freezeHalfFactor F d v (Sum.map id (Sum.map eR (Sym2.map eR)) j) p'
      (fun j ↦ retag (w ((eR).symm j))) = s.freezeHalfFactor F d v j p w := by
  intro p p'
  let H := s.physicalFreezeHalfPieces F d
  let J := (s').physicalFreezeHalfPieces F d
  let w' : R → (s').FreezeArm := fun j ↦ retag (w ((eR).symm j))
  let E : Unit ⊕ (R ⊕ Sym2 R) → Unit ⊕ (R ⊕ Sym2 R) := Sum.map id (Sum.map eR (Sym2.map eR))
  have hInj : Function.Injective E := Sum.map_injective.mpr ⟨Function.injective_id,
    Sum.map_injective.mpr ⟨(eR).injective, Sym2.map.injective (eR).injective⟩⟩
  have hPiece i u := s.canonicalFibreFreezeHalfPieces_path_owner D t hFree hFrozen hSelected a c d x y z w i u
  change J.factor subperiodArmInterval v s.halfTime.val (E j) p' w' = H.factor subperiodArmInterval v s.halfTime.val j p w
  unfold PhysicalPieces.factor
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hOwn : J.comparisonOwner e = E (H.comparisonOwner e) := by
    unfold PhysicalPieces.comparisonOwner
    rw [(hPiece e.1 e.2.2.1).1, (hPiece e.2.1.val e.2.2.2).1]
    dsimp only [H, E]
    generalize (s.physicalFreezeHalfPieces F d).owner e.1 e.2.2.1 = l
    generalize (s.physicalFreezeHalfPieces F d).owner e.2.1.val e.2.2.2 = r
    cases l <;> cases r <;> simp [openArmCutComparisonOwner]
    all_goals try rfl
    rename_i i j
    by_cases h : i = j
    · erw [ite_eq_left h, ite_eq_left (congrArg eR h)]
      rfl
    · erw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((eR).injective h'))]
      rfl
  have hEq : J.comparisonOwner e = E j ↔ H.comparisonOwner e = j := by rw [hOwn]; exact ⟨fun h ↦ hInj h, congrArg E⟩
  by_cases h : H.comparisonOwner e = j
  · rw [ite_eq_left h, ite_eq_left (hEq.mpr h)]
    unfold PhysicalPieces.comparison
    have hLeft : J.path e.1 e.2.2.1 p' w' = H.path e.1 e.2.2.1 p w := (hPiece e.1 e.2.2.1).2
    have hRight : J.path e.2.1.val e.2.2.2 p' w' = H.path e.2.1.val e.2.2.2 p w := (hPiece e.2.1.val e.2.2.2).2
    rw [hLeft, hRight]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hEq.mp h'))]

/-- The complete physical unary interaction of a surviving lifted arm
depends on the observed bath and its anchored trajectory. -/
theorem canonicalFibreOpenRootFreezeUnaryDensity_eq (v : Interaction) (x y : Torus b.side) (z : Z)
    (j : R) (p : s.FreezeArm) :
    (s').openRootFreezeUnaryDensity (t').root v y F (eR j) (L z, retag p) =
      s.openRootFreezeUnaryDensity t.root v x F j (z, p) := by
  unfold openRootFreezeUnaryDensity physicalFreezeUnaryDensity freezeIndividualDensity
  exact congrArg₂ (· * ·)
    (s.canonicalFibreFreezeHalfFactor_eq D t hFree hFrozen hSelected a c v true x y z (fun _ ↦ p) (.inr (.inl j)))
    (s.canonicalFibreFreezeHalfFactor_eq D t hFree hFrozen hSelected a c v false x y z (fun _ ↦ p) (.inr (.inl j)))

/-- The pair deficit between two anchored surviving paths is exactly
the transported physical deficit after assignment relinking. -/
theorem canonicalFibreFreezeMutualDeficit_eq (v : Interaction) (x y : Torus b.side) (z : Z)
    (e : s.MutualEdge F) (w : R → s.FreezeArm) :
    (s').freezeMutualDeficit F v (Sym2.map eR e) (fun j ↦ retag (w ((eR).symm j.val))) =
      s.freezeMutualDeficit F v e (fun j ↦ w j.val) := by
  let p := dropExteriorLifts s F (attachFreezeRecord s t.root x F z)
  let p' := dropExteriorLifts (s') F (attachFreezeRecord (s') (t').root y F (L z))
  let w' : R → (s').FreezeArm := fun j ↦ retag (w ((eR).symm j))
  let e' := Sym2.map eR e
  have h := congrArg₂ (· * ·)
    (s.canonicalFibreFreezeHalfFactor_eq D t hFree hFrozen hSelected a c v true x y z w (.inr (.inr e)))
    (s.canonicalFibreFreezeHalfFactor_eq D t hFree hFrozen hSelected a c v false x y z w (.inr (.inr e)))
  change (s').freezeHalfFactor F true v (.inr (.inr e')) p' w' *
    (s').freezeHalfFactor F false v (.inr (.inr e')) p' w' =
    s.freezeHalfFactor F true v (.inr (.inr e)) p w * s.freezeHalfFactor F false v (.inr (.inr e)) p w at h
  erw [(s').freezeHalfFactors_mutual_eq_complement F v e' p' w', s.freezeHalfFactors_mutual_eq_complement F v e p w] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr ((s').freezeMutualDeficit_mem_Icc F v e' _).2),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (s.freezeMutualDeficit_mem_Icc F v e _).2)] at h'
  exact sub_right_injective h'

end
end BoseEinstein.OpenArmWholePeriodStitch
