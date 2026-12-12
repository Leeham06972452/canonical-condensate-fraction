import BoseEinstein.OpenArmWholePeriodJointVolume
import BoseEinstein.OpenArmPinnedFlatFin

/-! # Matching the canonical slots to chronological arm chains -/

namespace BoseEinstein.MarkedSegment

noncomputable section

variable {ι : Type*}

private def chronologicalArmIndex (h : ℕ) : Bool × Fin h ≃ Bool × Fin h where
  toFun p := (p.1, if p.1 then p.2 else p.2.rev)
  invFun p := (p.1, if p.1 then p.2 else p.2.rev)
  left_inv p := by rcases p with ⟨c, i⟩; cases c <;> simp
  right_inv p := by rcases p with ⟨c, i⟩; cases c <;> simp

/-- Chronological order of the elementary paths in each arm. -/
def wholePeriodChronologicalArmSlot (σ : Equiv.Perm ι) (k : ℕ) (active : Set ι)
    (p : active × Bool) (i : Fin (halfPieces k)) : Bool × ι :=
  wholePeriodPieceSlot σ k p.1.val (if p.2 then i.val else halfPieces k + i.val)

theorem wholePeriodChronologicalArmSlot_eq (σ : Equiv.Perm ι) (k : ℕ) (active : Set ι)
    (p : active × Bool) (i : Fin (halfPieces k)) :
    wholePeriodArmSlot σ k active (p.1, chronologicalArmIndex (halfPieces k) (p.2, i)) =
      wholePeriodChronologicalArmSlot σ k active p i := by
  rcases p with ⟨x, c⟩
  cases c with
  | true => rfl
  | false =>
      change wholePeriodPieceSlot σ k x.val (2 * halfPieces k - 1 - (i.rev : ℕ)) =
        wholePeriodPieceSlot σ k x.val (halfPieces k + i.val)
      have hi := i.isLt
      have hr : (i.rev : ℕ) = halfPieces k - (i.val + 1) := rfl
      rw [hr]
      congr 1
      omega

/-- The chronological chain slots of all eligible arms together with
the remaining exterior slots. -/
def wholePeriodChronologicalEdges {σ : Equiv.Perm ι} {k : ℕ} {mark : ι → Bool} {active : Set ι}
    (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x) :
    ((active × Bool) × Fin (halfPieces k)) ⊕ wholePeriodExteriorSlots σ k active ≃ Bool × ι :=
  ((Equiv.prodAssoc active Bool (Fin (halfPieces k))).trans
    ((Equiv.refl active).prodCongr (chronologicalArmIndex (halfPieces k)))).sumCongr (.refl _) |>.trans
      (wholePeriodExtractSlots hActive)

@[simp] theorem wholePeriodChronologicalEdges_arm {σ : Equiv.Perm ι} {k : ℕ}
    {mark : ι → Bool} {active : Set ι} (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x)
    (a : active × Bool) (i : Fin (halfPieces k)) :
    wholePeriodChronologicalEdges hActive (.inl (a, i)) = wholePeriodChronologicalArmSlot σ k active a i :=
  wholePeriodChronologicalArmSlot_eq σ k active a i

@[simp] theorem wholePeriodChronologicalEdges_exterior {σ : Equiv.Perm ι} {k : ℕ}
    {mark : ι → Bool} {active : Set ι} (hActive : ∀ x ∈ active, Eligible σ (halfPieces k) mark x)
    (q : wholePeriodExteriorSlots σ k active) :
    wholePeriodChronologicalEdges hActive (.inr q) = q.val := rfl

private theorem wholePeriodPieceSlot_mem_armRange (σ : Equiv.Perm ι) (k : ℕ) (active : Set ι)
    (x : active) (n : ℕ) (hn : n < 2 * halfPieces k) :
    wholePeriodPieceSlot σ k x.val n ∈ Set.range (wholePeriodArmSlot σ k active) := by
  obtain ⟨p, hp⟩ := (wholeArmPieceIndex_bijective k).2 ⟨n, hn⟩
  exact ⟨(x, p), congrArg (fun i : Fin (2 * halfPieces k) ↦ wholePeriodPieceSlot σ k x.val i.val) hp⟩

/-- An exterior slot has no strict arm-internal endpoint on either side. -/
theorem wholePeriodExteriorEdge_exposedVertices (σ : Equiv.Perm ι) (k : ℕ) (active : Set ι)
    (s : wholePeriodExteriorSlots σ k active) :
    (originalWholePeriodEdge σ s.val).1 ∈ wholePeriodArmJointComplement σ k active ∧
      (originalWholePeriodEdge σ s.val).2 ∈ wholePeriodArmJointComplement σ k active := by
  constructor
  · change s.val ∉ Set.range (wholePeriodArmJointAddress σ k active)
    rintro ⟨⟨x, c, i⟩, h⟩
    let n := if c then i.val + 1 else halfPieces k + i.val + 1
    have hi := i.isLt
    have hn : n < 2 * halfPieces k := by dsimp [n]; split <;> omega
    exact s.property (h ▸ wholePeriodPieceSlot_mem_armRange σ k active x n hn)
  · rintro ⟨⟨x, c, i⟩, h⟩
    let n := if c then i.val + 1 else halfPieces k + i.val + 1
    have hi := i.isLt
    have hn : 0 < n ∧ n < 2 * halfPieces k := by dsimp [n]; split <;> omega
    have hNext : (originalWholePeriodEdge σ (wholePeriodPieceSlot σ k x.val (n - 1))).2 =
        (originalWholePeriodEdge σ s.val).2 := by
      rw [originalWholePeriodEdge_wholePeriodPieceSlot, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact h
    have hPrev : wholePeriodPieceSlot σ k x.val (n - 1) = s.val :=
      (wholePeriodHalfStep σ (Equiv.refl ι) (Equiv.refl ι)).injective hNext
    exact s.property (hPrev ▸ wholePeriodPieceSlot_mem_armRange σ k active x (n - 1) (by omega))

end
end BoseEinstein.MarkedSegment
