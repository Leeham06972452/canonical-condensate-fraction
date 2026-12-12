import BoseEinstein.SparseProbeWarmDirectBathUnion

/-! The old half path starting at an anchor is part of the removed segment. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener

open private SparseWarmPiece sparseWarmPieceSlot mem_range_sparseWarmPieceSlot
  from BoseEinstein.SparseProbeWarmSelfContactUnion
open private sparseWholePeriod_armSlot_phase from BoseEinstein.SparseProbePhysicalArmPhases
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect

noncomputable section

namespace OpenArmWholePeriodStitch
variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The bath phase only depends on the arm number and half-piece parity. -/
theorem sparseWholePeriod_warmPieceSlot_phase [Subsingleton s.Active] (root : s.Active)
    (d : Fin 2) (h : Fin (s.lengths.length + 1)) :
    (sparseWarmPieceSlot s root (d, h)).1 =
      decide ((if d = 0 then h.val else halfPieces k + h.val) % 2 ≠ 0) := by
  unfold sparseWarmPieceSlot
  rw [sparseWholePeriod_armSlot_phase s]
  fin_cases d <;> rfl

/-- The half-piece adjacent to the outer pin of each arm. -/
def sparseWholePeriodAnchorPiece (d : Fin 2) : SparseWarmPiece s :=
  (d, if d = 0 then 0 else Fin.last s.lengths.length)

end OpenArmWholePeriodStitch

instance sparseWholePeriodStitch_subsingletonActive (b : Box) (T : Temperature) (k : ℕ)
    (σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength σ root) :
    Subsingleton (sparseWholePeriodStitch b T k σ root hLong).Active where
  allEq a c := Subtype.ext ((Finset.mem_singleton.mp a.property).trans (Finset.mem_singleton.mp c.property).symm)

/-- The old half path starting at the anchor is the first or last
replaced physical slot of the old segment. -/
theorem sparseWholePeriod_anchorPiece_slot (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength old.1 root) (d : Fin 2) :
    let s := sparseWholePeriodStitch b T k old.1 root hLong
    let a := sparseWholePeriodActiveRoot b T k old.1 root hLong
    sparseWarmPieceSlot s a (s.sparseWholePeriodAnchorPiece d) =
      (decide (d = 1), sparseProbeWarmAnchorLabel b k d old root) := by
  intro s a
  have hClosure : s.closure = old.1 := by
    change (Equiv.refl (Fin b.particles)).symm * old.1 = old.1
    rw [Equiv.refl_symm]
    exact one_mul _
  unfold sparseWarmPieceSlot
  rw [s.edgeIndex_arm]
  unfold wholePeriodChronologicalArmSlot
  fin_cases d
  · change wholePeriodPieceSlot s.closure k root (2 * 0) =
      (false, wholePeriodCenteredStart old.1 k root)
    rw [hClosure, wholePeriodPieceSlot_even_centeredStart, pow_zero, Equiv.Perm.one_apply]
  · have hLast : s.lengths.length = halfPieces k - 1 := by
      have h := s.pieceCount
      have hK : 0 < halfPieces k := by unfold halfPieces; omega
      omega
    change wholePeriodPieceSlot s.closure k root (halfPieces k + s.lengths.length) =
      (true, (((old.1 ^ halfPieces k) * wholePeriodCenteredStart old.1 k) root))
    have hN : 0 < halfPieces k := by unfold halfPieces; omega
    rw [hClosure, hLast, show halfPieces k + (halfPieces k - 1) = 2 * (halfPieces k - 1) + 1 by omega,
      wholePeriodPieceSlot_odd_centeredStart, Equiv.Perm.mul_apply,
      show halfPieces k = (halfPieces k - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
    simp

/-- Every exterior label in the anchor's physical phase differs from
the old label at the anchor. -/
theorem sparseWholePeriod_anchorBath_label_ne (b : Box) (T : Temperature) (k : ℕ)
    (old : CanonicalLoopSample b) (root : Fin b.particles)
    (hLong : halfPieces k < rootedCycleLength old.1 root) (d : Fin 2) (i : Fin b.particles)
    (hExterior : (decide (d = 1), i) ∈ (sparseWholePeriodStitch b T k old.1 root hLong).Exterior) :
    i ≠ sparseProbeWarmAnchorLabel b k d old root := by
  let s := sparseWholePeriodStitch b T k old.1 root hLong
  let a := sparseWholePeriodActiveRoot b T k old.1 root hLong
  intro hEq
  have hNot := (mem_range_sparseWarmPieceSlot s a (sparseWarmPieceSlot s a (s.sparseWholePeriodAnchorPiece d))).mp
    ⟨s.sparseWholePeriodAnchorPiece d, rfl⟩
  rw [sparseWholePeriod_anchorPiece_slot b T k old root hLong d] at hNot
  exact hNot (hEq ▸ hExterior)

end
end BoseEinstein
