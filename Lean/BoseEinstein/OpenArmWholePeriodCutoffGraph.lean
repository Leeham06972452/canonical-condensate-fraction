import BoseEinstein.OpenArmWholePeriodPairDeficits
import BoseEinstein.OpenArmWholePeriodPhysicalFreezeGeometry
import BoseEinstein.DeletionTransportMutualArmDeficit
import BoseEinstein.OpenArmTorusInteractionGraph

/-! # The whole-period cutoff graph at the physical anchor pins -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere MarkedSegment
open private armStart armEnd armVertex armOffset from BoseEinstein.OpenArmWholePeriodStitchFibres
open private eq_of_wholePeriodVertexAddress_eq from BoseEinstein.OpenArmWholePeriodJointVolume
open scoped ENNReal BigOperators Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

theorem physicalFreezeAnchor_index (a : s.Arm) :
    s.physicalFreezeVertexIndex (s.physicalFreezeAnchor a) = wholePeriodPieceSlot s.closure k a.1.val
      (if a.2 then 0 else 2 * halfPieces k) := by
  change wholePeriodArmJointVertices s.eligible (.inr (if a.2 then armStart s a else armEnd s a)) = _
  rw [wholePeriodArmJointVertices_inr]
  rcases a with ⟨a, c⟩
  cases c <;> simp [armStart, armEnd, armVertex, armOffset, two_mul]

theorem physicalFreezeAnchor_injective : Function.Injective s.physicalFreezeAnchor := by
  intro a c h
  have h₀ : (if a.2 then 0 else 2 * halfPieces k) ≤ 2 * halfPieces k := by split <;> omega
  have h₁ : (if c.2 then 0 else 2 * halfPieces k) ≤ 2 * halfPieces k := by split <;> omega
  have hAddr := congrArg s.physicalFreezeVertexIndex h
  rw [s.physicalFreezeAnchor_index, s.physicalFreezeAnchor_index] at hAddr
  obtain ⟨hLabel, hIndex⟩ := eq_of_wholePeriodVertexAddress_eq (s.eligible _ a.1.property)
    (s.eligible _ c.1.property) h₀ h₁ hAddr
  have hSide : a.2 = c.2 := by
    have hPositive : 0 < halfPieces k := by unfold halfPieces; omega
    cases ha : a.2 <;> cases hc : c.2 <;> simp only [ha, hc, Bool.false_eq_true, ite_false, ite_true] at hIndex ⊢ <;> omega
  exact Prod.ext (Subtype.ext hLabel) hSide

/-- Both outer anchors of the whole-period window have the same phase. -/
theorem physicalFreezeAnchor_phase (a : s.Arm) : s.physicalFreezeVertexPhase (s.physicalFreezeAnchor a) = 1 := by
  unfold physicalFreezeVertexPhase
  rw [s.physicalFreezeAnchor_index]
  have h : (wholePeriodPieceSlot s.closure k a.1.val (if a.2 then 0 else 2 * halfPieces k)).1 = false := by
    change decide ((if a.2 then 0 else 2 * halfPieces k) % 2 ≠ 0) = false
    cases a.2 <;> simp
  simp [h]

theorem physicalFreezeVertex_anchor (z : s.LiftedExterior × s.PhysicalFreezeRecords) (a : s.Arm) :
    s.physicalFreezeVertex z (s.physicalFreezeAnchor a) = (s.freezePins a z.1.1).1 0 := by
  cases ha : a.2 <;> simp only [physicalFreezeAnchor, physicalFreezeVertex, freezePins, ha, Bool.false_eq_true,
    ite_false, ite_true] <;> rfl

variable (F : Finset s.Active)

def observedFreezeAnchor (z : s.ExposedArray) (j : RemainingArm F) : Torus b.side :=
  (s.freezePins (s.freezeArmIndex j.val) z).1 0

theorem measurable_observedFreezeAnchor (j : RemainingArm F) : Measurable (fun z ↦ s.observedFreezeAnchor F z j) :=
  (measurable_pi_apply 0).comp (s.measurable_freezePins _).fst

/-- Count all distinct original eligible anchors in the physical 50r
ball. Both orientations enter the same phase count. -/
def freezeAnchorNeighbors (r : ℝ) (z : s.ExposedArray) (j : RemainingArm F) : Finset s.Arm :=
  Finset.univ.filter fun a ↦ torusDistance b.side (s.observedFreezeAnchor F z j) ((s.freezePins a z).1 0) ≤ 50 * r

def freezeCutoffEdges (r : ℝ) (cap : ℕ) (z : s.ExposedArray) : Finset (s.MutualEdge F) :=
  Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧
    torusDistance b.side (s.observedFreezeAnchor F z e.out.1) (s.observedFreezeAnchor F z e.out.2) ≤ 21 * r ∧
    (s.freezeAnchorNeighbors F r z e.out.1).card ≤ cap ∧ (s.freezeAnchorNeighbors F r z e.out.2).card ≤ cap

theorem mem_freezeCutoffEdges (r : ℝ) (cap : ℕ) (z : s.ExposedArray) (e : s.MutualEdge F) :
    e ∈ s.freezeCutoffEdges F r cap z ↔ ¬ e.IsDiag ∧
      torusDistance b.side (s.observedFreezeAnchor F z e.out.1) (s.observedFreezeAnchor F z e.out.2) ≤ 21 * r ∧
      (s.freezeAnchorNeighbors F r z e.out.1).card ≤ cap ∧ (s.freezeAnchorNeighbors F r z e.out.2).card ≤ cap := by
  simp only [freezeCutoffEdges, Finset.mem_filter, Finset.mem_univ, true_and]

theorem freezeCutoffEdges_ends_card (r : ℝ) (cap : ℕ) (z : s.ExposedArray) (e : s.MutualEdge F)
    (he : e ∈ s.freezeCutoffEdges F r cap z) : e.toFinset.card = 2 :=
  Sym2.card_toFinset_of_not_isDiag _ ((s.mem_freezeCutoffEdges F r cap z e).mp he).1

private def opposite (j : RemainingArm F) (e : s.MutualEdge F) : RemainingArm F :=
  if j = e.out.1 then e.out.2 else e.out.1

private theorem incident_out {j : RemainingArm F} {e : s.MutualEdge F} (h : j ∈ e.toFinset) :
    j = e.out.1 ∨ j = e.out.2 := by
  have he : j ∈ e := Sym2.mem_toFinset.mp h
  have he' : j ∈ s(e.out.1, e.out.2) := by
    rw [show s(e.out.1, e.out.2) = e from Quot.out_eq e]
    exact he
  exact Sym2.mem_iff.mp he'

private theorem edge_eq_opposite {j : RemainingArm F} {e : s.MutualEdge F} (h : j ∈ e.toFinset) :
    e = s(j, opposite s F j e) := by
  by_cases hj : j = e.out.1
  · rw [opposite, ite_eq_left hj, hj]
    exact (Quot.out_eq e).symm
  · rw [opposite, ite_eq_right hj, (incident_out s F h).resolve_left hj]
    exact (Quot.out_eq e).symm.trans Sym2.eq_swap

/-- Each incident pair has one distinct opposite arm in the original
50r anchor list. The graph imposes the physical cap on this list. -/
theorem freezeCutoffEdges_degree_le (r : ℝ) (hr : 0 ≤ r) (cap : ℕ) (z : s.ExposedArray)
    (j : RemainingArm F) :
    ((s.freezeCutoffEdges F r cap z).filter fun e ↦ j ∈ e.toFinset).card ≤ cap := by
  let D := (s.freezeCutoffEdges F r cap z).filter fun e ↦ j ∈ e.toFinset
  let f (e : s.MutualEdge F) := s.freezeArmIndex (opposite s F j e).val
  change D.card ≤ cap
  by_cases hD : D.Nonempty
  · obtain ⟨e₀, he₀⟩ := hD
    obtain ⟨hEdge₀, hj₀⟩ := Finset.mem_filter.mp he₀
    have hCap := ((s.mem_freezeCutoffEdges F r cap z e₀).mp hEdge₀).2.2
    have hCapj : (s.freezeAnchorNeighbors F r z j).card ≤ cap := by
      rcases incident_out s F hj₀ with h | h
      · exact h ▸ hCap.1
      · exact h ▸ hCap.2
    refine (Finset.card_le_card_of_injOn f (t := s.freezeAnchorNeighbors F r z j) ?_ ?_).trans hCapj
    · intro e he
      obtain ⟨hEdge, hj⟩ := Finset.mem_filter.mp he
      have hDist := ((s.mem_freezeCutoffEdges F r cap z e).mp hEdge).2.1
      have hClose : torusDistance b.side (s.observedFreezeAnchor F z j)
          (s.observedFreezeAnchor F z (opposite s F j e)) ≤ 21 * r := by
        by_cases h : j = e.out.1
        · simpa only [h, opposite, ite_true] using hDist
        · rw [opposite, ite_eq_right h, (incident_out s F hj).resolve_left h, torusDistance_comm]
          exact hDist
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact hClose.trans (by linarith only [hr])
    · intro e he g hg h
      have hOpp : opposite s F j e = opposite s F j g := Subtype.ext (s.freezeArmIndex.injective h)
      rw [edge_eq_opposite s F (Finset.mem_filter.mp he).2, edge_eq_opposite s F (Finset.mem_filter.mp hg).2, hOpp]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hD, Finset.card_empty]
    exact Nat.zero_le _

end
end BoseEinstein.OpenArmWholePeriodStitch
