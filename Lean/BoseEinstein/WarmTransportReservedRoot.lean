import BoseEinstein.WarmTransportObservedMoment

/-! A reserved original mark is chosen from the fixed freeze and selection tags. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

abbrev warmTransportClosedStitch (b : Box) (T : Temperature) (k : ℕ)
    (a : WarmTransportClosedBranch b) :=
  wholePeriodCanonicalStitch b T k a.1 a.2.1 a.2.2

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Original active marks which were neither frozen nor selected on either arm. -/
abbrev WarmTransportFreeRootCandidate (F : Finset s.Active) (sel : RemainingArm F → Bool) :=
  {i : {i : s.Active // i ∉ F} // ∀ d : Fin 2, sel ⟨(i.val, d), i.property⟩ = false}

/-- The original name is reserved using the discrete tags alone. -/
abbrev warmTransportReserveRoot (F : Finset s.Active) (sel : RemainingArm F → Bool)
    (h : Nonempty (s.WarmTransportFreeRootCandidate F sel)) : s.FreeRootTag :=
  let i := Classical.choice h
  ⟨F, sel, i.val.val, i.val.property, i.property⟩

theorem warmTransportObservedTerminalCount_eq_zero_of_no_free_root
    (F : Finset s.Active) (r : ℝ) (sel : RemainingArm F → Bool)
    (h : ¬ Nonempty (s.WarmTransportFreeRootCandidate F sel))
    (home U : Set (Torus b.side)) (z : s.PhysicalFreezeBranchRecord F) :
    s.warmTransportObservedTerminalCount F r sel home U z = 0 := by
  unfold warmTransportObservedTerminalCount
  apply Finset.sum_eq_zero
  intro i _
  have hSelected : sel ⟨(i.val, 0), i.property⟩ = true ∨
      sel ⟨(i.val, 1), i.property⟩ = true := by
    by_contra hs
    apply h
    refine ⟨⟨i, fun d ↦ ?_⟩⟩
    fin_cases d
    · exact Bool.eq_false_iff.mpr (fun hd ↦ hs (Or.inl hd))
    · exact Bool.eq_false_iff.mpr (fun hd ↦ hs (Or.inr hd))
  rw [ite_eq_left hSelected]

end OpenArmWholePeriodStitch

variable (b : Box) (T : Temperature) (k : ℕ)

abbrev WarmTransportFreeRootCandidate (a : WarmTransportClosedBranch b)
    (i : WarmTransportClosedSelectionIndex b T k a) :=
  (warmTransportClosedStitch b T k a).WarmTransportFreeRootCandidate i.1.val i.2

abbrev WarmTransportUnreservedSelection (a : WarmTransportClosedBranch b) :=
  {i : WarmTransportClosedSelectionIndex b T k a // ¬ Nonempty (WarmTransportFreeRootCandidate b T k a i)}

abbrev WarmTransportReservedSelection (a : WarmTransportClosedBranch b) :=
  {i : WarmTransportClosedSelectionIndex b T k a // Nonempty (WarmTransportFreeRootCandidate b T k a i)}

/-- The three sections correspond to marks absent, marks present with no free
root, and marks present with a reserved free root. -/
abbrev WarmTransportReservedBranchIndex (a : WarmTransportClosedBranch b) :=
  Unit ⊕ (WarmTransportUnreservedSelection b T k a ⊕ WarmTransportReservedSelection b T k a)

abbrev warmTransportReservedTag (a : WarmTransportClosedBranch b)
    (j : WarmTransportReservedSelection b T k a) : (warmTransportClosedStitch b T k a).FreeRootTag :=
  (warmTransportClosedStitch b T k a).warmTransportReserveRoot j.val.1.val j.val.2 j.property

abbrev WarmTransportReservedSectionRecord (a : WarmTransportClosedBranch b) :
    WarmTransportReservedBranchIndex b T k a → Type
  | .inl _ => (warmTransportClosedStitch b T k a).LiftedFreezeSample
  | .inr (.inl i) => (warmTransportClosedStitch b T k a).PhysicalFreezeBranchRecord i.val.1.val
  | .inr (.inr i) => (warmTransportClosedStitch b T k a).PhysicalFreezeBranchRecord
      (warmTransportReservedTag b T k a i).frozen

end
end BoseEinstein
