import BoseEinstein.WarmTransportGraphEdit

/-! Simultaneous seam edits on the actual root-removed frozen record. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory OAI.HardSphere
open scoped Classical ENNReal

open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (G : Finset s.Active) (x : G → Torus b.side)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F

/-- Replace the other phase-zero positions and retain the original
exterior and frozen lifts. -/
def warmTransportEditRemainder (z : Z) : Z :=
  let state := (s.splitRootExposed t.root).symm (0, z.1.1)
  let edit := (s.splitRootExposed t.root) (s.warmSeamEditExposed G x state)
  ((edit.2, z.1.2), z.2)

theorem measurable_warmTransportEditRemainder :
    Measurable (fun p : (G → Torus b.side) × Z ↦ s.warmTransportEditRemainder t G p.1 p.2) := by
  let j : (G → Torus b.side) × Z → s.ExposedArray :=
    fun p ↦ (s.splitRootExposed t.root).symm (0, p.2.1.1)
  have hj : Measurable j := (s.splitRootExposed t.root).symm.measurable.comp
    (measurable_const.prodMk measurable_snd.fst.fst)
  have hd := (s.measurable_warmSeamEditExposed G).comp (measurable_fst.prodMk hj)
  exact (((s.splitRootExposed t.root).measurable.comp hd).snd.prodMk measurable_snd.fst.snd).prodMk
    measurable_snd.snd

set_option maxHeartbeats 450000 in
theorem insertRootExposed_warmTransportEditRemainder (hRoot : t.root ∉ G) (w : Torus b.side) (z : Z) :
    (s.splitRootExposed t.root).symm (w, (s.warmTransportEditRemainder t G x z).1.1) =
      s.warmSeamEditExposed G x ((s.splitRootExposed t.root).symm (w, z.1.1)) := by
  funext j
  by_cases hj : j = s.rootExposedVertex t.root
  · subst j
    rw [s.insertRootExposed_root, s.warmSeamEditExposed_off_marks G x _ _ ?_, s.insertRootExposed_root]
    intro i h
    have he : i.val = t.root := rootExposedVertex_injective s h
    exact hRoot (he ▸ i.property)
  · rw [s.insertRootExposed_other t.root w _ ⟨j, hj⟩]
    change s.warmSeamEditExposed G x ((s.splitRootExposed t.root).symm (0, z.1.1)) j = _
    have h (w' : Torus b.side) := s.insertRootExposed_other t.root w' z.1.1 ⟨j, hj⟩
    by_cases hm : ∃ i : G, s.rootExposedVertex i.val = j
    · simp only [warmSeamEditExposed, dite_eq_left hm]
    · simp only [warmSeamEditExposed, dite_eq_right hm]
      exact (h 0).trans (h w).symm

set_option maxHeartbeats 450000 in
theorem openRootObservedCutoff_warmTransportEditRemainder (hRoot : t.root ∉ G) (r : ℝ) (cap : ℕ)
    (ξ : Torus b.side) (z : Z) :
    s.openRootObservedCutoff t.root ξ r cap F (s.warmTransportEditRemainder t G x z) =
      s.openRootObservedCutoff t.root ξ r cap F z := by
  change s.freezeCutoffEdges F r cap
      ((s.splitRootExposed t.root).symm (ξ, (s.warmTransportEditRemainder t G x z).1.1)) =
    s.freezeCutoffEdges F r cap ((s.splitRootExposed t.root).symm (ξ, z.1.1))
  rw [s.insertRootExposed_warmTransportEditRemainder t G x hRoot, s.freezeCutoffEdges_warmSeamEditExposed]

set_option maxHeartbeats 450000 in
/-- Simultaneous transport does not move either endpoint of an arm
attached to an unedited mark. -/
theorem openRootPhysicalFreezeEnds_warmTransportEditRemainder_of_notMem (hRoot : t.root ∉ G)
    (ξ ζ : Torus b.side) (z : Z) (i : s.Active) (hi : i ∉ G) (d : Fin 2) :
    s.openRootPhysicalFreezeEnds t.root ξ ζ (s.warmTransportEditRemainder t G x z).1 i d =
      s.openRootPhysicalFreezeEnds t.root ξ ζ z.1 i d := by
  by_cases h : i = t.root
  · simp only [openRootPhysicalFreezeEnds, h, ite_true]
  · simp only [openRootPhysicalFreezeEnds, h, ite_false]
    change (s.freezePins (s.freezeArmIndex (i, d))
      ((s.splitRootExposed t.root).symm (ξ, (s.warmTransportEditRemainder t G x z).1.1))).2 0 =
      (s.freezePins (s.freezeArmIndex (i, d)) ((s.splitRootExposed t.root).symm (ξ, z.1.1))).2 0
    rw [s.insertRootExposed_warmTransportEditRemainder t G x hRoot,
      s.freezePins_warmSeamEditExposed_of_notMem G x _ _ hi]

end
end BoseEinstein.OpenArmWholePeriodStitch
