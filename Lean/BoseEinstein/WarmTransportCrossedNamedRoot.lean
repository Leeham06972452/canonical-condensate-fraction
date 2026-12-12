import BoseEinstein.WarmTransportCrossedOrbitTerminal
import BoseEinstein.WarmTransportCrossedOrbitReadout

/-! The actual distinguished terminal coordinate is the free seam carrying the original root name. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private wholePeriodCanonicalSplitTerminalRecord from BoseEinstein.WarmTransportTaggedDeletion
open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "D" => p.recorded
local notation "τ" => Sigma.fst p
local notation "σ" => Sigma.fst (Sigma.snd p)
local notation "K" => canonicalFreeAssignmentPairNames D τ σ
local notation "Free" => CanonicalFreeMarks D
local notation "In" => CanonicalAvailableAnchors D τ
local notation "Out" => CanonicalAvailableAnchors D σ
local notation "s" => p.stitch
local notation "t" => p.tag
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k (WholePeriodCanonicalRawBranch.stitch p) (WholePeriodCanonicalRawBranch.tag p)

/-- The original distinguished name lies in the free-name counting fibre. -/
def warmTransportOriginalFreeRoot : Free :=
  ⟨(s).RootName (t).root, (s).rootName_not_mem_recordedNames (t)⟩

local notation "name" => p.warmTransportOriginalFreeRoot

/-- In a crossed branch the original root is exactly the mark at its
assigned physical incoming anchor. -/
theorem warmTransportCrossedFreeMark_root (a : p.Left) (c : p.Right) :
    p.warmTransportCrossedFreeMark a c (((K) (a, c)).2 name) = (p.crossedTag a c).root := by
  apply Subtype.ext
  exact canonicalFreeAssignmentPairNames_incoming D τ σ a c name

/-- The canonical terminal restriction evaluates the phase-zero position
of the actual original deleted name in the crossed closed record. -/
theorem warmTransportCrossedTerminalPosition_eq (a : p.Left) (c : p.Right)
    (z : (p.crossedStitch a c).PhysicalFreezeBranchRecord F) :
    (wholePeriodCanonicalSplitTerminalRecord p a c z).2 =
      z.1.1 (p.warmTransportCrossedSeam a c (((K) (a, c)).2 name)) := by
  have h := p.warmTransportCrossedFreeMark_root a c
  change z.1.1 ((p.crossedStitch a c).rootExposedVertex (p.crossedTag a c).root) =
    z.1.1 ((p.crossedStitch a c).rootExposedVertex (p.warmTransportCrossedFreeMark a c (((K) (a, c)).2 name)))
  exact congrArg (z.1.1 ∘ (p.crossedStitch a c).rootExposedVertex) h.symm

/-- The representative phase-zero mark with a prescribed original free name. -/
def warmTransportOriginalFreeMark (n : Free) : (s).Active :=
  ⟨(τ).symm n.val, (s).active_of_not_mem_recordedNames (t) n.val n.property⟩

theorem warmTransportOriginalFreeMark_ne_root (n : Free) (hn : n ≠ name) :
    p.warmTransportOriginalFreeMark n ≠ (t).root := by
  intro he
  apply hn
  apply Subtype.ext
  exact ((τ).apply_symm_apply n.val).symm.trans (congrArg ((s).RootName) he)

/-- Each surviving free original name in the actual canonical remainder
reads the physical seam carrying that name in the crossed assignment. -/
theorem warmTransportCrossedTerminalRemainingName_eq (a : p.Left) (c : p.Right)
    (z : (p.crossedStitch a c).PhysicalFreezeBranchRecord F) (n : Free) (hn : n ≠ name) :
    let j := p.warmTransportOriginalFreeMark n
    let u : (s).RootRemovedExposed (t).root :=
      ⟨(s).rootExposedVertex j, fun h ↦ p.warmTransportOriginalFreeMark_ne_root n hn (rootExposedVertex_injective (s) h)⟩
    (wholePeriodCanonicalSplitTerminalRecord p a c z).1.1.1 u =
      z.1.1 (p.warmTransportCrossedSeam a c (((K) (a, c)).2 n)) := by
  intro j u
  let hFree := (s).active_of_not_mem_recordedNames (t)
  let E := (s).canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree (t).root F
  let e := (s).canonicalFibreRootRemovedExposedEquiv D a c hFree (t).root
  let j' := (s).canonicalFibreMarkEquiv D a c hFree j
  let s' := p.crossedStitch a c
  let t' := p.crossedTag a c
  let V := s'.splitRootFreezeRecord t'.frozen t'.root
  have hRead (u₀ : (s).RootRemovedFreezeRecord F (t).root) : (E u₀).1.1 (e u) = u₀.1.1 u := by
    change (MeasurableEquiv.piCongrLeft (fun _ : s'.RootRemovedExposed t'.root ↦ Torus b.side) e)
      u₀.1.1 (e u) = _
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ Torus b.side) e u₀.1.1 u
  have he : (e u).val = s'.rootExposedVertex j' := rfl
  have hMark : j' = p.warmTransportCrossedFreeMark a c (((K) (a, c)).2 n) := by
    apply Subtype.ext
    change a.val.symm ((τ) ((τ).symm n.val)) = (((K) (a, c)).2 n).val
    rw [(τ).apply_symm_apply]
    exact (canonicalFreeAssignmentPairNames_incoming D τ σ a c n).symm
  have hValue : (V z).1.1.1 (e u) = z.1.1 (e u).val := rfl
  have hInv : (E ((E).symm (V z).1)).1.1 (e u) = (V z).1.1.1 (e u) :=
    congrArg (fun x : s'.RootRemovedFreezeRecord t'.frozen t'.root ↦ x.1.1 (e u))
      ((E).apply_symm_apply (V z).1)
  exact (hRead ((E).symm (V z).1)).symm.trans (hInv.trans (hValue.trans
    (congrArg z.1.1 (he.trans (congrArg s'.rootExposedVertex hMark)))))

end
end BoseEinstein.WholePeriodCanonicalRawBranch
