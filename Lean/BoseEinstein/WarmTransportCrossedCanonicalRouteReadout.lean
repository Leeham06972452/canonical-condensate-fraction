import BoseEinstein.WarmTransportCrossedCanonicalRouteAddress

/-! Erasing either physical route end gives the same canonical
original-name remainder when survivor positions are matched. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private deletionRouteRotate deletionRouteRotate_start from BoseEinstein.DeletionTransportRouteComplement

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 180000

variable {b : Box} {T : Temperature} {k m : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "Names" => CanonicalFreeMarks D ≃ In
local notation "rootName" => WholePeriodCanonicalRawBranch.warmTransportOriginalFreeRoot p
local notation "s" => WholePeriodCanonicalRawBranch.stitch p
local notation "t" => WholePeriodCanonicalRawBranch.tag p
local notation "F" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k s t
local notation "root" => @OpenArmWholePeriodStitch.FreeRootTag.root b k s t
local notation "Y" => (s).RootRemovedFreezeRecord F root
local notation "base[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "st[" cross "]" => WholePeriodCanonicalRawBranch.crossedStitch p (base[cross]).1 (base[cross]).2
local notation "t'[" cross "]" => WholePeriodCanonicalRawBranch.crossedTag p (base[cross]).1 (base[cross]).2
local notation "active[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedFreeMark p
  (base[cross]).1 (base[cross]).2
local notation "seam[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedSeam p
  (base[cross]).1 (base[cross]).2
local notation "idx[" cross "," n "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedCanonicalExposedIndex p cross n
local notation "P[" cross "]" => (st[cross]).PhysicalFreezeBranchRecord F
local notation "rem[" cross "," j "]" => (st[cross]).RootRemovedFreezeRecord F (active[cross] j)
local notation "split[" cross "," j "]" => (st[cross]).splitRootFreezeRecord F (active[cross] j)
local notation "nameRead" => WholePeriodCanonicalRawBranch.warmTransportCrossedEndpointNameRead p

/-- Read the canonical remainder directly from the physical record with
the seam carrying the distinguished name already removed. -/
def warmTransportCrossedErasedNameRead (cross : In ≃ Out) (j : In) (n : Names)
    (z : rem[cross,j]) : Y := nameRead cross n ((split[cross,j]).symm (z, 0))

theorem measurable_warmTransportCrossedErasedNameRead (cross : In ≃ Out) (j : In) (n : Names) :
    Measurable (p.warmTransportCrossedErasedNameRead cross j n) :=
  (p.measurable_warmTransportCrossedEndpointNameRead cross n).comp
    ((split[cross,j]).symm.measurable.comp (measurable_id.prodMk measurable_const))

theorem warmTransportCrossedErasedNameRead_exposed (cross : In ≃ Out) (j : In)
    (n : Names) (hn : n rootName = j) (z : rem[cross,j]) (u : (s).RootRemovedExposed root) :
    (p.warmTransportCrossedErasedNameRead cross j n z).1.1 u =
      z.1.1 ⟨idx[cross,n] u, hn ▸ p.warmTransportCrossedCanonicalExposedIndex_ne_deleted cross n u⟩ := by
  unfold warmTransportCrossedErasedNameRead
  erw [p.warmTransportCrossedEndpointNameRead_exposed]
  let i : (st[cross]).RootRemovedExposed (active[cross] j) :=
    ⟨idx[cross,n] u, hn ▸ p.warmTransportCrossedCanonicalExposedIndex_ne_deleted cross n u⟩
  exact congrArg (fun a : rem[cross,j] × X ↦ a.1.1.1 i) ((split[cross,j]).apply_symm_apply (z, 0))

theorem warmTransportCrossedErasedNameRead_exterior (cross : In ≃ Out) (j : In)
    (n : Names) (z : rem[cross,j]) (u : (s).Exterior) :
    (p.warmTransportCrossedErasedNameRead cross j n z).1.2 u =
      z.1.2 (p.warmTransportCrossedCanonicalExteriorIndex cross n u) := by
  exact p.warmTransportCrossedEndpointNameRead_exterior cross n ((split[cross,j]).symm (z, 0)) u

theorem warmTransportCrossedErasedNameRead_frozen (cross : In ≃ Out) (j : In)
    (n : Names) (z : rem[cross,j]) :
    (p.warmTransportCrossedErasedNameRead cross j n z).2 = z.2 := rfl

theorem warmTransportCrossedEndpointNameRead_eq_erase (cross : In ≃ Out) (j : In)
    (n : Names) (hn : n rootName = j) (z : P[cross]) :
    nameRead cross n z = p.warmTransportCrossedErasedNameRead cross j n ((split[cross,j] z).1) := by
  apply Prod.ext
  · refine Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ ?_)
    · exact (p.warmTransportCrossedEndpointNameRead_exposed cross n z u).trans
        (p.warmTransportCrossedErasedNameRead_exposed cross j n hn (split[cross,j] z).1 u).symm
    · exact (p.warmTransportCrossedEndpointNameRead_exterior cross n z u).trans
        (p.warmTransportCrossedErasedNameRead_exterior cross j n (split[cross,j] z).1 u).symm
  · exact (p.warmTransportCrossedEndpointNameRead_frozen cross n z).trans
      (p.warmTransportCrossedErasedNameRead_frozen cross j n (split[cross,j] z).1).symm

end
end BoseEinstein.WholePeriodCanonicalRawBranch

