import BoseEinstein.WarmTransportCrossedCanonicalRouteReadout
import BoseEinstein.WarmTransportFiniteReadoutKernel

/-! The exact positive canonical label kernel on the physical
root-removed record. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 160000

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "D" => WholePeriodCanonicalRawBranch.recorded p
local notation "In" => CanonicalAvailableAnchors D p.1
local notation "Out" => CanonicalAvailableAnchors D p.2.1
local notation "Names" => CanonicalFreeMarks D ≃ In
local notation "rootName" => WholePeriodCanonicalRawBranch.warmTransportOriginalFreeRoot p
local notation "names[" j "]" => {n : Names // n rootName = j}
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
local notation "P[" cross "]" => (st[cross]).PhysicalFreezeBranchRecord F
local notation "rem[" cross "," j "]" => (st[cross]).RootRemovedFreezeRecord F (active[cross] j)
local notation "split[" cross "," j "]" => (st[cross]).splitRootFreezeRecord F (active[cross] j)

private theorem nonempty_warmTransportCrossedErasedNames (j : In) : Nonempty names[j] := by
  let a := canonicalRepresentativeFreeAnchors D p.1
  exact ⟨⟨a.trans (Equiv.swap (a rootName) j), Equiv.swap_apply_left _ _⟩⟩

/-- The same uniform original-name kernel, on a physical record from
which the distinguished seam has already been erased. -/
def warmTransportCrossedErasedNameKernel (cross : In ≃ Out) (j : In) : Kernel rem[cross,j] Y :=
  warmTransportFiniteReadoutKernel
    (fun n : names[j] ↦ p.warmTransportCrossedErasedNameRead cross j n.val)
    (fun n ↦ p.measurable_warmTransportCrossedErasedNameRead cross j n.val)

instance isMarkovKernel_warmTransportCrossedErasedNameKernel (cross : In ≃ Out) (j : In) :
    IsMarkovKernel (p.warmTransportCrossedErasedNameKernel cross j) := by
  let _ := p.nonempty_warmTransportCrossedErasedNames j
  exact isMarkovKernel_warmTransportFiniteReadoutKernel
    (fun n : names[j] ↦ p.warmTransportCrossedErasedNameRead cross j n.val)
    (fun n ↦ p.measurable_warmTransportCrossedErasedNameRead cross j n.val)

/-- Erasing the physical seam before assigning names yields the same
conditional original-name law on the positive measures. -/
theorem warmTransportCrossedEndpointNameKernel_comp_eq_erased (cross : In ≃ Out) (j : In)
    (μ : Measure P[cross]) :
    p.warmTransportCrossedEndpointNameKernel cross j ∘ₘ μ =
      p.warmTransportCrossedErasedNameKernel cross j ∘ₘ μ.map (Prod.fst ∘ split[cross,j]) := by
  let _ := p.nonempty_warmTransportCrossedErasedNames j
  exact warmTransportFiniteReadoutKernel_comp_map
    (fun n : names[j] ↦ p.warmTransportCrossedEndpointNameRead cross n.val)
    (fun n : names[j] ↦ p.warmTransportCrossedErasedNameRead cross j n.val)
    (fun n ↦ p.measurable_warmTransportCrossedEndpointNameRead cross n.val)
    (fun n ↦ p.measurable_warmTransportCrossedErasedNameRead cross j n.val)
    μ (Prod.fst ∘ split[cross,j]) (split[cross,j]).measurable.fst
    (fun n z ↦ p.warmTransportCrossedEndpointNameRead_eq_erase cross j n.val n.property z)

private theorem warmTransportCrossedErasedNameKernel_signed (cross : In ≃ Out) (j : In)
    (μ : Measure rem[cross,j]) [IsFiniteMeasure μ] :
    (p.warmTransportCrossedErasedNameKernel cross j ∘ₘ μ).toSignedMeasure =
      (Fintype.card names[j] : ℝ)⁻¹ •
        ∑ n : names[j], μ.toSignedMeasure.map (p.warmTransportCrossedErasedNameRead cross j n.val) := by
  let _ := p.nonempty_warmTransportCrossedErasedNames j
  exact warmTransportFiniteReadoutKernel_signed
    (fun n : names[j] ↦ p.warmTransportCrossedErasedNameRead cross j n.val)
    (fun n ↦ p.measurable_warmTransportCrossedErasedNameRead cross j n.val) μ

end
end BoseEinstein.WholePeriodCanonicalRawBranch
