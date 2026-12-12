import BoseEinstein.WarmTransportCrossedCanonicalRouteReadout
import BoseEinstein.WarmTransportCrossedRouteVertexValue

/-! Matched physical routes read the same complete canonical remainder. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical

open private deletionRouteRotate deletionRouteRotate_start from BoseEinstein.DeletionTransportRouteComplement

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
attribute [local irreducible] wholePeriodCanonicalStitch
  WholePeriodCanonicalRawBranch.recorded WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative
  WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitNamed OpenArmWholePeriodStitch.recordedNames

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
local notation "rem[" cross "," j "]" => (st[cross]).RootRemovedFreezeRecord
  (OpenArmWholePeriodStitch.FreeRootTag.frozen (t'[cross])) (active[cross] j)
local notation "split[" cross "," j "]" => (st[cross]).splitRootFreezeRecord F (active[cross] j)
local notation "nameRead" => WholePeriodCanonicalRawBranch.warmTransportCrossedEndpointNameRead p

local notation "matching[" cross "," route "]" => OpenArmWholePeriodStitch.warmTransportOrderedRouteComplement
  (st[cross]) (t'[cross]) (Function.Embedding.trans route active[cross])

private theorem product_readout_eq_of_matched_coordinates {C Pos A B U V : Type*}
    (p₀ p₁ : ((C → Pos) × U) × V) (z₀ : A → Pos) (z₁ : B → Pos)
    (f₀ : C → A) (f₁ : C → B) (e : A ≃ B)
    (h₀ : ∀ u, p₀.1.1 u = z₀ (f₀ u)) (h₁ : ∀ u, p₁.1.1 u = z₁ (f₁ u))
    (hIndex : ∀ u, e (f₀ u) = f₁ u) (hVal : ∀ i, z₁ (e i) = z₀ i)
    (hExterior : p₁.1.2 = p₀.1.2) (hFrozen : p₁.2 = p₀.2) :
    p₁ = p₀ :=
  Prod.ext (Prod.ext (funext fun u ↦ (h₁ u).trans
    (((congrArg z₁ (hIndex u)).symm.trans (hVal (f₀ u))).trans (h₀ u).symm)) hExterior) hFrozen

/-- Both endpoint deletions, including the complete recorded exterior
and the frozen lifts, agree in the actual canonical remainder fibre. -/
theorem warmTransportCrossedErasedNameRead_routeComplement (cross : In ≃ Out)
    (route : Fin (m + 1) ↪ In) (n : Names) (hn : n rootName = route 0) (z : rem[cross,route 0]) :
    p.warmTransportCrossedErasedNameRead cross (route (Fin.last m)) (n.trans (deletionRouteRotate route))
        (matching[cross,route] z) =
      p.warmTransportCrossedErasedNameRead cross (route 0) n z := by
  let n' := n.trans (deletionRouteRotate route)
  let m' := route (Fin.last m)
  let q := matching[cross,route] z
  have hEnd : n' rootName = m' :=
    (congrArg (deletionRouteRotate route) hn).trans (deletionRouteRotate_start route)
  let e := deletionRouteComplementEquiv (route.trans seam[cross])
  let f₀ (u : (s).RootRemovedExposed root) : (st[cross]).RootRemovedExposed (active[cross] (route 0)) :=
    ⟨idx[cross,n] u, hn ▸ p.warmTransportCrossedCanonicalExposedIndex_ne_deleted cross n u⟩
  let f₁ (u : (s).RootRemovedExposed root) : (st[cross]).RootRemovedExposed (active[cross] m') :=
    ⟨idx[cross,n'] u, hEnd ▸ p.warmTransportCrossedCanonicalExposedIndex_ne_deleted cross n' u⟩
  refine product_readout_eq_of_matched_coordinates
    (p.warmTransportCrossedErasedNameRead cross (route 0) n z)
    (p.warmTransportCrossedErasedNameRead cross m' n' q)
    z.1.1 q.1.1 f₀ f₁ e
    (p.warmTransportCrossedErasedNameRead_exposed cross (route 0) n hn z)
    (p.warmTransportCrossedErasedNameRead_exposed cross m' n' hEnd q)
    (p.warmTransportCrossedCanonicalExposedIndex_routeComplement cross route n hn)
    (p.warmTransportCrossedRouteComplement_vertexValue (base[cross]).1 (base[cross]).2 route z) ?_ ?_
  · funext u
    have hRead₀ := p.warmTransportCrossedErasedNameRead_exterior cross (route 0) n z u
    have hRead₁ := p.warmTransportCrossedErasedNameRead_exterior cross m' n' q u
    have hIdx : p.warmTransportCrossedCanonicalExteriorIndex cross n' u =
        p.warmTransportCrossedCanonicalExteriorIndex cross n u := Subtype.ext
      ((p.warmTransportCrossedCanonicalExteriorIndex_val cross n' u).trans
        (p.warmTransportCrossedCanonicalExteriorIndex_val cross n u).symm)
    exact hRead₁.trans ((congrArg z.1.2 hIdx).trans hRead₀.symm)
  · exact (p.warmTransportCrossedErasedNameRead_frozen cross m' n' q).trans
      (p.warmTransportCrossedErasedNameRead_frozen cross (route 0) n z).symm

end
end BoseEinstein.WholePeriodCanonicalRawBranch

