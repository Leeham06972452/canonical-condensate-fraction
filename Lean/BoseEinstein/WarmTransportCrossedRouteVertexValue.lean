import BoseEinstein.WarmTransportCrossedOrbitReadout

/-! Values at matched exposed vertices of a crossed physical route. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory OpenArmFreezeContext OAI.HardSphere
open scoped Classical

noncomputable section

variable {b : Box} {T : Temperature} {k m : ℕ} (p : WholePeriodCanonicalRawBranch b T k)
  (a : p.Left) (c : p.Right)

local notation "D" => p.recorded
local notation "τ" => Sigma.fst p
local notation "In" => CanonicalAvailableAnchors D τ
local notation "s" => p.crossedStitch a c
local notation "t" => p.crossedTag a c
local notation "F" => OpenArmWholePeriodStitch.FreeRootTag.frozen (t)
local notation "active" => p.warmTransportCrossedFreeMark a c
local notation "seam" => p.warmTransportCrossedSeam a c
local notation "X" => Torus b.side
local notation "marks[" route "]" => Function.Embedding.trans route active
local notation "R[" route "]" => OpenArmWholePeriodStitch.warmTransportOrderedRouteComplement (s) (t) marks[route]

theorem warmTransportCrossedRouteComplement_vertexValue (route : Fin (m + 1) ↪ In)
    (z : (s).RootRemovedFreezeRecord F (active (route 0)))
    (i : (s).RootRemovedExposed (active (route 0))) :
    (R[route] z).1.1 (deletionRouteComplementEquiv (route.trans seam) i) = z.1.1 i := by
  let e := deletionRouteComplementEquiv (route.trans seam)
  change (MeasurableEquiv.piCongrLeft (fun _ : (s).RootRemovedExposed (active (route (Fin.last m))) ↦ X)
    e) z.1.1 (e i) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ X) e z.1.1 i

end
end BoseEinstein.WholePeriodCanonicalRawBranch
