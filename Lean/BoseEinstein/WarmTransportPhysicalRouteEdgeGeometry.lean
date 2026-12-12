import BoseEinstein.WarmTransportPhysicalTiltAnchorCaps
import BoseEinstein.WarmTransportPhysicalRouteMarks

/-! The actual simple path supplies distinct source cells, and each edge
density is supported within the two incident incoming anchor chords. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set SimpleGraph OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
attribute [local irreducible] torusDistance

variable {b : Box} {k n N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)

local notation "X" => Torus b.side
local notation "Held" => s.WarmTransportOrderedHeld t all hAll
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t all hAll hFrozen
local notation "labels" => s.warmTransportOrderedHomeLabels t all hAll hFrozen

/-- Each directed edge uses its predecessor site. Simplicity of the
physical path makes these source sites distinct. -/
def warmTransportPhysicalRouteSourceSites {a₁ a₂ : Child N}
    (p : (periodicGrid N).Path a₁ a₂) : Fin p.val.length ↪ Child N where
  toFun i := p.val.getVert i
  inj' i j he := Fin.ext (p.property.getVert_injOn (Nat.le_of_lt i.isLt) (Nat.le_of_lt j.isLt) he)

/-- Nonzero common edge density is supported in the physical source cell. -/
theorem mem_meshCell_of_warmTransportPhysicalEdgeTarget_ne_zero
    {L : ℕ} (clearance : ℝ) (site : Child L) (a : Held) (x : X)
    (hx : s.warmTransportPhysicalEdgeTarget t all hAll clearance site a x ≠ 0) :
    x ∈ torusMeshCell b.side site := by
  by_contra h
  exact hx (by simp [warmTransportPhysicalEdgeTarget, deletionEdgeTargetDensity, deletionEdgeTargetSet,
    deletionNormalizedDensity, h])

/-- An edge source point lies within three mesh widths of both actual
incident incoming anchors. This only uses their selected home labels
and periodic face adjacency of the physical route. -/
theorem warmTransportPhysicalRouteSource_near_anchors
    {a₁ a₂ : Child N} (p : (periodicGrid N).Path a₁ a₂) (hN : 0 < N)
    (a : Held) (assign : Child N → Fin (n + 1))
    (hAssign : ∀ j ∈ p.val.support, assign j ∈ labels (torusMeshCell b.side j) a)
    (i : Fin p.val.length) (x : X)
    (hx : x ∈ torusMeshCell b.side (warmTransportPhysicalRouteSourceSites p i)) :
    torusDistance b.side (anchor a (assign (p.val.getVert i))) x ≤ 3 * torusMeshWidth b.side N ∧
      torusDistance b.side (anchor a (assign (p.val.getVert (i.val + 1)))) x ≤ 3 * torusMeshWidth b.side N := by
  have hLeft := hAssign (p.val.getVert i) (p.val.getVert_mem_support i)
  have hRight := hAssign (p.val.getVert (i.val + 1)) (p.val.getVert_mem_support (i.val + 1))
  simp only [warmTransportOrderedHomeLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hLeft hRight
  refine ⟨torusDistance_le_of_mem_torusMeshCell b.side hN _ hLeft hx, ?_⟩
  exact torusDistance_le_of_mem_faceAdjacentCells b.side hN
    ((p.val.adj_getVert_succ i.isLt).symm) hRight hx

end
end BoseEinstein.OpenArmWholePeriodStitch
