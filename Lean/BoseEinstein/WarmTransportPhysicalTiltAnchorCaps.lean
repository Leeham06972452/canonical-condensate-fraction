import BoseEinstein.WarmTransportPhysicalTiltComparison
import BoseEinstein.WarmTransportHeldUnaryGeometry

/-! The pointwise route comparison uses the original tested anchor cap,
with a disjoint finite readout of exterior and edge-surviving labels. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1150000
attribute [local irreducible] torusDistance

variable {b : Box} {k n m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))

local notation "G" => deletionOrderedRouteSupport all
local notation "R" => ordered.trans all
local notation "H" => deletionOrderedRouteSupport R
local notation "Held" => s.WarmTransportOrderedHeld t R hRoute
local notation "AllHeld" => s.WarmTransportOrderedHeld t all hAll
local notation "Extra" => {i : s.Active // i ∈ G ∧ i ∉ H}
local notation "X" => Torus b.side
local notation "anchor" => s.warmTransportOrderedIncomingAnchor t all hAll hFrozen

/-- Read an unselected retained mark as one original retained label. -/
def warmTransportRetainedExtraIndex : Extra ↪ Fin (n + 1) where
  toFun i := (deletionOrderedRouteLabels all).symm ⟨i, i.property.1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun j : G ↦ j.val) ((deletionOrderedRouteLabels all).symm.injective h))

local notation "idx" => warmTransportRetainedExtraIndex s all ordered

theorem warmTransportRetainedExtraIndex_apply (i : Extra) : all (idx i) = i.val :=
  congrArg Subtype.val ((deletionOrderedRouteLabels all).apply_symm_apply ⟨i, i.property.1⟩)

private theorem injective_warmTransportRetainedExtraAndEdgeIndex
    (edge : Fin m ↪ Fin (m + 1)) :
    Function.Injective (Sum.elim idx (ordered ∘ edge)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl ((idx).injective h)
  · have he : i.val = R (edge j) :=
      (warmTransportRetainedExtraIndex_apply s all ordered i).symm.trans (congrArg all h)
    exact (i.property.2 (Finset.mem_map.mpr ⟨edge j, Finset.mem_univ _, he.symm⟩)).elim
  · have he : j.val = R (edge i) :=
      (warmTransportRetainedExtraIndex_apply s all ordered j).symm.trans (congrArg all h.symm)
    exact (j.property.2 (Finset.mem_map.mpr ⟨edge i, Finset.mem_univ _, he.symm⟩)).elim
  · exact congrArg Sum.inr (edge.injective (ordered.injective h))

variable [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "raw" => s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen

/-- A positive tested endpoint unary bounds the original anchor count
for all unselected retained marks and the actual survivor edge labels. -/
theorem card_warmTransportPhysicalRouteSurvivingAnchors_le
    (a : AllHeld) (i : Fin (m + 1)) (x : X) (hx : raw a (ordered i) x ≠ 0)
    (edge : Fin m ↪ Fin (m + 1)) (hr : 0 ≤ r) :
    ((Finset.univ : Finset (Extra ⊕ Fin m)).filter fun j ↦ torusDistance b.side
      (anchor a (ordered i)) (Sum.elim (anchor a ∘ idx) (anchor a ∘ ordered ∘ edge) j) ≤ 13 * r).card ≤ cap := by
  let e := Sum.elim idx (ordered ∘ edge)
  have hInjective := injective_warmTransportRetainedExtraAndEdgeIndex s all ordered edge
  refine (Finset.card_le_card_of_injOn e
    (t := deletionTorusAnchorNeighbors b.side (anchor a) (50 * r) (ordered i)) ?_ hInjective.injOn).trans ?_
  · intro j hj
    have hNear := (Finset.mem_filter.mp hj).2
    apply (mem_deletionTorusAnchorNeighbors b.side (anchor a) (50 * r) (ordered i) (e j)).mpr
    have he : anchor a (e j) = Sum.elim (anchor a ∘ idx) (anchor a ∘ ordered ∘ edge) j := by
      cases j <;> rfl
    rw [he]
    linarith only [hNear, hr]
  · exact s.card_warmTransportHeldAnchorNeighbors_le t all hAll hFrozen v r reg clearance cap visitors fill a (ordered i) x hx

/-- An unselected retained position in an original Gibbs configuration
lies in its tested chord support. -/
theorem warmTransportHeldPosition_extra_support
    (a : Held) (u : Fin (m + 1) → X)
    (hWitness : let p := (s.warmTransportOrderedClosedRoute t R hRoute).symm (a, u)
      let z := s.warmTransportOrderedClosedRoute t all hAll p
      ∀ i, raw z.1 i (z.2 i) ≠ 0) (i : Extra) :
    let p := (s.warmTransportOrderedClosedRoute t R hRoute).symm (a, u)
    let z := s.warmTransportOrderedClosedRoute t all hAll p
    torusDistance b.side (anchor z.1 (idx i))
      (s.warmTransportHeldPosition t R hRoute a i.val) ≤ 6 * r := by
  intro p z
  have h := s.torusDistance_le_of_warmTransportOrderedClosedRouteUnary_ne_zero
    t all hAll hFrozen v r reg clearance cap visitors fill z.1 (idx i) (z.2 (idx i)) (hWitness (idx i))
  change torusDistance b.side (anchor z.1 (idx i))
    ((s.warmTransportOrderedClosedRoute t all hAll p).2 (idx i)) ≤ 6 * r at h
  rwa [s.warmTransportOrderedClosedRoute_position t all hAll, warmTransportRetainedExtraIndex_apply,
    ← s.warmTransportHeldPosition_eq t R hRoute a u i.val i.property.2] at h

end
end BoseEinstein.OpenArmWholePeriodStitch
