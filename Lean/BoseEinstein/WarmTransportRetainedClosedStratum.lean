import BoseEinstein.WarmTransportRetainedMovingStratum
import BoseEinstein.WarmTransportOrderedClosedRouteLaw

/-! The measured retained-set cut of the actual selected closed law
keeps one shared held marginal for both terminal samplers. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "E" => s.warmTransportOrderedClosedRoute t mark hRoot
local notation "S" => s.splitRootFreezeRecord F t.root
local notation "M" => s.warmTransportSplitFreezeRecord t G hRoot
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "retain" => s.warmTransportRetainedMovingSet t

/-- The actual retained-set cut is measurable from the held record
alone, including the untouched auxiliary position. -/
def warmTransportClosedRetainedHeldEvent (r : ℝ) (sites : Set X) : Set Held :=
  {a | a.1 ∈ s.warmTransportRetainedHeldEvent t G hRoot r sites a.2}

local notation "heldEvent" => s.warmTransportClosedRetainedHeldEvent t mark hRoot

theorem measurableSet_warmTransportClosedRetainedHeldEvent (r : ℝ) (sites : Set X)
    (hSites : MeasurableSet sites) : MeasurableSet (heldEvent r sites) := by
  let f (a : Held) := (s.splitRootExposed t.root).symm (a.2, ((M).symm (a.1, fun _ ↦ 0)).1.1)
  change MeasurableSet (f ⁻¹' {z | retain r sites z = G})
  have hE : Measurable (fun a : Held ↦ (M).symm (a.1, fun _ ↦ 0)) :=
    (M).symm.measurable.comp (measurable_fst.prodMk measurable_const)
  exact ((s.splitRootExposed t.root).symm.measurable.comp
    (measurable_snd.prodMk hE.fst.fst)) (s.measurableSet_warmTransportRetainedMovingSet_eq t r sites hSites G)

theorem preimage_warmTransportClosedRetainedHeldEvent (r : ℝ) (sites : Set X) :
    {z : C | retain r sites z.1.1 = G} = E ⁻¹' (Prod.fst ⁻¹' heldEvent r sites) := by
  ext z
  let a := (E z).1
  let u := (E z).2
  have hSplit := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t mark hRoot a u
  have hz : (E).symm (a, u) = z := (E).symm_apply_apply z
  rw [hz] at hSplit
  have hExposed : (s.splitRootExposed t.root).symm ((S z).2, (S z).1.1.1) = z.1.1 :=
    (s.splitRootExposed t.root).symm_apply_apply z.1.1
  let I := (s.warmTransportMovingExposedEquiv t G hRoot)
  let v := u ∘ ((deletionOrderedRouteLabels mark).trans I).symm
  have h : (S z).1 = (M).symm (a.1, v) := congrArg Prod.fst hSplit
  have h' : (S z).2 = a.2 := congrArg Prod.snd hSplit
  rw [h, h'] at hExposed
  have hRetain := s.warmTransportRetainedMovingSet_splitFreezeRecord_symm t G hRoot r sites a.2 a.1 v
  change retain r sites ((s.splitRootExposed t.root).symm (a.2, ((M).symm (a.1, v)).1.1)) =
    retain r sites ((s.splitRootExposed t.root).symm (a.2, ((M).symm (a.1, fun _ ↦ 0)).1.1)) at hRetain
  rw [hExposed] at hRetain
  change retain r sites z.1.1 = G ↔ a.1 ∈ s.warmTransportRetainedHeldEvent t G hRoot r sites a.2
  rw [hRetain]
  rfl

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "ν" => s.warmTransportOrderedHeldMeasure t mark hRoot
local notation "w" => s.warmTransportOrderedClosedRouteWeight t mark hRoot v r reg clearance cap visitors fill
local notation "closed" q => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill q t.selection

set_option maxHeartbeats 1400000 in
/-- Restrict the actual normalized closed branch to the physical
retained-set stratum. The same exact Gibbs section remains conditional
on the measured held marginal. -/
theorem map_normalized_warmTransportPhysicalClosedRecordLaw_restrict_retainedSet
    (hFrozen : Disjoint G F) (sites : Set X) (hSites : MeasurableSet sites)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) :
    let P := ((closed q) univ)⁻¹ • closed q
    ((P.restrict {z : C | retain r sites z.1.1 = G}).map E) =
      ((deletionExteriorMeasure ν ρ (w q)).restrict (heldEvent r sites)) ⊗ₘ
        deletionExteriorConditional ρ (w q) := by
  intro P
  let ν₀ := deletionExteriorMeasure ν ρ (w q)
  let κ := deletionExteriorConditional ρ (w q)
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  have hB := s.measurableSet_warmTransportClosedRetainedHeldEvent t mark hRoot r sites hSites
  have hMap : P.map E = ν₀ ⊗ₘ κ :=
    s.map_normalized_warmTransportPhysicalClosedRecordLaw_orderedRoute t mark hRoot v r reg clearance cap visitors fill
      hFrozen hq hq₁
  rw [s.preimage_warmTransportClosedRetainedHeldEvent t mark hRoot r sites,
    ← Measure.restrict_map (E).measurable (measurable_fst hB), hMap]
  have hInd : Measurable ((heldEvent r sites).indicator (1 : Held → ℝ≥0∞)) := measurable_const.indicator hB
  change (ν₀ ⊗ₘ κ).restrict (Prod.fst ⁻¹' heldEvent r sites) = (ν₀.restrict (heldEvent r sites)) ⊗ₘ κ
  rw [← withDensity_indicator_one hB, Measure.withDensity_compProd hInd,
    ← withDensity_indicator_one (measurable_fst hB)]
  rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
