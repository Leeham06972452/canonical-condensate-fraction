import BoseEinstein.WarmTransportHeldPhysicalRoute
import BoseEinstein.WarmTransportPhysicalRouteMarks

/-! # Label draws on the original held recursive route -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1500000

variable {b : Box} {k n base depth : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (retained : Fin (n + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport retained)
  (hFrozen : Disjoint (deletionOrderedRouteSupport retained) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors quota : ℕ) (fill : s.FreezeArm)

local notation "Held" => s.WarmTransportOrderedHeld t retained hRoot
local notation "Site" => Child (base ^ depth)

variable (hb : 4 ≤ base) (x y : ℕ → Child base) (α : ℝ)
  (region : Child (base ^ depth) → Set (Torus b.side))

local notation "DrawPath" => WarmRouteOutput base depth x y
local notation "Labels" => Site → Fin (n + 1)
local notation "R" => s.warmTransportHeldPhysicalKernel t retained hRoot r quota (depth := depth) hb x y
local notation "home" => torusMeshCell b.side (m := base ^ depth)
local notation "siteDraw" => s.warmTransportOrderedSiteLabelKernel (base := base) (depth := depth)
  t retained hRoot hFrozen v r reg clearance cap visitors fill α home region
  (measurableSet_torusMeshCell b.side) (ancestor x depth) (ancestor y depth)

/-- First run the original physical route. Then sample the retained labels
with the canonical terminal weights and the ordinary interior label laws. -/
def warmTransportHeldLabelledRoute (hα : 0 ≤ α) : Kernel Held (DrawPath × Labels) :=
  letI : ∀ j : Site, IsMarkovKernel ((siteDraw j).comap (Prod.fst : Held × DrawPath → Held) measurable_fst) :=
    fun j ↦ by
      let := s.isMarkovKernel_warmTransportOrderedSiteLabelKernel (base := base) (depth := depth)
        t retained hRoot hFrozen v r reg clearance cap visitors fill α home region
        (measurableSet_torusMeshCell b.side) (ancestor x depth) (ancestor y depth) hα j
      infer_instance
  warmTransportRouteLabelDraw R (fun j ↦ (siteDraw j).comap Prod.fst measurable_fst)

local notation "draw" => s.warmTransportHeldLabelledRoute (depth := depth)
  t retained hRoot hFrozen v r reg clearance cap visitors quota fill hb x y α region

instance isMarkovKernel_warmTransportHeldLabelledRoute (hα : 0 ≤ α) : IsMarkovKernel (draw hα) := by
  unfold warmTransportHeldLabelledRoute
  infer_instance

/-- The route marginal is the original physical kernel at every held record. -/
theorem warmTransportHeldLabelledRoute_fst (hα : 0 ≤ α) (a : Held) :
    (draw hα a).fst = R a := by
  unfold warmTransportHeldLabelledRoute
  rw [warmTransportRouteLabelDraw_apply, Measure.fst_compProd]

/-- Adding actual labels preserves the exact original rejection probability. -/
theorem warmTransportHeldLabelledRoute_acceptance (hα : 0 ≤ α) (a : Held) :
    warmTransportRouteAcceptance (draw hα) {z : Held × (DrawPath × Labels) | z.2.1 ≠ WarmRouteOutput.rejected} a =
      warmTransportRouteAcceptance R (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) a := by
  let accepted : Set DrawPath := {WarmRouteOutput.rejected}ᶜ
  have hAccepted : MeasurableSet accepted := (measurableSet_singleton _).compl
  change (draw hα a).real (Prod.fst ⁻¹' accepted) = (R a).real accepted
  rw [Measure.real_def, Measure.real_def, ← Measure.map_apply (μ := draw hα a) measurable_fst hAccepted]
  have hMarginal : (draw hα a).fst = R a :=
    s.warmTransportHeldLabelledRoute_fst t retained hRoot hFrozen v r reg clearance cap visitors quota
      fill hb x y α region hα a
  exact congrArg (fun μ : Measure DrawPath ↦ (μ accepted).toReal) hMarginal

/-- The actual atom factors into the original path mass and the exact site-label masses. -/
theorem warmTransportHeldLabelledRoute_singleton (hα : 0 ≤ α) (a : Held) (p : DrawPath) (i : Labels) :
    draw hα a {(p, i)} = R a {p} * ∏ j, siteDraw j a {i j} := by
  unfold warmTransportHeldLabelledRoute
  rw [warmTransportRouteLabelDraw_singleton]
  rfl

local notation "homeLabels" => s.warmTransportOrderedHomeLabels t retained hRoot hFrozen
local notation "weight" => s.warmTransportOrderedEndpointLabelWeight t retained hRoot hFrozen
  v r reg clearance cap visitors fill

/-- A positive joint route atom uses a retained home label at every visited
site if the terminal weights are positive. The route quota supplies the
nonempty label sets for the interior draws. -/
theorem warmTransportHeldLabelledRoute_assign_support (hα : 0 ≤ α)
    (sites : Set (Torus b.side)) (hSites : ∀ j : Site, home j ⊆ sites) (hQuota : 1 < quota)
    (a : Held) (ha : a ∈ s.warmTransportClosedRetainedHeldEvent t retained hRoot r sites)
    (p : (periodicGrid (base ^ depth)).Path (ancestor x depth) (ancestor y depth)) (i : Labels)
    (hEnd : ∀ j, j = ancestor x depth ∨ j = ancestor y depth →
      0 < deletionLabelWeight (weight α (home j) (region j)) a)
    (h : 0 < draw hα a {(WarmRouteOutput.route p, i)}) :
    ∀ j ∈ p.val.support, i j ∈ homeLabels (home j) a := by
  rw [s.warmTransportHeldLabelledRoute_singleton t retained hRoot hFrozen v r reg clearance cap visitors quota
    fill hb x y α region hα] at h
  have hPath : 0 < R a {WarmRouteOutput.route p} := by
    by_contra hZero
    rw [le_antisymm (le_of_not_gt hZero) bot_le, zero_mul] at h
    exact (lt_irrefl _) h
  have hHomes := s.ae_warmTransportHeldPhysicalKernel_homeLabels_nonempty t retained hRoot r quota hb x y
    hFrozen sites hSites ha hQuota
  have hNonempty : ∀ j ∈ p.val.support, (homeLabels (home j) a).Nonempty := by
    by_contra hBad
    rw [ae_iff] at hHomes
    apply hPath.not_ge
    rw [← hHomes]
    apply measure_mono
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact hBad
  intro j hj
  have hLabel : 0 < siteDraw j a {i j} := by
    by_contra hZero
    have hz : siteDraw j a {i j} = 0 := le_antisymm (le_of_not_gt hZero) bot_le
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero] at h
    exact (lt_irrefl _) h
  exact s.mem_warmTransportOrderedHomeLabels_of_siteLabel_pos (base := base) (depth := depth)
    t retained hRoot hFrozen v r reg clearance cap visitors fill α home region
    (measurableSet_torusMeshCell b.side) (ancestor x depth) (ancestor y depth) a j
    (hEnd j) (fun _ _ ↦ hNonempty j hj) (i j) hLabel

end
end BoseEinstein.OpenArmWholePeriodStitch
