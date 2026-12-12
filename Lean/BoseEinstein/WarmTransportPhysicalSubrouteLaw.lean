import BoseEinstein.WarmTransportOrderedRouteErase
import BoseEinstein.WarmTransportOrderedClosedRouteLaw

/-! A route chosen from the retained environment uses the same physical
Gibbs conditional after fixing the retained positions off that route. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section
set_option quotPrecheck false

variable {b : Box} {k n m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (route : Fin (m + 1) ↪ s.Active) (hRoute : t.root ∉ deletionOrderedRouteSupport route)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "AllHeld" => s.WarmTransportOrderedHeld t all hAll
local notation "RouteHeld" => s.WarmTransportOrderedHeld t route hRoute
local notation "EA" => s.warmTransportOrderedClosedRoute t all hAll
local notation "ER" => s.warmTransportOrderedClosedRoute t route hRoute

private theorem warmTransportOrderedClosedRoute_held_eq_of_fixed (p q : C)
    (hPos : ∀ j : s.Exposed, (∀ i, j ≠ s.rootExposedVertex (all i)) → p.1.1 j = q.1.1 j)
    (hExt : p.1.2 = q.1.2) (hFrozen : p.2 = q.2) : (EA p).1 = (EA q).1 := by
  have hRootPos : p.1.1 (s.rootExposedVertex t.root) = q.1.1 (s.rootExposedVertex t.root) := by
    apply hPos
    intro i he
    have hEq : t.root = all i := by
      exact rootExposedVertex_injective s he
    exact hAll (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hEq.symm⟩)
  change
    (((fun j : s.WarmTransportFixedExposed t (deletionOrderedRouteSupport all) hAll ↦ p.1.1 j.val.val,
      p.1.2), p.2), p.1.1 (s.rootExposedVertex t.root)) =
    (((fun j : s.WarmTransportFixedExposed t (deletionOrderedRouteSupport all) hAll ↦ q.1.1 j.val.val,
      q.1.2), q.2), q.1.1 (s.rootExposedVertex t.root))
  rw [hRootPos, hExt, hFrozen]
  congr 3
  funext j
  apply hPos
  intro i he
  exact j.property ⟨deletionOrderedRouteLabels all i, Subtype.ext he.symm⟩

/-- Extract the full retained environment from the fine route environment.
The coordinates still moving on the fine route can be filled with zero. -/
def warmTransportHeldOfSubroute (a : RouteHeld) : AllHeld :=
  (EA ((ER).symm (a, fun _ ↦ 0))).1

theorem measurable_warmTransportHeldOfSubroute :
    Measurable (s.warmTransportHeldOfSubroute t all hAll route hRoute) :=
  ((EA).measurable.comp ((ER).symm.measurable.comp (measurable_id.prodMk measurable_const))).fst

/-- Moving on a subroute leaves the observed full retained environment
unchanged, point by point. -/
theorem warmTransportHeldOfSubroute_eq
    (hSubset : deletionOrderedRouteSupport route ⊆ deletionOrderedRouteSupport all)
    (a : RouteHeld) (u : Fin (m + 1) → X) :
    (EA ((ER).symm (a, u))).1 = s.warmTransportHeldOfSubroute t all hAll route hRoute a := by
  let p := (ER).symm (a, u)
  let q := (ER).symm (a, fun _ ↦ 0)
  let Y := s.OpenRootFreezeRecord t.root F
  have hP := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t route hRoute a u
  have hQ := s.splitRootFreezeRecord_warmTransportOrderedClosedRoute_symm t route hRoute a (fun _ ↦ 0)
  have hPE : p.1.2 = a.1.1.2 := congrArg (fun z : Y × X ↦ z.1.1.2) hP
  have hQE : q.1.2 = a.1.1.2 := congrArg (fun z : Y × X ↦ z.1.1.2) hQ
  have hPF : p.2 = a.1.2 := congrArg (fun z : Y × X ↦ z.1.2) hP
  have hQF : q.2 = a.1.2 := congrArg (fun z : Y × X ↦ z.1.2) hQ
  refine s.warmTransportOrderedClosedRoute_held_eq_of_fixed t all hAll p q ?_
    (hPE.trans hQE.symm) (hPF.trans hQF.symm)
  intro j hj
  apply s.warmTransportOrderedClosedRoute_symm_off_route t route hRoute a u (fun _ ↦ 0) j
  intro i he
  obtain ⟨l, -, hl⟩ := Finset.mem_map.mp (hSubset (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  exact hj l (he.trans (congrArg s.rootExposedVertex hl.symm))

theorem warmTransportHeldOfSubroute_eq_comp
    (hSubset : deletionOrderedRouteSupport route ⊆ deletionOrderedRouteSupport all) :
    (Prod.fst ∘ EA : C → AllHeld) =
      s.warmTransportHeldOfSubroute t all hAll route hRoute ∘ Prod.fst ∘ ER := by
  funext p
  have h := s.warmTransportHeldOfSubroute_eq t all hAll route hRoute hSubset (ER p).1 (ER p).2
  rwa [(ER).symm_apply_apply] at h

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "ν" => s.warmTransportOrderedHeldMeasure t route hRoute
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "w" => s.warmTransportOrderedClosedRouteWeight t route hRoute v r reg clearance cap visitors fill
local notation "closed" q => s.warmTransportPhysicalClosedRecordLaw F v r reg clearance cap visitors fill q t.selection

/-- Weight by a path-and-label atom or any other measured function of the
retained record. Only the exterior marginal of the subroute changes. -/
theorem map_weighted_normalized_warmTransportPhysicalClosedRecordLaw_subroute
    (hSubset : deletionOrderedRouteSupport route ⊆ deletionOrderedRouteSupport all)
    (hFrozen : Disjoint (deletionOrderedRouteSupport route) F)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (g : AllHeld → ℝ≥0∞) (hg : Measurable g) :
    let P := ((closed q) univ)⁻¹ • closed q
    (P.withDensity (g ∘ Prod.fst ∘ EA)).map ER =
      ((deletionExteriorMeasure ν ρ (w q)).withDensity
        (g ∘ s.warmTransportHeldOfSubroute t all hAll route hRoute)) ⊗ₘ
        deletionExteriorConditional ρ (w q) := by
  intro P
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite _
  let f := g ∘ s.warmTransportHeldOfSubroute t all hAll route hRoute
  have hf : Measurable f := hg.comp (s.measurable_warmTransportHeldOfSubroute t all hAll route hRoute)
  have hMap := s.map_normalized_warmTransportPhysicalClosedRecordLaw_orderedRoute
    t route hRoute v r reg clearance cap visitors fill hFrozen hq hq₁
  have he : MeasurePreserving ER P (P.map ER) := ⟨(ER).measurable, rfl⟩
  change (P.withDensity (g ∘ (Prod.fst ∘ EA))).map ER = _
  rw [s.warmTransportHeldOfSubroute_eq_comp t all hAll route hRoute hSubset]
  change (P.withDensity ((f ∘ Prod.fst) ∘ ER)).map ER = _
  rw [map_withDensity_comp_of_preserving he (hf.comp measurable_fst), hMap, Measure.withDensity_compProd hf]
  rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
