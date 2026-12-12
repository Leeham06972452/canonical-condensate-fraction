import BoseEinstein.WarmTransportFiniteRouteAtoms

/-! # The finite atoms of the physical route use distinct original marks -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped ENNReal

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k n base depth : ℕ}
  (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (retained : Fin (n + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport retained)
  (hFrozen : Disjoint (deletionOrderedRouteSupport retained) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Held" => s.WarmTransportOrderedHeld t retained hRoot
local notation "Site" => Child (base ^ depth)
local notation "X" => Torus b.side
local notation "labels" => s.warmTransportOrderedHomeLabels t retained hRoot hFrozen
local notation "w" => s.warmTransportOrderedEndpointLabelWeight t retained hRoot hFrozen v r reg clearance cap visitors fill

variable {α : ℝ} (home region : Site → Set X) (hHome : ∀ j, MeasurableSet (home j))
  (j₁ j₂ : Site) (hb : 4 ≤ base) (obstacle : Finset (Child base) → Option (Obstacle base))
  (hObstacle : ∀ D u, Safe (obstacle D) u → u ∉ D) (x y : ℕ → Child base)
  (Good : Held → (j : ℕ) → Child (base ^ j) → Prop)
  (hGood : ∀ j (u : Child (base ^ j)), MeasurableSet {a | Good a j u})

local notation "draw" => s.warmTransportOrderedPhysicalRouteDraw t retained hRoot hFrozen v r reg clearance cap
  visitors fill α home region hHome j₁ j₂ hb obstacle hObstacle x y Good hGood

/-- On a usable held record, a positive atom identifies one fixed injective
ordered subroute of the retained physical marks. -/
theorem exists_warmTransportOrderedPhysicalRouteDraw_order (hα : 0 ≤ α)
    (a : Held) (p : (periodicGrid (base ^ depth)).Path (ancestor x depth) (ancestor y depth))
    (assign : Site → Fin (n + 1)) (_hDisjoint : ∀ i j, i ≠ j → Disjoint (home i) (home j))
    (_hEnd : ∀ j, j = j₁ ∨ j = j₂ → 0 < deletionLabelWeight (w α (home j) (region j)) a)
    (_hInt : ∀ j ∈ p.val.support, j ≠ j₁ → j ≠ j₂ → (labels (home j) a).Nonempty)
    (_hPos : 0 < draw hα a {(WarmRouteOutput.route p, assign)}) :
    ∃ ordered : Fin (p.val.length + 1) ↪ Fin (n + 1),
      (∀ i, ordered i = assign (p.val.getVert i)) ∧
      let route := ordered.trans retained
      deletionOrderedRouteSupport route ⊆ deletionOrderedRouteSupport retained ∧
      t.root ∉ deletionOrderedRouteSupport route ∧
      Disjoint (deletionOrderedRouteSupport route) t.frozen :=
  let hAssign := s.warmTransportOrderedPhysicalRouteDraw_assign_support t retained hRoot hFrozen
    v r reg clearance cap visitors fill α home region hHome j₁ j₂ hb obstacle hObstacle x y Good hGood
    hα a p assign _hEnd _hInt _hPos
  let hInj := s.injective_warmTransportPhysicalRouteLabels t retained hRoot hFrozen
    home p a assign _hDisjoint hAssign
  let hSub := s.warmTransportPhysicalRouteMarks_support_subset t retained hRoot hFrozen
    home p a assign _hDisjoint hAssign
  ⟨warmPathAssignedLabels p assign hInj, fun _ ↦ rfl, hSub, fun h ↦ hRoot (hSub h), hFrozen.mono_left hSub⟩

/-- A label assignment that identifies two visited sites has zero accepted mass
once the acceptance test guarantees that every visited site has a usable draw. -/
theorem withDensity_warmTransportPhysicalRouteAtom_eq_zero_of_not_injective (hα : 0 ≤ α)
    (P : Measure Held)
    (p : (periodicGrid (base ^ depth)).Path (ancestor x depth) (ancestor y depth))
    (assign : Site → Fin (n + 1))
    {A : Set (Held × (WarmRouteOutput base depth x y × (Site → Fin (n + 1))))}
    (_hDisjoint : ∀ i j, i ≠ j → Disjoint (home i) (home j))
    (_hEnd : ∀ a, (a, (WarmRouteOutput.route p, assign)) ∈ A →
      ∀ j, j = j₁ ∨ j = j₂ → 0 < deletionLabelWeight (w α (home j) (region j)) a)
    (_hInt : ∀ a, (a, (WarmRouteOutput.route p, assign)) ∈ A →
      ∀ j ∈ p.val.support, j ≠ j₁ → j ≠ j₂ → (labels (home j) a).Nonempty)
    (_hNot : ¬ Function.Injective (fun i : Fin (p.val.length + 1) ↦ assign (p.val.getVert i))) :
    P.withDensity (deletionAcceptedRouteAtom (draw hα) A (WarmRouteOutput.route p, assign)) = 0 :=
  let d := (WarmRouteOutput.route p, assign)
  let hZero : deletionAcceptedRouteAtom (draw hα) A d = 0 := funext fun a ↦
    Classical.byCases
      (fun hA : (a, d) ∈ A ↦
        let hz : draw hα a {d} = 0 := Classical.byContradiction fun hne ↦
          (s.exists_warmTransportOrderedPhysicalRouteDraw_order t retained hRoot hFrozen v r reg clearance
            cap visitors fill home region hHome j₁ j₂ hb obstacle hObstacle x y Good hGood hα a p assign
            _hDisjoint (_hEnd a hA) (_hInt a hA) (pos_iff_ne_zero.mpr hne)).elim fun order hOrder ↦
              _hNot fun i j hij ↦ order.injective ((hOrder.1 i).trans (hij.trans (hOrder.1 j).symm))
        (indicator_of_mem (show a ∈ {z | (z, d) ∈ A} from hA) (fun z ↦ draw hα z {d})).trans hz)
      (fun hA ↦ indicator_of_notMem (show a ∉ {z | (z, d) ∈ A} from hA) _)
  (congrArg P.withDensity hZero).trans withDensity_zero

end
end BoseEinstein.OpenArmWholePeriodStitch
