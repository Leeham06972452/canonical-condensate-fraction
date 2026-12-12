import BoseEinstein.WarmTransportExactAcceptedRoute
import BoseEinstein.WarmTransportFiniteRouteAtoms
import BoseEinstein.WarmTransportConditionedSitePMF
import BoseEinstein.DeletionTransportSampledLabelOverlap
import BoseEinstein.DeletionTransportSubperiodRouteEnvironmentLaw

/-! # Support of the accepted physical labelled draw -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k n base depth : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (marks : Fin (n + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport marks)
  (hFrozen : Disjoint (deletionOrderedRouteSupport marks) t.frozen)
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors quota : ℕ) (fill : s.FreezeArm)
  (hb : 4 ≤ base) (x y : ℕ → Child base) (α : ℝ) (region : Child (base ^ depth) → Set (Torus b.side))

local notation "Held" => s.WarmTransportOrderedHeld t marks hRoot
local notation "leaf" => @warmTransportHeldPhysicalLeaf b k n s t marks hRoot r quota base depth
local notation "good" a => recursivelyGood depth (routePatternLeaf (routeLeafPattern (leaf a) depth))
local notation "child" a => fun (j : ℕ) (_ : j < depth) ↦ routeObstacle_safe_child
  (recursivelyGood_near (depth := depth) (routePatternLeaf (routeLeafPattern (leaf a) depth))) j
local notation "R" => s.warmTransportHeldPhysicalKernel t marks hRoot r quota (depth := depth) hb x y
local notation "Out" => WarmRouteOutput base depth x y
local notation "Labels" => Child (base ^ depth) → Fin (n + 1)
local notation "draw" => s.warmTransportHeldLabelledRoute (depth := depth) t marks hRoot hFrozen
  v r reg clearance cap visitors quota fill hb x y α region
local notation "accept" => {z : Held × (Out × Labels) | z.2.1 ≠ WarmRouteOutput.rejected}

/-- Attach the realised path and unchanged assignment to a physical draw atom. -/
def warmTransportHeldLabelledRouteEmit (a : Held) :
    (GoodRoutePath (good a) x y depth × Labels) ↪ (Out × Labels) where
  toFun z := (WarmRouteOutput.route z.1.val, z.2)
  inj' := fun _ _ h ↦ Prod.ext
    (Subtype.ext (WarmRouteOutput.route.inj (congrArg (fun z : Out × Labels ↦ z.1) h)))
    (congrArg (fun z : Out × Labels ↦ z.2) h)

local notation "emit" a => s.warmTransportHeldLabelledRouteEmit t marks hRoot r quota x y a

/-- On an accepted held record, the original labelled draw gives no mass
to any non-good path, even if the nonrejection set formally contains it. -/
theorem warmTransportHeldLabelledRoute_restrict_eq_range (hα : 0 ≤ α) (a : Held)
    (hA : Accepted depth (good a) (routeObstacle (good a)) x y) :
    (draw hα a).restrict {z : Out × Labels | z.1 ≠ WarmRouteOutput.rejected} =
      (draw hα a).restrict (Set.range (emit a)) := by
  apply Measure.ext_of_singleton
  rintro ⟨p, labels⟩
  rw [Measure.restrict_apply (measurableSet_singleton _), Measure.restrict_apply (measurableSet_singleton _)]
  by_cases h : (p, labels) ∈ Set.range (emit a)
  · obtain ⟨z, hz⟩ := h
    have hAccepted : (p, labels) ∈ {z : Out × Labels | z.1 ≠ WarmRouteOutput.rejected} := by
      rw [← hz]
      change WarmRouteOutput.route z.1.val ≠ WarmRouteOutput.rejected
      intro hImpossible
      cases hImpossible
    have hRange : (p, labels) ∈ Set.range (emit a) := ⟨z, hz⟩
    rw [singleton_inter_of_mem hRange, singleton_inter_of_mem hAccepted]
  · have hn : ({(p, labels)} : Set (Out × Labels)) ∩ Set.range (emit a) = ∅ :=
      singleton_inter_of_notMem h
    rw [hn, measure_empty]
    cases p with
    | rejected =>
      rw [singleton_inter_of_notMem, measure_empty]
      exact fun hn ↦ hn rfl
    | route p =>
      have hNo : ∀ q : GoodRoutePath (good a) x y depth, q.val ≠ p :=
        fun q he ↦ h ⟨(q, labels), Prod.ext (congrArg WarmRouteOutput.route he) rfl⟩
      have hZero : R a {(WarmRouteOutput.route p : Out)} = 0 := by
        rw [s.warmTransportHeldPhysicalKernel_eq_sum_acceptedRouteMass t marks hRoot r quota hb x y a hA,
          Measure.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro q _
        have hDiff : (WarmRouteOutput.route q.val : Out) ≠ WarmRouteOutput.route p :=
          fun hq ↦ hNo q (WarmRouteOutput.route.inj hq)
        simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), hDiff]
      rw [singleton_inter_of_mem (show (WarmRouteOutput.route p, labels) ∈
          {z : Out × Labels | z.1 ≠ WarmRouteOutput.rejected} from fun hq ↦ by cases hq),
        s.warmTransportHeldLabelledRoute_singleton t marks hRoot hFrozen v r reg clearance cap visitors quota
          fill hb x y α region hα a, hZero, zero_mul]

/-- An accepted recursive endpoint chain has the full original mass of the
labelled draw, including any labels of weight zero. -/
theorem warmTransportHeldLabelledRoute_accepted_mass (hα : 0 ≤ α) (a : Held)
    (hA : Accepted depth (good a) (routeObstacle (good a)) x y) :
    draw hα a (Prod.mk a ⁻¹' accept) = 1 := by
  have hGood : (good a) = recursivelyGood depth (leaf a) :=
    recursivelyGood_routePatternLeaf_eq (leaf a)
  have hChain : Accepted depth (recursivelyGood depth (leaf a))
      (routeObstacle (recursivelyGood depth (leaf a))) x y := by simpa only [hGood] using hA
  have hReal := s.warmTransportHeldLabelledRoute_acceptance t marks hRoot hFrozen v r reg clearance
    cap visitors quota fill hb x y α region hα a
  rw [s.warmTransportHeldPhysicalKernel_acceptance t marks hRoot r quota hb x y,
    indicator_of_mem (show a ∈ {a | Accepted depth (recursivelyGood depth (leaf a))
      (routeObstacle (recursivelyGood depth (leaf a))) x y} from hChain)] at hReal
  unfold warmTransportRouteAcceptance at hReal
  rw [measureReal_def] at hReal
  have hFinite : draw hα a (Prod.mk a ⁻¹' accept) ≠ ∞ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hFinite, hReal, ENNReal.ofReal_one]

/-- The emitted path-label atom is exactly its real accepted-route weight
times the product of the actual site PMFs. -/
theorem warmTransportHeldLabelledRoute_emit_atom (hα : 0 ≤ α) (a : Held)
    (hA : Accepted depth (good a) (routeObstacle (good a)) x y)
    (p : GoodRoutePath (good a) x y depth) (i : Labels) :
    let site := s.warmTransportOrderedSitePMF (base := base) (depth := depth)
      t marks hRoot hFrozen v r reg clearance cap visitors fill α (torusMeshCell b.side) region
      (measurableSet_torusMeshCell b.side) (ancestor x depth) (ancestor y depth) hα a
    draw hα a {(emit a) (p, i)} = ENNReal.ofReal
      (acceptedRouteMass hb hA (child a) depth p * deletionLabelAssignmentMass (fun j ↦ (site j).toMeasure) i) := by
  intro site
  change draw hα a {(WarmRouteOutput.route p.val, i)} = _
  rw [s.warmTransportHeldLabelledRoute_singleton t marks hRoot hFrozen v r reg clearance cap visitors quota
    fill hb x y α region hα a,
    warmPhysicalRouteKernel_singleton_acceptedRouteMass hb x y leaf
      (s.measurableSet_warmTransportHeldPhysicalLeaf t marks hRoot r quota) a hA p,
    ENNReal.ofReal_mul (acceptedRouteMass_nonneg hb hA (child a) depth p)]
  congr 1
  unfold deletionLabelAssignmentMass
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), Measure.pi_singleton]
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg (fun μ : Measure (Fin (n + 1)) ↦ μ {i j})
    (s.warmTransportOrderedSitePMF_toMeasure t marks hRoot hFrozen v r reg clearance cap visitors fill α
      (torusMeshCell b.side) region (measurableSet_torusMeshCell b.side) (ancestor x depth) (ancestor y depth) hα a j).symm

/-- Every positive emitted atom has the actual physical home assignment
needed by the ordered threshold-resampling readout. -/
theorem warmTransportHeldLabelledRoute_emit_home (hα : 0 ≤ α) (a : Held)
    (hA : Accepted depth (good a) (routeObstacle (good a)) x y)
    (hQuota : 1 < quota) (sites : Set (Torus b.side))
    (hSites : ∀ j : Child (base ^ depth), torusMeshCell b.side j ⊆ sites)
    (ha : a ∈ s.warmTransportClosedRetainedHeldEvent t marks hRoot r sites)
    (p : GoodRoutePath (good a) x y depth) (i : Labels)
    (hEnd : ∀ j, j = ancestor x depth ∨ j = ancestor y depth →
      0 < deletionLabelWeight
        (s.warmTransportOrderedEndpointLabelWeight t marks hRoot hFrozen v r reg clearance cap visitors fill
          α (torusMeshCell b.side j) (region j)) a) :
    let site := s.warmTransportOrderedSitePMF (base := base) (depth := depth)
      t marks hRoot hFrozen v r reg clearance cap visitors fill α (torusMeshCell b.side) region
      (measurableSet_torusMeshCell b.side) (ancestor x depth) (ancestor y depth) hα a
    0 < acceptedRouteMass hb hA (child a) depth p * deletionLabelAssignmentMass (fun j ↦ (site j).toMeasure) i →
    ∀ j ∈ p.val.val.support.toFinset,
      torusRouteHome b.side (pow_pos (by omega : 0 < base) depth)
        (s.warmTransportOrderedIncomingAnchor t marks hRoot hFrozen a (i j)) = j := by
  intro site hPos j hj
  have hAtom := s.warmTransportHeldLabelledRoute_emit_atom t marks hRoot hFrozen
    v r reg clearance cap visitors quota fill hb x y α region hα a hA p i
  have hh : 0 < draw hα a {(WarmRouteOutput.route p.val, i)} := by
    change 0 < draw hα a {(emit a) (p, i)}
    rw [hAtom]
    exact ENNReal.ofReal_pos.mpr hPos
  have hMem := s.warmTransportHeldLabelledRoute_assign_support t marks hRoot hFrozen
    v r reg clearance cap visitors quota fill hb x y α region hα sites hSites hQuota a ha p.val i hEnd hh
    j (List.mem_toFinset.mp hj)
  apply (torusRouteHome_eq_iff b.side (pow_pos (by omega : 0 < base) depth) _ j).2
  exact (Finset.mem_filter.mp hMem).2

end
end BoseEinstein.OpenArmWholePeriodStitch
