import BoseEinstein.WarmTransportHeldRouteHomeSupply

/-! # Accepted paths retain their original finite weights -/

namespace BoseEinstein.GoodSiteRouting

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

variable {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base)

local notation "Output" => WarmRouteOutput base depth x y
local notation "good" P => recursivelyGood depth (routePatternLeaf P)
local notation "child" P => fun (j : ℕ) (_ : j < depth) ↦
  routeObstacle_safe_child (recursivelyGood_near (depth := depth) (routePatternLeaf P)) j

variable {E : Type*} [MeasurableSpace E]
  (leaf : E → (j : ℕ) → Child (base ^ j) → Prop)
  (hLeaf : ∀ u : Child (base ^ depth), MeasurableSet {e | leaf e depth u})

/-- The physical kernel at an accepted record is the exact atomic
accepted-route law on the actual fine shortage pattern. -/
theorem warmPhysicalRouteKernel_eq_sum_acceptedRouteMass (a : E) :
    let P := routeLeafPattern (leaf a) depth
    ∀ hA : Accepted depth (good P) (routeObstacle (good P)) x y,
      warmPhysicalRouteKernel hb x y leaf hLeaf a =
        ∑ p : GoodRoutePath (good P) x y depth,
          ENNReal.ofReal (acceptedRouteMass hb hA (child P) depth p) •
            Measure.dirac (WarmRouteOutput.route p.val : Output) := by
  intro P hA
  change warmPhysicalRoutePatternLaw hb x y P = _
  rw [warmPhysicalRoutePatternLaw, dite_eq_left hA]

theorem warmPhysicalRouteKernel_patternAccepted_of_acceptance_one (a : E)
    (h : warmTransportRouteAcceptance (warmPhysicalRouteKernel hb x y leaf hLeaf)
      (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) a = 1) :
    let P := routeLeafPattern (leaf a) depth
    Accepted depth (good P) (routeObstacle (good P)) x y := by
  intro P
  have hGood : (good P) = recursivelyGood depth (leaf a) := recursivelyGood_routePatternLeaf_eq (leaf a)
  rw [hGood]
  rw [warmPhysicalRouteKernel_acceptance] at h
  by_contra hA
  have hNot : a ∉ {e | Accepted depth (recursivelyGood depth (leaf e))
    (routeObstacle (recursivelyGood depth (leaf e))) x y} := hA
  rw [indicator_of_notMem hNot] at h
  exact zero_ne_one h

/-- Any indexed good path has its original atom with no additional
conditioning factor on an accepted held record. -/
theorem warmPhysicalRouteKernel_singleton_acceptedRouteMass (a : E) :
    let P := routeLeafPattern (leaf a) depth
    ∀ (hA : Accepted depth (good P) (routeObstacle (good P)) x y)
      (p : GoodRoutePath (good P) x y depth),
      warmPhysicalRouteKernel hb x y leaf hLeaf a {(WarmRouteOutput.route p.val : Output)} =
        ENNReal.ofReal (acceptedRouteMass hb hA (child P) depth p) := by
  intro P hA p
  rw [warmPhysicalRouteKernel_eq_sum_acceptedRouteMass hb x y leaf hLeaf a hA, Measure.finsetSum_apply]
  rw [Finset.sum_eq_single p]
  · simp [Measure.smul_apply]
  · intro q _ hq
    have hn : (WarmRouteOutput.route q.val : Output) ≠ WarmRouteOutput.route p.val :=
      fun h ↦ hq (Subtype.ext (WarmRouteOutput.route.inj h))
    simp [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), hn]
  · exact fun hp ↦ False.elim (hp (Finset.mem_univ _))

end
end BoseEinstein.GoodSiteRouting

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped ENNReal

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k n base depth : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (marks : Fin (n + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport marks)
  (r : ℝ) (quota : ℕ)

local notation "Held" => s.WarmTransportOrderedHeld t marks hRoot
local notation "leaf" => @warmTransportHeldPhysicalLeaf b k n s t marks hRoot r quota base depth
local notation "pattern" a => routeLeafPattern (leaf a) depth
local notation "good" a => recursivelyGood depth (routePatternLeaf (pattern a))
local notation "child" a => fun (j : ℕ) (_ : j < depth) ↦
  routeObstacle_safe_child (recursivelyGood_near (depth := depth) (routePatternLeaf (pattern a))) j

theorem warmTransportHeldPhysicalKernel_eq_sum_acceptedRouteMass
    (hb : 4 ≤ base) (x y : ℕ → Child base) (a : Held)
    (hA : Accepted depth (good a) (routeObstacle (good a)) x y) :
    s.warmTransportHeldPhysicalKernel t marks hRoot r quota (depth := depth) hb x y a =
      ∑ p : GoodRoutePath (good a) x y depth,
        ENNReal.ofReal (acceptedRouteMass hb hA (child a) depth p) •
          Measure.dirac (WarmRouteOutput.route p.val) :=
  warmPhysicalRouteKernel_eq_sum_acceptedRouteMass hb x y leaf
    (s.measurableSet_warmTransportHeldPhysicalLeaf t marks hRoot r quota) a hA

theorem warmTransportHeldPhysicalKernel_patternAccepted_of_acceptance_one
    (hb : 4 ≤ base) (x y : ℕ → Child base) (a : Held)
    (h : warmTransportRouteAcceptance
      (s.warmTransportHeldPhysicalKernel t marks hRoot r quota (depth := depth) hb x y)
      (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) a = 1) :
    Accepted depth (good a) (routeObstacle (good a)) x y :=
  warmPhysicalRouteKernel_patternAccepted_of_acceptance_one hb x y leaf
    (s.measurableSet_warmTransportHeldPhysicalLeaf t marks hRoot r quota) a h

/-- The home-label lower bound holds for every indexed good path in the
original finite mixture, including paths whose individual atom is zero. -/
theorem warmTransportHeldPhysicalPattern_homeLabelSupply
    (hFrozen : Disjoint (deletionOrderedRouteSupport marks) t.frozen)
    (unmarked α : ℝ) (hRound : quota = warmRoundedMarkQuota unmarked α r) (hQuota : 1 < quota)
    {sites : Set (Torus b.side)} (hSites : ∀ j : Child (base ^ depth), torusMeshCell b.side j ⊆ sites)
    (a : Held) (ha : a ∈ s.warmTransportClosedRetainedHeldEvent t marks hRoot r sites)
    {x y : ℕ → Child base} (p : GoodRoutePath (good a) x y depth) (j : Child (base ^ depth))
    (hj : j ∈ p.val.val.support) :
    (unmarked / 160) * α * r ^ 3 / 2 ≤
      (s.warmTransportOrderedHomeLabels t marks hRoot hFrozen (torusMeshCell b.side j) a).card := by
  have hGood : (good a) = recursivelyGood depth (leaf a) := recursivelyGood_routePatternLeaf_eq (leaf a)
  have hLeaf : ¬ leaf a depth j :=
    (recursivelyGood_at_depth depth (leaf a) j).mp (hGood ▸ p.property j hj)
  have hCount : (quota : ℝ≥0∞) ≤ s.warmTransportHeldCompactCount t marks hRoot r (torusMeshCell b.side j) a :=
    le_of_not_gt fun h ↦ hLeaf ((s.warmTransportHeldPhysicalLeaf_at_depth t marks hRoot r quota a j).mpr h)
  have hCeil : (unmarked / 160) * α * r ^ 3 ≤ (quota : ℝ) := by
    rw [hRound]
    unfold warmRoundedMarkQuota
    convert Nat.le_ceil (α * (unmarked * r ^ 3) / 160) using 1
    ring
  exact (div_le_div_of_nonneg_right hCeil (by norm_num : (0 : ℝ) ≤ 2)).trans
    (s.warmTransportHeldCompactCount_halfQuota_le_homeLabelCard t marks hRoot hFrozen r (hSites j)
      ha hQuota hCount)

end
end BoseEinstein.OpenArmWholePeriodStitch
