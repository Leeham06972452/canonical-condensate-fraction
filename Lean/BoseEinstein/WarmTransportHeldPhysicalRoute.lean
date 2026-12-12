import BoseEinstein.WarmTransportHeldCompactCount
import BoseEinstein.WarmTransportRetainedPhysicalKernel

/-! The original recursive route is sampled from the physical held section. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1700000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (r : ℝ) (quota : ℕ)

local notation "F" => t.frozen
local notation "G" => deletionOrderedRouteSupport mark
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "X" => Torus b.side
local notation "home" => torusMeshCell b.side
local notation "count" => s.warmTransportHeldCompactCount t mark hRoot r

/-- The physical shortage predicate read from the held record. -/
def warmTransportHeldPhysicalLeaf {base depth : ℕ} (a : Held) (l : ℕ) (v : Child (base ^ l)) : Prop :=
  ∃ hv : ∀ i, (v i).val < base ^ depth,
    count (home (fun i ↦ ⟨(v i).val, hv i⟩)) a < (quota : ℝ≥0∞)

local notation "leaf[" base "," depth "]" => @warmTransportHeldPhysicalLeaf b k m s t mark hRoot r quota base depth

theorem measurableSet_warmTransportHeldPhysicalLeaf {base depth l : ℕ} (v : Child (base ^ l)) :
    MeasurableSet {a | leaf[base, depth] a l v} := by
  by_cases hv : ∀ i, (v i).val < base ^ depth
  · have hSet : {a | leaf[base, depth] a l v} =
        {a | count (home (fun i ↦ ⟨(v i).val, hv i⟩)) a < (quota : ℝ≥0∞)} := by
      ext a
      exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨hv, ha⟩⟩
    rw [hSet]
    exact measurableSet_lt
      (s.measurable_warmTransportHeldCompactCount t mark hRoot r (measurableSet_torusMeshCell _ _))
      measurable_const
  · simp [warmTransportHeldPhysicalLeaf, hv]

theorem warmTransportHeldPhysicalLeaf_at_depth {base depth : ℕ} (a : Held) (v : Child (base ^ depth)) :
    leaf[base, depth] a depth v ↔ count (home v) a < (quota : ℝ≥0∞) := by
  constructor
  · rintro ⟨hv, h⟩
    have he : (fun i ↦ (⟨(v i).val, hv i⟩ : Fin (base ^ depth))) = v :=
      funext fun i ↦ Fin.ext rfl
    simpa only [he] using h
  · exact fun h ↦ ⟨fun i ↦ (v i).isLt, h⟩

variable {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base)

local notation "Path" => WarmRouteOutput base depth x y

/-- The held-coordinate presentation retains the recursive sampler's
original route weights and rejection outcome. -/
abbrev warmTransportHeldPhysicalKernel : Kernel Held Path :=
  warmPhysicalRouteKernel hb x y (leaf[base, depth])
    (s.measurableSet_warmTransportHeldPhysicalLeaf t mark hRoot r quota)

local notation "R" => s.warmTransportHeldPhysicalKernel t mark hRoot r quota (depth := depth) hb x y

theorem warmTransportHeldPhysicalKernel_acceptance (a : Held) :
    warmTransportRouteAcceptance R (Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ) a =
      {a | Accepted depth (recursivelyGood depth (leaf[base, depth] a))
        (routeObstacle (recursivelyGood depth (leaf[base, depth] a))) x y}.indicator (fun _ ↦ 1) a :=
  warmPhysicalRouteKernel_acceptance hb x y (leaf[base, depth])
    (s.measurableSet_warmTransportHeldPhysicalLeaf t mark hRoot r quota) a

theorem ae_warmTransportHeldPhysicalKernel_quota (a : Held) :
    ∀ᵐ p ∂(R a), match p with
      | .rejected => True
      | .route q => ∀ v ∈ q.val.support, (quota : ℝ≥0∞) ≤ count (home v) a := by
  filter_upwards [ae_warmPhysicalRouteKernel_good hb x y (leaf[base, depth])
    (s.measurableSet_warmTransportHeldPhysicalLeaf t mark hRoot r quota) a] with p hp
  cases p with
  | rejected => trivial
  | route q =>
    intro v hv
    exact le_of_not_gt fun h ↦ hp v hv ((s.warmTransportHeldPhysicalLeaf_at_depth t mark hRoot r quota
      (base := base) (depth := depth) a v).mpr h)

/-- Each visited site of a sampled accepted route has a held home label
among the actual moving marks, including both route endpoints. -/
theorem ae_warmTransportHeldPhysicalKernel_homeLabels_nonempty (hFrozen : Disjoint G F)
    (sites : Set X) (hSites : ∀ v : Child (base ^ depth), home v ⊆ sites)
    {a : Held} (ha : a ∈ s.warmTransportClosedRetainedHeldEvent t mark hRoot r sites)
    (hQuota : 1 < quota) :
    ∀ᵐ p ∂(R a), match p with
      | .rejected => True
      | .route q => ∀ v ∈ q.val.support,
          (s.warmTransportOrderedHomeLabels t mark hRoot hFrozen (home v) a).Nonempty := by
  filter_upwards [s.ae_warmTransportHeldPhysicalKernel_quota t mark hRoot r quota hb x y a] with p hp
  cases p with
  | rejected => trivial
  | route q =>
    intro v hv
    exact s.warmTransportOrderedHomeLabels_nonempty_of_heldCompactCount t mark hRoot hFrozen r
      (home v) sites (hSites v) ha hQuota (hp v hv)

end
end BoseEinstein.OpenArmWholePeriodStitch

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1500000

variable (b : Box) (T : Temperature) (k : ℕ) (r : ℝ) (quota : ℕ)
  {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base)

/-- A shortage at the initial site forces the original physical kernel
to reject, including on strata with no moving labels. -/
theorem warmTransportRetainedPhysicalKernel_eq_dirac_of_start_shortage
    (z : WarmTransportClosedEnvironment b T k)
    (hCount : warmTransportEnvironmentObservedTerminalCount b T k r
      (torusMeshCell b.side (ancestor x depth)) univ z < (quota : ℝ≥0∞)) :
    warmTransportRetainedPhysicalKernel b T k r quota (depth := depth) hb x y z =
      Measure.dirac WarmRouteOutput.rejected := by
  let leaf := @warmTransportRetainedPhysicalLeaf b T k r quota base depth z
  let P := routeLeafPattern leaf depth
  let Good := recursivelyGood depth (routePatternLeaf P)
  change warmPhysicalRoutePatternLaw hb x y P = _
  have hBad : leaf depth (ancestor x depth) := ⟨fun i ↦ (ancestor x depth i).isLt, hCount⟩
  have hNo : ¬ Accepted depth Good (routeObstacle Good) x y := by
    intro hA
    obtain ⟨p, hp⟩ := hA.exists_path hb (fun l _ ↦
      routeObstacle_safe_child (recursivelyGood_near (depth := depth) (routePatternLeaf P)) l)
    have hGood := (recursivelyGood_at_depth depth (routePatternLeaf P) (ancestor x depth)).mp
      (hp _ p.val.start_mem_support)
    exact hGood ((routePatternLeaf_at_depth P _).mpr ((mem_routeLeafPattern leaf depth _).mpr hBad))
  unfold warmPhysicalRoutePatternLaw
  exact dite_eq_right hNo

end
end BoseEinstein

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000

variable (b : Box) (T : Temperature) (k : ℕ) (r : ℝ) (quota : ℕ)
  (a : WarmTransportClosedBranch b)

local notation "st" => wholePeriodCanonicalStitch b T k (Prod.fst a) (Prod.fst (Prod.snd a)) (Prod.snd (Prod.snd a))
local notation "Ω" => WarmTransportClosedEnvironment b T k

variable (t : OpenArmWholePeriodStitch.FreeRootTag
  (wholePeriodCanonicalStitch b T k a.1 a.2.1 a.2.2))

local notation "C" => (st).PhysicalFreezeBranchRecord t.frozen

/-- Place the fixed free-tag branch record in the original closed environment. -/
abbrev warmTransportFreeRootClosedEnvironment (z : C) : Ω := by
  let f : (Finset.univ : Finset (st).Active).powerset :=
    ⟨t.frozen, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
  let i : WarmTransportClosedSelectionIndex b T k a := ⟨f, t.selection⟩
  exact ⟨a, .inr ⟨i, z⟩⟩

local notation "embed" => warmTransportFreeRootClosedEnvironment b T k a t

theorem measurable_warmTransportFreeRootClosedEnvironment : Measurable (embed) := by
  unfold warmTransportFreeRootClosedEnvironment
  exact (measurableEmbedding_deletionSigmaMk a).measurable.comp
    (measurable_inr.comp (measurableEmbedding_deletionSigmaMk _).measurable)

theorem warmTransportEnvironmentObservedTerminalCount_freeRootClosedEnvironment (home U : Set (Torus b.side))
    (z : C) :
    warmTransportEnvironmentObservedTerminalCount b T k r home U ((embed) z) =
      (st).warmTransportObservedTerminalCount t.frozen r t.selection home U z := rfl

variable {m : ℕ}
  (mark : Fin (m + 1) ↪ (wholePeriodCanonicalStitch b T k a.1 a.2.1 a.2.2).Active)
  (hRoot : t.root ∉ deletionOrderedRouteSupport mark)

local notation "E" => (st).warmTransportOrderedClosedRoute t mark hRoot

/-- The original physical shortage on the closed branch is exactly the
held shortage at every moving configuration. -/
theorem warmTransportRetainedPhysicalLeaf_eq_heldPhysicalLeaf {base depth : ℕ} (z : C) :
    @warmTransportRetainedPhysicalLeaf b T k r quota base depth ((embed) z) =
      @OpenArmWholePeriodStitch.warmTransportHeldPhysicalLeaf b k m st t mark hRoot r quota base depth
        ((E) z).1 := by
  funext l v
  apply propext
  have hCount (home : Set (Torus b.side)) :
      warmTransportEnvironmentObservedTerminalCount b T k r home univ ((embed) z) =
        (st).warmTransportHeldCompactCount t mark hRoot r home ((E) z).1 := by
    rw [warmTransportEnvironmentObservedTerminalCount_freeRootClosedEnvironment b T k r a t]
    have h := (st).warmTransportObservedTerminalCount_univ_eq_heldCompactCount t mark hRoot r home
      ((E) z).1 ((E) z).2
    simpa only [Prod.eta, MeasurableEquiv.symm_apply_apply] using h
  simp only [warmTransportRetainedPhysicalLeaf, warmTransportFineHomeShortage,
    OpenArmWholePeriodStitch.warmTransportHeldPhysicalLeaf, hCount]

variable {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base)

/-- The held-coordinate draw is pointwise the original physical route law. -/
theorem warmTransportRetainedPhysicalKernel_eq_heldPhysicalKernel (z : C) :
    warmTransportRetainedPhysicalKernel b T k r quota (depth := depth) hb x y ((embed) z) =
      (st).warmTransportHeldPhysicalKernel t mark hRoot r quota (depth := depth) hb x y ((E) z).1 := by
  change warmPhysicalRoutePatternLaw hb x y (routeLeafPattern _ depth) =
    warmPhysicalRoutePatternLaw hb x y (routeLeafPattern _ depth)
  rw [warmTransportRetainedPhysicalLeaf_eq_heldPhysicalLeaf b T k r quota a t mark hRoot z]

/-- A stratum with an empty retained moving set supplies at most the
single reserved root. The physical route draw therefore rejects. -/
theorem warmTransportRetainedPhysicalKernel_eq_dirac_of_empty_retainedSet
    (z : C) (sites : Set (Torus b.side))
    (hSubset : torusMeshCell b.side (ancestor x depth) ⊆ sites)
    (hEmpty : (st).warmTransportRetainedMovingSet t r sites z.1.1 = ∅)
    (hQuota : 1 < quota) :
    warmTransportRetainedPhysicalKernel b T k r quota (depth := depth) hb x y ((embed) z) =
      Measure.dirac WarmRouteOutput.rejected := by
  let home := torusMeshCell b.side (ancestor x depth)
  have hHome : (st).warmTransportRetainedMovingSet t r home z.1.1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hf, hAux, hSel, hAnchor, hNear⟩ := (Finset.mem_filter.mp hi).2
    have hSite : i ∈ (st).warmTransportRetainedMovingSet t r sites z.1.1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hAux, hSel, hSubset hAnchor, hNear⟩
    rw [hEmpty] at hSite
    exact Finset.notMem_empty _ hSite
  have hBound := ((st).warmTransportObservedTerminalCount_moving_bounds t r home univ z).2
  have hOne : (st).warmTransportObservedTerminalCount t.frozen r t.selection home univ z ≤ 1 := by
    simpa [OpenArmWholePeriodStitch.warmTransportMovingObservedTerminalCount, hHome] using hBound
  have hLarge : (1 : ℝ≥0∞) < (quota : ℝ≥0∞) := by exact_mod_cast hQuota
  apply warmTransportRetainedPhysicalKernel_eq_dirac_of_start_shortage
  rw [warmTransportEnvironmentObservedTerminalCount_freeRootClosedEnvironment b T k r a t]
  exact hOne.trans_lt hLarge

end
end BoseEinstein
