import BoseEinstein.WarmTransportCrossedPhysicalTerminalEvent
import BoseEinstein.WarmTransportHeldPhysicalRoute
import BoseEinstein.WarmTransportCrossedRouteSupport

/-! The count and retained route stay fixed when only free names change. -/

namespace BoseEinstein.WholePeriodCanonicalRawBranch

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private warmTransportCrossedOrbit_pairing from BoseEinstein.WarmTransportCrossedOrbitAggregate

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1900000

variable {b : Box} {T : Temperature} {k : ℕ} (p : WholePeriodCanonicalRawBranch b T k)

local notation "X" => Torus b.side
local notation "st[" a "," c "]" => WholePeriodCanonicalRawBranch.crossedStitch p a c
local notation "C[" a "," c "," F "]" => OpenArmWholePeriodStitch.PhysicalFreezeBranchRecord st[a,c] F
local notation "E[" a "," a' "," c "," c' "," h "," F "]" => p.warmTransportCrossedOrbitFreezeEquiv a a' c c' h F
local notation "F₀" => @OpenArmWholePeriodStitch.FreeRootTag.frozen b k
  (WholePeriodCanonicalRawBranch.stitch p) (WholePeriodCanonicalRawBranch.tag p)
local notation "sel₀" => @OpenArmWholePeriodStitch.FreeRootTag.selection b k
  (WholePeriodCanonicalRawBranch.stitch p) (WholePeriodCanonicalRawBranch.tag p)
local notation "In" => CanonicalAvailableAnchors p.recorded p.1
local notation "Out" => CanonicalAvailableAnchors p.recorded p.2.1
local notation "Names" => CanonicalFreeMarks p.recorded ≃ In
local notation "base[" cross "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitRepresentative p cross
local notation "named[" cross "," n "]" => WholePeriodCanonicalRawBranch.warmTransportCrossedOrbitNamed p cross n

/-- Each original unfrozen physical terminal event has identical pins on
the two representations of a fixed crossing. -/
theorem warmTransportCrossedOrbit_mem_observedTerminalEvent_iff
    (a a' : p.Left) (c c' : p.Right) (h : (st[a,c]).closure = (st[a',c']).closure)
    (F : Finset p.stitch.Active) (r : ℝ) (home U : Set X)
    (i : {i : p.stitch.Active // i ∉ F}) (z : C[a,c,F]) :
    (E[a,a',c,c',h,F]) z ∈ (st[a',c']).warmTransportClosedTerminalEvent F r home U i ↔
      z ∈ (st[a,c]).warmTransportClosedTerminalEvent F r home U i := by
  let u (d : Fin 2) : RemainingArm F := ⟨(i.val, d), i.property⟩
  let z' := (E[a,a',c,c',h,F]) z
  change (st[a',c']).physicalFreezeEnds z'.1 i.val 0 ∈ U ∧
      (st[a',c']).observedFreezeAnchor F z'.1.1 (u 0) ∈ home ∧
      torusDistance b.side ((st[a',c']).observedFreezeAnchor F z'.1.1 (u 0))
        ((st[a',c']).observedFreezeAnchor F z'.1.1 (u 1)) ≤ r ↔
    (st[a,c]).physicalFreezeEnds z.1 i.val 0 ∈ U ∧
      (st[a,c]).observedFreezeAnchor F z.1.1 (u 0) ∈ home ∧
      torusDistance b.side ((st[a,c]).observedFreezeAnchor F z.1.1 (u 0))
        ((st[a,c]).observedFreezeAnchor F z.1.1 (u 1)) ≤ r
  erw [p.warmTransportCrossedOrbit_physicalFreezeEnds a a' c c' h z.1 i.val 0,
    p.warmTransportCrossedOrbit_observedFreezeAnchor a a' c c' h F z.1 (u 0),
    p.warmTransportCrossedOrbit_observedFreezeAnchor a a' c c' h F z.1 (u 1)]

/-- Original naming does not change the observed selected terminal count. -/
theorem warmTransportCrossedOrbit_observedTerminalCount
    (a a' : p.Left) (c c' : p.Right) (h : (st[a,c]).closure = (st[a',c']).closure)
    (F : Finset p.stitch.Active) (r : ℝ) (sel : RemainingArm F → Bool) (home U : Set X) (z : C[a,c,F]) :
    (st[a',c']).warmTransportObservedTerminalCount F r sel home U ((E[a,a',c,c',h,F]) z) =
      (st[a,c]).warmTransportObservedTerminalCount F r sel home U z := by
  unfold OpenArmWholePeriodStitch.warmTransportObservedTerminalCount
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hEvent := p.warmTransportCrossedOrbit_mem_observedTerminalEvent_iff a a' c c' h F r home U i z
  let u (d : Fin 2) : RemainingArm F := ⟨(i.val, d), i.property⟩
  let lost := sel (u 0) = true ∨ sel (u 1) = true
  change (if lost then 0 else (st[a',c']).warmTransportClosedTerminalEvent F r home U i |>.indicator 1 ((E[a,a',c,c',h,F]) z)) =
    (if lost then 0 else (st[a,c]).warmTransportClosedTerminalEvent F r home U i |>.indicator 1 z)
  by_cases hLost : lost
  · rw [ite_eq_left hLost, ite_eq_left hLost]
  · rw [ite_eq_right hLost, ite_eq_right hLost]
    by_cases hi : z ∈ (st[a,c]).warmTransportClosedTerminalEvent F r home U i
    · rw [indicator_of_mem (hEvent.mpr hi), indicator_of_mem hi]
      rfl
    · rw [indicator_of_notMem (mt hEvent.mp hi), indicator_of_notMem hi]

theorem warmTransportCrossedOrbitRead_observedTerminalCount (cross : In ≃ Out) (n : Names)
    (r : ℝ) (home U : Set X) (z : C[(base[cross]).1,(base[cross]).2,F₀]) :
    (st[(named[cross,n]).1,(named[cross,n]).2]).warmTransportObservedTerminalCount F₀ r sel₀ home U
      (p.warmTransportCrossedOrbitRead cross n z) =
      (st[(base[cross]).1,(base[cross]).2]).warmTransportObservedTerminalCount F₀ r sel₀ home U z :=
  p.warmTransportCrossedOrbit_observedTerminalCount _ _ _ _
    (p.crossedStitch_closure_eq_of_pairing _ _ _ _ (warmTransportCrossedOrbit_pairing p cross n)) F₀ r sel₀ home U z

variable {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base)

/-- The physical route on a crossed closed record uses the unchanged
compact count and the original recursive sampler. -/
def warmTransportCrossedPhysicalRouteKernel (a : p.Left) (c : p.Right)
    (r : ℝ) (quota : ℕ) : Kernel C[a,c,F₀] (WarmRouteOutput base depth x y) :=
  warmPhysicalRouteKernel (depth := depth) hb x y
    (fun z _ site ↦ ∃ h : ∀ i, (site i).val < base ^ depth,
      (st[a,c]).warmTransportObservedTerminalCount F₀ r sel₀
        (torusMeshCell b.side (fun i ↦ ⟨(site i).val, h i⟩)) univ z < (quota : ℝ≥0∞))
    (fun site ↦ by
      have hSet : {z : C[a,c,F₀] | ∃ h : ∀ i, (site i).val < base ^ depth,
          (st[a,c]).warmTransportObservedTerminalCount F₀ r sel₀
            (torusMeshCell b.side (fun i ↦ ⟨(site i).val, h i⟩)) univ z < (quota : ℝ≥0∞)} =
          {z | (st[a,c]).warmTransportObservedTerminalCount F₀ r sel₀ (torusMeshCell b.side site) univ z < (quota : ℝ≥0∞)} := by
        ext z
        refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun i ↦ (site i).isLt, h⟩⟩
      rw [hSet]
      exact measurableSet_lt ((st[a,c]).measurable_warmTransportObservedTerminalCount F₀ r sel₀
        (measurableSet_torusMeshCell b.side site) MeasurableSet.univ) measurable_const)

/-- The physical kernel retains all route weights and the rejection atom
under a change of the original names inside the crossing orbit. -/
theorem warmTransportCrossedOrbitRead_physicalRouteKernel (cross : In ≃ Out) (n : Names)
    (r : ℝ) (quota : ℕ) (z : C[(base[cross]).1,(base[cross]).2,F₀]) :
    p.warmTransportCrossedPhysicalRouteKernel (depth := depth) hb x y (named[cross,n]).1 (named[cross,n]).2 r quota
      (p.warmTransportCrossedOrbitRead cross n z) =
    p.warmTransportCrossedPhysicalRouteKernel (depth := depth) hb x y (base[cross]).1 (base[cross]).2 r quota z := by
  unfold warmTransportCrossedPhysicalRouteKernel
  change warmPhysicalRoutePatternLaw hb x y (routeLeafPattern _ depth) =
    warmPhysicalRoutePatternLaw hb x y (routeLeafPattern _ depth)
  simp_rw [p.warmTransportCrossedOrbitRead_observedTerminalCount cross n r _ univ z]

/-- The unchanged compact count is read directly on the coarse held
record in any order of the moving physical free anchors. -/
theorem warmTransportCrossedPhysicalRouteKernel_eq_heldPhysicalKernel
    (a : p.Left) (c : p.Right) (r : ℝ) (quota : ℕ) {l : ℕ}
    (order : Fin (l + 1) ↪ In) (reserve : In) (hReserve : reserve ∉ Set.range order) (z : C[a,c,F₀]) :
    let st := st[a,c]
    let tag := p.warmTransportCrossedAuxiliaryTag a c reserve
    let marks := order.trans (p.warmTransportCrossedFreeMark a c)
    let hRoot := p.warmTransportCrossedAuxiliaryTag_notMem a c order reserve hReserve
    let read := st.warmTransportOrderedClosedRoute tag marks hRoot
    p.warmTransportCrossedPhysicalRouteKernel (depth := depth) hb x y a c r quota z =
      st.warmTransportHeldPhysicalKernel tag marks hRoot r quota (depth := depth) hb x y (read z).1 := by
  intro st tag marks hRoot read
  have hCount (home : Set X) : (st[a,c]).warmTransportObservedTerminalCount F₀ r sel₀ home univ z =
      st.warmTransportHeldCompactCount tag marks hRoot r home (read z).1 := by
    have h := st.warmTransportObservedTerminalCount_univ_eq_heldCompactCount tag marks hRoot r home (read z).1 (read z).2
    change st.warmTransportObservedTerminalCount tag.frozen r tag.selection home univ
      (read.symm (read z)) = _ at h
    erw [read.symm_apply_apply] at h
    exact h
  change warmPhysicalRoutePatternLaw hb x y (routeLeafPattern _ depth) =
    warmPhysicalRoutePatternLaw hb x y (routeLeafPattern _ depth)
  simp only [hCount]
  rfl

end
end BoseEinstein.WholePeriodCanonicalRawBranch
