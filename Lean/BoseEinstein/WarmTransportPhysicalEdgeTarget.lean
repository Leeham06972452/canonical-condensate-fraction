import BoseEinstein.WarmTransportPhysicalSubrouteLaw
import BoseEinstein.WarmTransportOrderedUnaryMeasurable
import BoseEinstein.DeletionTransportEdgeTarget

/-! The common edge density in the physical warm retained environment
and the two measured ordered transport weights. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

open private rootExposedVertex_injective from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1350000
attribute [local irreducible] torusDistance

private theorem measurable_joint_exclusion {E I : Type*} [MeasurableSpace E] [Countable I]
    (L : SideLength) (clearance : ℝ) (f : E → I → Torus L)
    (hf : ∀ i, Measurable (fun a ↦ f a i)) :
    MeasurableSet {p : E × Torus L | ∀ i, clearance < torusDistance L p.2 (f p.1 i)} := by
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  have hPair : Measurable (fun p : E × Torus L ↦ (p.2, f p.1 i)) :=
    measurable_snd.prodMk ((hf i).comp measurable_fst)
  have hDist : Measurable (fun p : E × Torus L ↦ torusDistance L p.2 (f p.1 i)) :=
    (continuous_torusDistance L).measurable.comp hPair
  exact measurableSet_lt (measurable_const (a := clearance)) hDist

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)

local notation "X" => Torus b.side
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "E" => s.warmTransportOrderedClosedRoute t mark hRoot

/-- The actual fixed phase-zero position of a label read from the held
record. -/
def warmTransportHeldPosition (a : Held) (i : s.Active) : X :=
  ((E).symm (a, fun _ ↦ 0)).1.1 (s.rootExposedVertex i)

theorem measurable_warmTransportHeldPosition (i : s.Active) :
    Measurable (fun a ↦ s.warmTransportHeldPosition t mark hRoot a i) :=
  (measurable_pi_apply _).comp
    (((E).symm.measurable.comp (measurable_id.prodMk measurable_const)).fst.fst)

theorem warmTransportHeldPosition_eq (a : Held) (u : Fin (m + 1) → X)
    (i : s.Active) (hi : i ∉ deletionOrderedRouteSupport mark) :
    s.warmTransportHeldPosition t mark hRoot a i = ((E).symm (a, u)).1.1 (s.rootExposedVertex i) := by
  unfold warmTransportHeldPosition
  apply s.warmTransportOrderedClosedRoute_symm_off_route t mark hRoot a (fun _ ↦ 0) u
  intro j hj
  have he : i = mark j := rootExposedVertex_injective s hj
  exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, he.symm⟩)

attribute [local irreducible] warmTransportHeldPosition warmTransportOrderedClosedRoute

variable (clearance : ℝ)

local notation "center" => s.warmTransportHeldPosition t mark hRoot

/-- The hard clearance mask of all physical marks outside the held
moving set. This same mask applies to both incident labels. -/
def warmTransportHeldFixedAllowed (a : Held) : Set X :=
  {u | ∀ i ∉ deletionOrderedRouteSupport mark, clearance < torusDistance b.side u (center a i)}

theorem measurableSet_warmTransportHeldFixedAllowed_joint :
    MeasurableSet {p : Held × X | p.2 ∈ s.warmTransportHeldFixedAllowed t mark hRoot clearance p.1} := by
  let I := {i : s.Active // i ∉ deletionOrderedRouteSupport mark}
  let f (a : Held) (i : I) := center a i.val
  have hf (i : I) : Measurable (fun a ↦ f a i) :=
    s.measurable_warmTransportHeldPosition t mark hRoot i.val
  have h : {p : Held × X | p.2 ∈ s.warmTransportHeldFixedAllowed t mark hRoot clearance p.1} =
      {p : Held × X | ∀ i : I, clearance < torusDistance b.side p.2 (f p.1 i)} := by
    ext p
    exact ⟨fun hp i ↦ hp i.val i.property, fun hp i hi ↦ hp ⟨i, hi⟩⟩
  rw [h]
  exact measurable_joint_exclusion b.side clearance f hf

theorem measurableSet_warmTransportHeldFixedAllowed (a : Held) :
    MeasurableSet (s.warmTransportHeldFixedAllowed t mark hRoot clearance a) :=
  measurable_prodMk_left (s.measurableSet_warmTransportHeldFixedAllowed_joint t mark hRoot clearance)

local notation "allow" => s.warmTransportHeldFixedAllowed t mark hRoot clearance

/-- The target is uniform on the source cell with both incident physical
fixed exclusions removed. -/
def warmTransportPhysicalEdgeTarget {N : ℕ} (site : Child N) (a : Held) : X → ℝ :=
  deletionEdgeTargetDensity b.side site (allow a) (allow a)

theorem measurable_warmTransportPhysicalEdgeTarget {N : ℕ} (site : Child N) :
    Measurable (fun p : Held × X ↦ s.warmTransportPhysicalEdgeTarget t mark hRoot clearance site p.1 p.2) := by
  let A := {p : Held × X | p.2 ∈ deletionEdgeTargetSet b.side site (allow p.1) (allow p.1)}
  have hAllow := s.measurableSet_warmTransportHeldFixedAllowed_joint t mark hRoot clearance
  have hA : MeasurableSet A :=
    (((measurableSet_torusMeshCell b.side site).preimage measurable_snd).inter hAllow).inter hAllow
  let f (p : Held × X) : ℝ := A.indicator (fun _ ↦ 1) p
  have hf : Measurable f := measurable_const.indicator hA
  have hZ : Measurable (fun a : Held ↦ ∫ y, f (a, y)) := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hF (p : Held × X) : f p = (deletionEdgeTargetSet b.side site (allow p.1) (allow p.1)).indicator
      (fun _ ↦ (1 : ℝ)) p.2 := by
    by_cases h : p ∈ A
    · exact (indicator_of_mem h _).trans (indicator_of_mem
        (show p.2 ∈ deletionEdgeTargetSet b.side site (allow p.1) (allow p.1) from h) (fun _ : X ↦ (1 : ℝ))).symm
    · exact (indicator_of_notMem h _).trans (indicator_of_notMem
        (show p.2 ∉ deletionEdgeTargetSet b.side site (allow p.1) (allow p.1) from h) (fun _ : X ↦ (1 : ℝ))).symm
  have h : Measurable (fun p : Held × X ↦ f p / ∫ y, f (p.1, y)) := hf.div (hZ.comp measurable_fst)
  convert h using 1
  funext p
  unfold warmTransportPhysicalEdgeTarget deletionEdgeTargetDensity deletionNormalizedDensity
  rw [hF p]
  exact congrArg (_ / ·) (integral_congr_ae (ae_of_all _ fun y ↦ (hF (p.1, y)).symm))

theorem warmTransportPhysicalEdgeTarget_bounds {N : ℕ} (hN : 0 < N) (site : Child N) (a : Held)
    (hLoss : (volume : Measure X).real (torusMeshCell b.side site \ allow a) ≤
      torusMeshWidth b.side N ^ 3 / 2) :
    let g := s.warmTransportPhysicalEdgeTarget t mark hRoot clearance site a
    Integrable g volume ∧ (∫ x, g x) = 1 ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, g x ≤ 2 / torusMeshWidth b.side N ^ 3) ∧
      (∀ x, g x ≠ 0 → x ∈ torusMeshCell b.side site ∩ allow a) := by
  intro g
  have ha := s.measurableSet_warmTransportHeldFixedAllowed t mark hRoot clearance a
  obtain ⟨_, _, hInt, hMass, hNonneg, hCap, hSupport⟩ :=
    deletionEdgeTargetDensity_bounds b.side hN site ha ha (by simpa only [inter_self] using hLoss)
  exact ⟨hInt, hMass, hNonneg, hCap, fun x hx ↦ (hSupport x hx).1⟩

end
end BoseEinstein.OpenArmWholePeriodStitch
