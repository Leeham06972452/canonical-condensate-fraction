import BoseEinstein.WarmTransportCommonTiltComparison

/-! The tilted conditional partitions are positive as soon as the common
surviving law is positive and both endpoint factors retain mass. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

open private warmTransportSubrouteExtraAllowed_eq warmTransportCommonTiltUnary_eq_change
  from BoseEinstein.WarmTransportCommonTiltComparison

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
attribute [local irreducible] torusDistance warmTransportHeldOfSubroute warmTransportOrderedNormalizedUnary
  warmTransportCommonEdgeTarget

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Fin m → Child N) (low : ℝ)

local notation "X" => Torus b.side
local notation "Route" => ordered.trans all
local notation "Held" => s.WarmTransportOrderedHeld t Route hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll Route hRoute
local notation "f" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "g" => fun (j : Fin m) ↦ s.warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill
  (site j) (ordered j.castSucc) (ordered j.succ) low
local notation "tilt" =>
  s.warmTransportCommonTiltUnary t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low
local notation "W" =>
  s.warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low
local notation "bad" => fun u v ↦ torusDistance b.side u v ≤ clearance
local notation "fixed" => s.warmTransportSubrouteExtraAllowed t all Route hRoute clearance
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "ν" => Measure.pi (fun _ : Fin m ↦ (volume : Measure X))

/-- Integrating the actual warm route weight leaves the same surviving
edge partition with the appropriate endpoint factor included. -/
theorem integral_warmTransportCommonTiltWeight_eq_anchorFactor
    (a : Held) (second : Bool) (hLow : 0 < low)
    (hF : ∀ i, Measurable (fun x ↦ f i (outer a, x)) ∧ Integrable (fun x ↦ f i (outer a, x)) volume ∧
      ∀ x, 0 ≤ f i (outer a, x))
    (hG : ∀ i, Measurable (g i (outer a)) ∧ Integrable (g i (outer a)) volume ∧
      ∀ x, 0 ≤ g i (outer a) x) :
    let i := if second then Fin.last m else 0
    let S := deletionCompleteGibbsWeight bad (fun j ↦ (fixed a).indicator (g j (outer a)))
    let A := deletionRouteAnchorFactor volume bad (fixed a) (fun x ↦ f (ordered i) (outer a, x))
    (∫ u, W second (a, u) ∂ρ) = ∫ y, S y * A y ∂ν := by
  intro i₀ S A
  let h i (x : X) := f i (outer a, x)
  let q (i : Fin m) := g i (outer a)
  let D (second : Bool) i := if second then
    deletionRouteChange2 ordered h q (ordered i) else deletionRouteChange1 ordered h q (ordered i)
  have hWeight (u : Fin (m + 1) → X) :
      W second (a, u) = deletionCompleteGibbsWeight bad (fun i ↦ (fixed a).indicator (D second i)) u := by
    rw [s.warmTransportCommonTiltWeight_eq_extraMask t all hAll hFrozen v r reg clearance cap visitors fill
      ordered hRoute site hLow]
    congr 1
    funext i
    exact congrArg (fun u : X → ℝ ↦ (fixed a).indicator u)
      (warmTransportCommonTiltUnary_eq_change s t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low
        second a i)
  have hFixed : MeasurableSet (fixed a) := by
    rw [warmTransportSubrouteExtraAllowed_eq s t all ordered hRoute clearance a]
    exact measurableSet_deletionRetainedFixedAllowed _ _ _ _
  have hBad : MeasurableSet {p : X × X | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hSymm (x y : X) : bad x y ↔ bad y x := by
    change torusDistance b.side x y ≤ clearance ↔ torusDistance b.side y x ≤ clearance
    rw [torusDistance_comm b.side x y]
  have hT := deletionRouteChanges_inherit ordered h q
    (fun _ u ↦ Measurable u ∧ Integrable u volume ∧ ∀ x, 0 ≤ u x) hF hG hG
  have hD (i : Fin (m + 1)) : Measurable (D second i) ∧ Integrable (D second i) volume ∧ ∀ x, 0 ≤ D second i x := by
    cases second
    · simpa only [D, Bool.false_eq_true, ite_false] using hT.1 (ordered i)
    · simpa only [D, ite_true] using hT.2 (ordered i)
  have hI : Integrable (fun u ↦ W second (a, u)) ρ := by
    simp_rw [hWeight]
    exact (deletionCompleteGibbsWeight_properties bad hBad _
      (fun i ↦ (hD i).1.indicator hFixed) (fun i ↦ (hD i).2.1.indicator hFixed)
      (fun i ↦ Set.indicator_nonneg (fun x _ ↦ (hD i).2.2 x))).2.1
  let E := if second then @deletionRouteSplitLast X _ m else @deletionRouteSplitFirst X _ m
  have hE : MeasurePreserving E ρ ((ν).prod volume) := by
    cases second
    · exact measurePreserving_deletionRouteSplitFirst volume m
    · exact measurePreserving_deletionRouteSplitLast volume m
  let U (p : (Fin m → X) × X) := W second (a, E.symm p)
  have hUI : Integrable U ((ν).prod volume) := (hE.symm E).integrable_comp_of_integrable hI
  rw [← (hE.symm E).integral_comp' (fun u ↦ W second (a, u))]
  change (∫ p, U p ∂((ν).prod volume)) = _
  rw [integral_prod U hUI]
  apply integral_congr_ae
  filter_upwards with y
  cases second
  · simp only [U, E, Bool.false_eq_true, ite_false, deletionRouteSplitFirst_symm_apply,
      hWeight, D, Bool.false_eq_true, ite_false, deletionRouteChange1_weight_cons bad hSymm, integral_const_mul]
    rfl
  · simp only [U, E, ite_true, deletionRouteSplitLast_symm_apply,
      hWeight, D, ite_true, deletionRouteChange2_weight_snoc bad hSymm, integral_const_mul]
    rfl

/-- The anchor-factor lower bound turns a positive surviving edge
partition into a positive physical resampling partition. -/
theorem warmTransportCommonTiltPartition_pos_of_anchorFactor
    (a : Held) (second : Bool) (hLow : 0 < low)
    (hF : ∀ i, Measurable (fun x ↦ f i (outer a, x)) ∧ Integrable (fun x ↦ f i (outer a, x)) volume ∧
      ∀ x, 0 ≤ f i (outer a, x))
    (hG : ∀ i, Measurable (g i (outer a)) ∧ Integrable (g i (outer a)) volume ∧
      ∀ x, 0 ≤ g i (outer a) x)
    {c : ℝ} (hc : 0 < c) :
    let i := if second then Fin.last m else 0
    let S := deletionCompleteGibbsWeight bad (fun j ↦ (fixed a).indicator (g j (outer a)))
    let A := deletionRouteAnchorFactor volume bad (fixed a) (fun x ↦ f (ordered i) (outer a, x))
    (0 < ∫ y, S y ∂ν) →
    (∀ᵐ y ∂ν, S y ≠ 0 → A y ∈ Icc c 1) →
    0 < ∫ u, W second (a, u) ∂ρ := by
  intro i₀ S A hPos hClip
  have hFixed : MeasurableSet (fixed a) := by
    rw [warmTransportSubrouteExtraAllowed_eq s t all ordered hRoute clearance a]
    exact measurableSet_deletionRetainedFixedAllowed _ _ _ _
  have hBad : MeasurableSet {p : X × X | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hP := deletionCompleteGibbsWeight_properties bad hBad
    (fun j ↦ (fixed a).indicator (g j (outer a)))
    (fun j ↦ (hG j).1.indicator hFixed) (fun j ↦ (hG j).2.1.indicator hFixed)
    (fun j ↦ Set.indicator_nonneg (fun x _ ↦ (hG j).2.2 x))
  have hA : Measurable A := measurable_deletionRouteAnchorFactor volume bad hBad hFixed (hF (ordered i₀)).1
  have hInt : Integrable (fun y ↦ S y * A y) ν :=
    deletionEndpointWeight_integrable_of_support hP.2.1 (Eventually.of_forall hP.2.2) hA.aestronglyMeasurable
      (hClip.mono fun y h hy ↦ ⟨hc.le.trans (h hy).1, (h hy).2⟩)
  have hBound : (fun y ↦ c * S y) ≤ᵐ[ν] (fun y ↦ S y * A y) := by
    filter_upwards [hClip] with y hy
    by_cases hz : S y = 0
    · simp [hz]
    · rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hy hz).1 (hP.2.2 y)
  rw [s.integral_warmTransportCommonTiltWeight_eq_anchorFactor t all hAll hFrozen ordered hRoute
    v r reg clearance cap visitors fill site low a second hLow hF hG]
  have hLower := integral_mono_ae (hP.2.1.const_mul c) hInt hBound
  rw [integral_const_mul] at hLower
  exact (mul_pos hc hPos).trans_le hLower

end
end BoseEinstein.OpenArmWholePeriodStitch
