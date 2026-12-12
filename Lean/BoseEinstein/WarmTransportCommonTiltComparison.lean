import BoseEinstein.WarmTransportCommonTiltMask
import BoseEinstein.DeletionTransportJointRouteProjection
import BoseEinstein.DeletionTransportRouteComparison

/-! The endpoint factor estimate for the actual warm Change 1 and Change 2
conditional weights on a fixed physical subroute. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

open private nonzero_of_deletionCompleteGibbsWeight from BoseEinstein.DeletionTransportRouteComparison

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
attribute [local irreducible] torusDistance warmTransportHeldOfSubroute warmTransportOrderedNormalizedUnary
  warmTransportCommonEdgeTarget warmTransportHeldPosition

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Fin m → Child N) (low : ℝ)

local notation "X" => Torus b.side
local notation "G" => deletionOrderedRouteSupport all
local notation "Route" => ordered.trans all
local notation "H" => deletionOrderedRouteSupport Route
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
local notation "ν" => Measure.pi (fun _ : Fin m ↦ (volume : Measure X))
local notation "e₀" => @deletionRouteSplitFirst X _ m
local notation "e₁" => @deletionRouteSplitLast X _ m
local notation "Extra" => {i : s.Active // i ∈ G ∧ i ∉ H}

omit [Fintype s.Exterior] in
private theorem warmTransportSubrouteExtraAllowed_eq (a : Held) :
    fixed a = deletionRetainedFixedAllowed b.side (Finset.univ : Finset Extra)
      (fun i ↦ s.warmTransportHeldPosition t Route hRoute a i.val) clearance := by
  ext x
  simp only [warmTransportSubrouteExtraAllowed, deletionRetainedFixedAllowed, deletionTorusExclusionBall,
    mem_ofPred_eq, mem_compl_iff, mem_iUnion, Finset.mem_univ, exists_true_left, not_exists, not_le]
  constructor
  · intro h i
    rw [torusDistance_comm]
    exact h i.val i.property.1 i.property.2
  · intro h i hi hj
    rw [torusDistance_comm]
    exact h ⟨i, hi, hj⟩

private theorem warmTransportCommonTiltUnary_eq_change (second : Bool)
    (a : Held) (i : Fin (m + 1)) :
    tilt second a i = if second then
      deletionRouteChange2 ordered (fun i x ↦ f i (outer a, x)) (fun j ↦ g j (outer a)) (ordered i)
    else deletionRouteChange1 ordered (fun i x ↦ f i (outer a, x)) (fun j ↦ g j (outer a)) (ordered i) := by
  cases second
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [warmTransportCommonTiltUnary, Bool.false_eq_true, ite_false, Fin.cases_zero,
        deletionRouteChange1_initial]
    · simp only [warmTransportCommonTiltUnary, Bool.false_eq_true, ite_false, Fin.cases_succ,
        deletionRouteChange1_succ]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [warmTransportCommonTiltUnary, ite_true, Fin.lastCases_last, deletionRouteChange2_final]
    · simp only [warmTransportCommonTiltUnary, ite_true, Fin.lastCases_castSucc, deletionRouteChange2_castSucc]

/-- Quantitative (L^1) comparison of the two actual warm surviving
conditional densities. Outside positions here are only retained marks
kept fixed by the selected subroute. -/
theorem warmTransportCommonTiltMarginalDensity_distance_le
    (a : Held) (anchor : Fin (n + 1) → X) (extAnchor : Extra → X) (hLow : 0 < low)
    {M : ℝ} {d : ℕ} (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r)
    (hF : ∀ i, Measurable (fun x ↦ f i (outer a, x)) ∧ Integrable (fun x ↦ f i (outer a, x)) volume ∧
      (∫ x, f i (outer a, x)) = 1 ∧ ∀ x, 0 ≤ f i (outer a, x) ∧ f i (outer a, x) ≤ M ∧
        (f i (outer a, x) ≠ 0 → torusDistance b.side (anchor i) x ≤ 6 * r))
    (hG : ∀ i, Measurable (g i (outer a)) ∧ Integrable (g i (outer a)) volume ∧
      ∀ x, 0 ≤ g i (outer a) x ∧ (g i (outer a) x ≠ 0 →
        torusDistance b.side (anchor (ordered i.succ)) x ≤ 6 * r ∧
        torusDistance b.side (anchor (ordered i.castSucc)) x ≤ 6 * r))
    (hExt : ∀ i : Extra, torusDistance b.side (extAnchor i)
      (s.warmTransportHeldPosition t Route hRoute a i.val) ≤ 6 * r)
    (hFirst : ((Finset.univ : Finset (Extra ⊕ Fin m)).filter fun j ↦ torusDistance b.side
      (anchor (ordered 0)) (Sum.elim extAnchor (fun i ↦ anchor (ordered i.succ)) j) ≤ 13 * r).card ≤ d)
    (hLast : ((Finset.univ : Finset (Extra ⊕ Fin m)).filter fun j ↦ torusDistance b.side
      (anchor (ordered (Fin.last m))) (Sum.elim extAnchor (fun i ↦ anchor (ordered i.castSucc)) j) ≤ 13 * r).card ≤ d)
    (hPos : 0 < ∫ y, deletionCompleteGibbsWeight bad
      (fun i ↦ (fixed a).indicator (g i (outer a))) y ∂ν) :
    let ε := M * (d : ℝ) * (4 * Real.pi * clearance ^ 3)
    ε < 1 →
      (∫ y, |deletionRouteMarginalDensity ν volume e₀ (W false) (a, y) -
        deletionRouteMarginalDensity ν volume e₁ (W true) (a, y)| ∂ν) ≤ (1 - ε)⁻¹ - (1 - ε) := by
  intro ε hε
  let ext (i : Extra) := s.warmTransportHeldPosition t Route hRoute a i.val
  let h i (x : X) := f i (outer a, x)
  let k (i : Fin m) := g i (outer a)
  let S := deletionCompleteGibbsWeight bad (fun i ↦ (fixed a).indicator (k i))
  let A₁ := deletionRouteAnchorFactor (m := m) volume bad (fixed a) (h (ordered 0))
  let A₂ := deletionRouteAnchorFactor (m := m) volume bad (fixed a) (h (ordered (Fin.last m)))
  have hFixed := warmTransportSubrouteExtraAllowed_eq s t all ordered hRoute clearance a
  have hBad : MeasurableSet {p : X × X | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hM : 0 ≤ M := ((hF 0).2.2.2 0).1.trans ((hF 0).2.2.2 0).2.1
  have hε₀ : 0 ≤ ε := by dsimp [ε]; positivity
  have hClip : ∀ᵐ y ∂ν, S y ≠ 0 → A₁ y ∈ Icc (1 - ε) 1 ∧ A₂ y ∈ Icc (1 - ε) 1 := by
    refine Eventually.of_forall fun y hy ↦ ?_
    have hNZ (i : Fin m) : k i (y i) ≠ 0 := by
      have hp := nonzero_of_deletionCompleteGibbsWeight bad (fun i ↦ (fixed a).indicator (k i)) y hy i
      exact fun hz ↦ hp (by simp [indicator_apply, hz])
    constructor
    · change deletionRouteAnchorFactor volume bad (fixed a) (h (ordered 0)) y ∈ _
      rw [hFixed]
      exact deletionRouteAnchorFactor_torus_bounds b.side ext y (anchor (ordered 0))
        (Sum.elim extAnchor (fun i ↦ anchor (ordered i.succ))) hClear hClearR
        (hF (ordered 0)).2.1 (hF (ordered 0)).2.2.1 (fun x ↦ ((hF (ordered 0)).2.2.2 x).1)
        (fun x ↦ ((hF (ordered 0)).2.2.2 x).2.1) (fun x ↦ ((hF (ordered 0)).2.2.2 x).2.2)
        (Sum.rec hExt (fun i ↦ ((hG i).2.2 (y i)).2 (hNZ i) |>.1)) hFirst
    · change deletionRouteAnchorFactor volume bad (fixed a) (h (ordered (Fin.last m))) y ∈ _
      rw [hFixed]
      exact deletionRouteAnchorFactor_torus_bounds b.side ext y (anchor (ordered (Fin.last m)))
        (Sum.elim extAnchor (fun i ↦ anchor (ordered i.castSucc))) hClear hClearR
        (hF (ordered (Fin.last m))).2.1 (hF (ordered (Fin.last m))).2.2.1
        (fun x ↦ ((hF (ordered (Fin.last m))).2.2.2 x).1)
        (fun x ↦ ((hF (ordered (Fin.last m))).2.2.2 x).2.1)
        (fun x ↦ ((hF (ordered (Fin.last m))).2.2.2 x).2.2)
        (Sum.rec hExt (fun i ↦ ((hG i).2.2 (y i)).2 (hNZ i) |>.2)) hLast
  have hFixedM : MeasurableSet (fixed a) := by
    rw [hFixed]
    exact measurableSet_deletionRetainedFixedAllowed _ _ _ _
  have hG' (i : Fin m) : Measurable (k i) ∧ Integrable (k i) volume ∧ ∀ x, 0 ≤ k i x :=
    ⟨(hG i).1, (hG i).2.1, fun x ↦ ((hG i).2.2 x).1⟩
  obtain ⟨_, _, _, _, hDist⟩ := deletionRouteProjectedDensities_distance_le volume ordered h k bad hBad
    hFixedM hG' (fun i ↦ (hF i).1) hε₀ hε hPos hClip
  have hSymm (x y : X) : bad x y ↔ bad y x := by
    change torusDistance b.side x y ≤ clearance ↔ torusDistance b.side y x ≤ clearance
    rw [torusDistance_comm b.side x y]
  have hWeight (second : Bool) (u : Fin (m + 1) → X) :
      W second (a, u) = deletionCompleteGibbsWeight bad (fun i ↦ (fixed a).indicator
        (if second then deletionRouteChange2 ordered h k (ordered i) else deletionRouteChange1 ordered h k (ordered i))) u := by
    rw [s.warmTransportCommonTiltWeight_eq_extraMask t all hAll hFrozen v r reg clearance cap visitors fill
      ordered hRoute site hLow]
    congr 1
    funext i
    rw [warmTransportCommonTiltUnary_eq_change s t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low]
  have h₀ (y : Fin m → X) :
      deletionRouteMarginalWeight volume e₀ (W false) (a, y) = S y * A₁ y := by
    unfold deletionRouteMarginalWeight
    simp_rw [deletionRouteSplitFirst_symm_apply, hWeight, Bool.false_eq_true, ite_false,
      deletionRouteChange1_weight_cons bad hSymm, integral_const_mul]
    rfl
  have h₁ (y : Fin m → X) :
      deletionRouteMarginalWeight volume e₁ (W true) (a, y) = S y * A₂ y := by
    unfold deletionRouteMarginalWeight
    simp_rw [deletionRouteSplitLast_symm_apply, hWeight, ite_true,
      deletionRouteChange2_weight_snoc bad hSymm, integral_const_mul]
    rfl
  unfold deletionRouteMarginalDensity
  simp only [h₀, h₁]
  exact hDist

end
end BoseEinstein.OpenArmWholePeriodStitch
