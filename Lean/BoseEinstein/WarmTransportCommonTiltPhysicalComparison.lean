import BoseEinstein.WarmTransportCommonTiltPhysicalClips
import BoseEinstein.WarmTransportCommonTiltSurvivingPartition

/-! The complete local physical comparison of the two actual warm
tilted resampling kernels after their respective endpoint deletions. -/
namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory Set OpenArmFreezeContext OAI.HardSphere GoodSiteRouting
open scoped Classical ENNReal

open private warmTransportCommonTiltUnary_eq_change warmTransportSubrouteExtraAllowed_eq
  from BoseEinstein.WarmTransportCommonTiltComparison

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
attribute [local irreducible] torusDistance warmTransportOrderedNormalizedUnary warmTransportCommonEdgeTarget
  warmTransportHeldOfSubroute

variable {b : Box} {k n m N : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (all : Fin (n + 1) ↪ s.Active) (hAll : t.root ∉ deletionOrderedRouteSupport all)
  (hFrozen : Disjoint (deletionOrderedRouteSupport all) t.frozen)
  (ordered : Fin (m + 1) ↪ Fin (n + 1))
  (hRoute : t.root ∉ deletionOrderedRouteSupport (ordered.trans all))
  [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
  (site : Fin m ↪ Child N) (low : ℝ)

local notation "X" => Torus b.side
local notation "R" => ordered.trans all
local notation "Held" => s.WarmTransportOrderedHeld t R hRoute
local notation "EA" => s.warmTransportOrderedClosedRoute t all hAll
local notation "ER" => s.warmTransportOrderedClosedRoute t R hRoute
local notation "outer" => s.warmTransportHeldOfSubroute t all hAll R hRoute
local notation "f" => s.warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen
local notation "raw" => s.warmTransportOrderedClosedRouteUnary t all hAll v r reg clearance cap visitors fill hFrozen
local notation "domain" => fun (i : Fin m) ↦ s.warmTransportCommonEdgeAllowed t all hAll hFrozen v r reg clearance cap visitors fill
  (site i) (ordered i.castSucc) (ordered i.succ) low
local notation "g" => fun (i : Fin m) ↦ s.warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill
  (site i) (ordered i.castSucc) (ordered i.succ) low
local notation "W" => s.warmTransportCommonTiltWeight t all hAll hFrozen ordered hRoute v r reg clearance cap visitors fill site low
local notation "bad" => fun x y ↦ torusDistance b.side x y ≤ clearance
local notation "fixed" => s.warmTransportSubrouteExtraAllowed t all R hRoute clearance
local notation "fine" => s.warmTransportHeldFixedAllowed t R hRoute clearance
local notation "ρ" => Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure X))
local notation "ν" => Measure.pi (fun _ : Fin m ↦ (volume : Measure X))
local notation "e₀" => @deletionRouteSplitFirst X _ m
local notation "e₁" => @deletionRouteSplitLast X _ m

/-- Both conditional normalizers are positive and the actual marginal
distance is controlled solely by one local endpoint cost. The inputs
are the measured unary envelope and the two fitted edge-volume outputs. -/
theorem warmTransportCommonTilt_physical_estimates
    (a : Held) (u : Fin (m + 1) → X) (hN : 0 < N) (hLow : 0 < low)
    (hs : 0 ≤ clearance) (hsr : clearance ≤ r)
    (hsSmall : clearance < (1 / 4 : ℝ) * torusMeshWidth b.side N) {M : ℝ}
    (hWitness : let p := (ER).symm (a, u)
      let z := EA p
      ∀ i, raw z.1 i (z.2 i) ≠ 0)
    (hF : ∀ i, Integrable (fun x ↦ f i (outer a, x)) volume ∧
      (∫ x, f i (outer a, x)) = 1 ∧ ∀ x, f i (outer a, x) ≤ M)
    (hVolume : ∀ i, torusMeshWidth b.side N ^ 3 / 2 ≤ (volume : Measure X).real (domain i (outer a)))
    (hCore : ∀ i, 0 < (volume : Measure X)
      (torusTrimmedMeshCell b.side (site i) (1 / 4) ∩ fine a ∩ domain i (outer a))) :
    let ε := M * (cap : ℝ) * (4 * Real.pi * clearance ^ 3)
    ε < 1 →
      (∀ second, 0 < ∫ u, W second (a, u) ∂ρ) ∧
      (∫ y, |deletionRouteMarginalDensity ν volume e₀ (W false) (a, y) -
        deletionRouteMarginalDensity ν volume e₁ (W true) (a, y)| ∂ν) ≤ (1 - ε)⁻¹ - (1 - ε) := by
  intro ε hε
  let h i (x : X) := f i (outer a, x)
  let k (i : Fin m) := g i (outer a)
  let S := deletionCompleteGibbsWeight bad (fun i ↦ (fixed a).indicator (k i))
  let A₁ := deletionRouteAnchorFactor (m := m) volume bad (fixed a) (h (ordered 0))
  let A₂ := deletionRouteAnchorFactor (m := m) volume bad (fixed a) (h (ordered (Fin.last m)))
  have hPos : 0 < ∫ y, S y ∂ν := s.warmTransportCommonSurvivingPartition_pos t all hAll hFrozen ordered hRoute
    v r reg clearance cap visitors fill site low a hN hsSmall hCore
  have hClip : ∀ᵐ y ∂ν, S y ≠ 0 → A₁ y ∈ Icc (1 - ε) 1 ∧ A₂ y ∈ Icc (1 - ε) 1 :=
    Eventually.of_forall (s.warmTransportCommonTiltAnchorFactors_bounds t all hAll hFrozen ordered hRoute
      v r reg clearance cap visitors fill site low a u hLow hs hsr hWitness hF)
  have hF' (i : Fin (n + 1)) : Measurable (h i) ∧ Integrable (h i) volume ∧ ∀ x, 0 ≤ h i x :=
    ⟨(s.measurable_warmTransportOrderedNormalizedUnary t v r reg clearance cap visitors fill all hAll hFrozen i).comp
      measurable_prodMk_left, (hF i).1, fun x ↦ s.warmTransportOrderedNormalizedUnary_nonneg
      t all hAll hFrozen v r reg clearance cap visitors fill i (outer a, x)⟩
  have hG (i : Fin m) : Measurable (k i) ∧ Integrable (k i) volume ∧ ∀ x, 0 ≤ k i x := by
    have hw := s.warmTransportCommonEdgeTarget_domination t all hAll hFrozen v r reg clearance cap visitors fill
      (site i) (ordered i.castSucc) (ordered i.succ) low (outer a) hN hLow (hVolume i)
    exact ⟨(s.measurable_warmTransportCommonEdgeTarget t all hAll hFrozen v r reg clearance cap visitors fill
      (site i) (ordered i.castSucc) (ordered i.succ) low).comp measurable_prodMk_left, hw.1, hw.2.2.1⟩
  have hBad : MeasurableSet {p : X × X | bad p.1 p.2} :=
    measurableSet_le (continuous_torusDistance b.side).measurable measurable_const
  have hSymm (x y : X) : bad x y ↔ bad y x := by
    change torusDistance b.side x y ≤ clearance ↔ torusDistance b.side y x ≤ clearance
    rw [torusDistance_comm]
  have hFix : MeasurableSet (fixed a) := by
    rw [warmTransportSubrouteExtraAllowed_eq s t all ordered hRoute clearance a]
    exact measurableSet_deletionRetainedFixedAllowed _ _ _ _
  have hM : 0 ≤ M := ((hF' 0).2.2 0).trans ((hF 0).2.2 0)
  have hε₀ : 0 ≤ ε := by dsimp [ε]; positivity
  constructor
  · intro second
    refine s.warmTransportCommonTiltPartition_pos_of_anchorFactor t all hAll hFrozen ordered hRoute v r reg
      clearance cap visitors fill site low a second hLow hF' hG (sub_pos.mpr hε) hPos ?_
    cases second
    · exact hClip.mono (fun _ h hp ↦ (h hp).1)
    · exact hClip.mono (fun _ h hp ↦ (h hp).2)
  · obtain ⟨_, _, _, _, hDist⟩ := deletionRouteProjectedDensities_distance_le volume ordered h k bad hBad
      hFix hG (fun i ↦ (hF' i).1) hε₀ hε hPos hClip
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
      simp only [deletionRouteSplitFirst_symm_apply, hWeight, Bool.false_eq_true, ite_false,
        deletionRouteChange1_weight_cons bad hSymm, integral_const_mul]
      rfl
    have h₁ (y : Fin m → X) :
        deletionRouteMarginalWeight volume e₁ (W true) (a, y) = S y * A₂ y := by
      unfold deletionRouteMarginalWeight
      simp only [deletionRouteSplitLast_symm_apply, hWeight, ite_true,
        deletionRouteChange2_weight_snoc bad hSymm, integral_const_mul]
      rfl
    unfold deletionRouteMarginalDensity
    simpa only [h₀, h₁] using hDist

end
end BoseEinstein.OpenArmWholePeriodStitch
