import BoseEinstein.WarmTransportGlobalHeldIntensityBudget
import BoseEinstein.WarmTransportHeldThresholdLoss
import BoseEinstein.WarmTransportRoundedHeldSiteEnvelope

/-! Both rounded terminal thresholds on the exact physical held law. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set GoodSiteRouting MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {b : Box} {T : Temperature} {k m : ℕ} (v : Interaction) (u : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "r" => torusMeshWidth b.side m
local notation "clearance" => u ^ (1 / 16 : ℝ)
local notation "home" => torusMeshCell b.side (m := m)
local notation "closed[" α "," q "]" => warmTransportClosedEnvironmentMeasure b T k v r u clearance cap visitors α q
local notation "held[" α "," q "," sites "]" => warmTransportReservedHeldEnvironmentMeasure b T k v r u clearance cap visitors α q sites
local notation "unary" => warmTransportReservedHeldUnaryIntensity (b := b) (T := T) (k := k) v r u clearance cap visitors

/-- The rounded home envelope controls the global ordinary unary error
with the original observed deviation and the explicit marking-volume cost. -/
theorem integral_warmTransportReservedHeldUnaryIntensity_deviation_le_of_siteEnvelope
    (hm : 0 < m) (hu : 0 ≤ u) {M ε : ℝ} (hM : 0 ≤ M) (hε : ε < 1)
    (hEnvelope : WarmTransportHeldSiteEnvelopeBound b T k v r u cap visitors m M ε)
    {q α : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (site : Child m)
    {sites U : Set X} (hSites : MeasurableSet sites) (hSubset : home site ⊆ sites) (hU : MeasurableSet U)
    (hd : 0 < α * (volume : Measure X).real U) (target : ℝ) (hProb : IsProbabilityMeasure (closed[α,q])) :
    let d := α * (volume : Measure X).real U
    let localCost := (M / r ^ 3) * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    (∫ e, |unary α (home site) U e - target| ∂held[α,q,sites]) ≤
      (∫ z, |(warmTransportEnvironmentObservedTerminalCount b T k r (home site) U z).toReal / d - target| ∂closed[α,q]) +
        (1 + (cap : ℝ) * localCost) / d := by
  intro d localCost
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hDiam (x : X) (hx : x ∈ home site) (y : X) (hy : y ∈ home site) : torusDistance b.side x y ≤ 50 * r := by
    have hX := sparseField_torusMeshCell_dist_center_le b.side hm site hx
    have hY := sparseField_torusMeshCell_dist_center_le b.side hm site hy
    have hD := torusDistance_triangle b.side x (torusMeshCenter b.side site) y
    rw [torusDistance_comm b.side x (torusMeshCenter b.side site)] at hD
    linarith only [hD, hX, hY, hr]
  apply integral_warmTransportReservedHeldUnaryIntensity_deviation_le v r u clearance cap visitors
    (measurableSet_torusMeshCell b.side site) hSites hU hSubset hDiam hq hq₁ hd
    (Real.rpow_nonneg hu _) hEnvelope.2.1 (div_nonneg hM (pow_nonneg hr.le _)) target hProb
    (hEnvelope.1.trans_lt hε)
  intro a i j
  dsimp only
  rw [warmTransportReservedHeldFibre_normalized_eq a i j v r u clearance cap visitors hq hq₁ hSites]
  let s := warmTransportClosedStitch b T k a
  let t := warmTransportReservedTag b T k a i
  have hArm : s.armDuration.val = wholePeriodSegmentDuration T k / 2 := by
    rw [s.armDuration_val]
    change (halfPieces k : ℝ) * (T.val⁻¹ / 2) = wholePeriodSegmentDuration T k / 2
    rw [wholePeriodSegmentDuration, mul_div_assoc]
  have hE := hEnvelope.2.2 s t hArm rfl (s.canonicalFreezeFill t.root) q site hSites
    (s.warmTransportRefinementOrder t j) (s.warmTransportRefinementOrder_noRoot t j)
    (s.warmTransportRefinementOrder_disjoint t j)
  exact hE.mono (fun _ h l hl ↦ Eventually.of_forall (h l hl))

/-- Under the actual held law, the bad event for the two terminal choices
has small probability and small unary-weighted mass. Its complement
has both exact site-label weights at least `target - gap`. -/
theorem warmTransportRoundedHeldTerminalThresholdLoss_le
    (hm : 0 < m) (hu : 0 ≤ u) {M ε : ℝ} (hM : 0 ≤ M) (hε : ε < 1)
    (hEnvelope : WarmTransportHeldSiteEnvelopeBound b T k v r u cap visitors m M ε)
    {q α : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (site₁ site₂ : Child m)
    {sites U V : Set X} (hSites : MeasurableSet sites) (hSub₁ : home site₁ ⊆ sites) (hSub₂ : home site₂ ⊆ sites)
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hd₁ : 0 < α * (volume : Measure X).real U)
    (hd₂ : 0 < α * (volume : Measure X).real V) {target gap err₁ err₂ : ℝ}
    (hgap : 0 < gap) (hgapTarget : gap < target) (hProb : IsProbabilityMeasure (closed[α,q])) :
    let d₁ := α * (volume : Measure X).real U
    let d₂ := α * (volume : Measure X).real V
    let localCost := (M / r ^ 3) * (((2 * cap : ℕ) : ℝ) * (4 * Real.pi * clearance ^ 3))
    let error₁ := err₁ + (1 + (cap : ℝ) * localCost) / d₁
    let error₂ := err₂ + (1 + (cap : ℝ) * localCost) / d₂
    let μ := held[α,q,sites]
    let L₁ := unary α (home site₁) U
    let L₂ := unary α (home site₂) V
    let bad := {e | L₁ e < target - gap ∨ L₂ e < target - gap}
    let loss := (error₁ + error₂) / gap
    (∫ z, |(warmTransportEnvironmentObservedTerminalCount b T k r (home site₁) U z).toReal / d₁ - target| ∂closed[α,q]) ≤ err₁ →
    (∫ z, |(warmTransportEnvironmentObservedTerminalCount b T k r (home site₂) V z).toReal / d₂ - target| ∂closed[α,q]) ≤ err₂ →
    MeasurableSet bad ∧ μ.real bad ≤ loss ∧
      (∫ e in bad, L₁ e ∂μ) ≤ target * loss + error₁ ∧
      (∫ e in bad, L₂ e ∂μ) ≤ target * loss + error₂ ∧
      (∀ e ∉ bad, target - gap ≤ L₁ e ∧ target - gap ≤ L₂ e ∧ 0 < L₁ e ∧ 0 < L₂ e) := by
  intro d₁ d₂ localCost error₁ error₂ μ L₁ L₂ bad loss hObs₁ hObs₂
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_warmTransportReservedHeldEnvironmentMeasure
    b T k v r u clearance cap visitors α q hSites hProb
  have hHome₁ := measurableSet_torusMeshCell b.side site₁
  have hHome₂ := measurableSet_torusMeshCell b.side site₂
  have hErr₁ : (∫ e, |L₁ e - target| ∂μ) ≤ error₁ :=
    (integral_warmTransportReservedHeldUnaryIntensity_deviation_le_of_siteEnvelope v u cap visitors hm hu hM hε
      hEnvelope hq hq₁ site₁ hSites hSub₁ hU hd₁ target hProb).trans (add_le_add hObs₁ le_rfl)
  have hErr₂ : (∫ e, |L₂ e - target| ∂μ) ≤ error₂ :=
    (integral_warmTransportReservedHeldUnaryIntensity_deviation_le_of_siteEnvelope v u cap visitors hm hu hM hε
      hEnvelope hq hq₁ site₂ hSites hSub₂ hV hd₂ target hProb).trans (add_le_add hObs₂ le_rfl)
  exact warmTransportTerminalThresholdLoss_le μ
    (measurable_warmTransportReservedHeldUnaryIntensity v r u clearance cap visitors α hHome₁)
    (measurable_warmTransportReservedHeldUnaryIntensity v r u clearance cap visitors α hHome₂)
    (integrable_warmTransportReservedHeldUnaryIntensity v r u clearance cap visitors μ hHome₁ hd₁)
    (integrable_warmTransportReservedHeldUnaryIntensity v r u clearance cap visitors μ hHome₂ hd₂)
    hgap hgapTarget hErr₁ hErr₂

end
end BoseEinstein
