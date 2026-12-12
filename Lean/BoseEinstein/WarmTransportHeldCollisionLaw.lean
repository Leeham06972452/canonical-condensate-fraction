import BoseEinstein.WarmTransportRoundedCollision
import BoseEinstein.WarmTransportHeldTerminalMean

/-! # The measured warm terminal hit law in retained coordinates -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open GoodSiteRouting MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

open private deletionEndpointSampler_apply from BoseEinstein.DeletionTransportEndpointSampler

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1400000

variable {b : Box} {k m : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (mark : Fin (m + 1) ↪ s.Active) (hRoot : t.root ∉ deletionOrderedRouteSupport mark)
  (hFrozen : Disjoint (deletionOrderedRouteSupport mark) t.frozen)

local notation "X" => Torus b.side
local notation "Held" => s.WarmTransportOrderedHeld t mark hRoot
local notation "Label" => Fin (m + 1)
local notation "Pos" => Label → X
local notation "labels" => s.warmTransportOrderedHomeLabels t mark hRoot hFrozen
local notation "incoming" => s.warmTransportOrderedIncomingAnchor t mark hRoot hFrozen

/-- The exact hit probabilities under the conditional retained-position
law, indexed by the physical label's incoming anchor. -/
def warmTransportOrderedGibbsHitWeight (κ : Kernel Held Pos) (home U : Set X)
    (i : Label) (a : Held) : ℝ := warmRouteTerminalHitWeight (κ a) (labels home a) U i

local notation "hitWeight" => s.warmTransportOrderedGibbsHitWeight t mark hRoot hFrozen

theorem measurable_warmTransportOrderedGibbsHitWeight (κ : Kernel Held Pos) (home U : Set X)
    (hHome : MeasurableSet home) (hU : MeasurableSet U) (i : Label) :
    Measurable (hitWeight κ home U i) := by
  unfold warmTransportOrderedGibbsHitWeight warmRouteTerminalHitWeight
  exact ((κ.measurable_coe ((measurable_pi_apply i) hU)).ennreal_toReal).ite
    (s.measurableSet_mem_warmTransportOrderedHomeLabels t mark hRoot hFrozen home hHome i) measurable_const

/-- The rounded collision sampler uses exactly the physical home labels
of the ordered retained-coordinate presentation. -/
theorem warmTransportOrderedGibbsHitWeight_eq_mesh (κ : Kernel Held Pos) (a : Held)
    {n : ℕ} (hn : 0 < n) (j : Child n) (U : Set X) (i : Label) :
    hitWeight κ (torusMeshCell b.side j) U i a = warmRouteTerminalHitWeight (κ a)
      (Finset.univ.filter fun k ↦ torusRouteHome b.side hn (incoming a k) = j) U i := by
  unfold warmTransportOrderedGibbsHitWeight warmTransportOrderedHomeLabels
  simp only [torusRouteHome_eq_iff b.side hn]

/-- The mass used in both the acceptance weight and the physical label
sampler is the conditional mean of the actual retained terminal count. -/
theorem sum_warmTransportOrderedGibbsHitWeight_eq_count (κ : Kernel Held Pos)
    [IsMarkovKernel κ] (a : Held) (home : Set X) {U : Set X} (hU : MeasurableSet U) :
    (∑ i, hitWeight κ home U i a) =
      ∫ u, s.warmTransportOrderedTerminalCount t mark hRoot hFrozen home U (a, u) ∂κ a := by
  rw [s.integral_warmTransportOrderedTerminalCount t mark hRoot hFrozen home hU a (κ a)]
  simp only [warmTransportOrderedGibbsHitWeight, warmRouteTerminalHitWeight, ← Finset.sum_filter]
  exact Finset.sum_congr (by simp) (fun _ _ ↦ rfl)

local notation "det" => fun i : Label ↦ @Kernel.const Held Label _ _ (Measure.dirac i)

/-- Measurable version of the terminal label draw from the actual
conditional Gibbs hit masses. -/
def warmTransportOrderedGibbsHitLabelKernel (κ : Kernel Held Pos) (home U : Set X)
    (hHome : MeasurableSet home) (hU : MeasurableSet U) : Kernel Held Label :=
  deletionEndpointSampler det (det 0) (hitWeight κ home U)
    (s.measurable_warmTransportOrderedGibbsHitWeight t mark hRoot hFrozen κ home U hHome hU)

instance isMarkovKernel_warmTransportOrderedGibbsHitLabelKernel (κ : Kernel Held Pos) (home U : Set X)
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    IsMarkovKernel (s.warmTransportOrderedGibbsHitLabelKernel t mark hRoot hFrozen κ home U hHome hU) :=
  isMarkovKernel_deletionEndpointSampler det (det 0) (hitWeight κ home U) _
    (fun i a ↦ warmRouteTerminalHitWeight_nonneg (κ a) (labels home a) U i)

/-- The positive-mass fibres of the measured label kernel are exactly
the pointwise PMFs used in the rounded-mesh collision and atom bounds. -/
theorem warmTransportOrderedGibbsHitLabelKernel_apply (κ : Kernel Held Pos) (a : Held)
    (home U : Set X) (hHome : MeasurableSet home) (hU : MeasurableSet U)
    (hMass : 0 < ∑ i, hitWeight κ home U i a) :
    s.warmTransportOrderedGibbsHitLabelKernel t mark hRoot hFrozen κ home U hHome hU a =
      (warmRouteTerminalHitPMF (κ a) (labels home a) U hMass).toMeasure := by
  apply Measure.ext_of_singleton
  intro i
  rw [warmTransportOrderedGibbsHitLabelKernel, deletionEndpointSampler_apply,
    ite_eq_right (show deletionLabelWeight (hitWeight κ home U) a ≠ 0 from hMass.ne'),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
  have hDet (j : Label) : (det j) a {i} = if j = i then 1 else 0 := by
    rw [Kernel.const_apply, Measure.dirac_apply' _ (measurableSet_singleton i)]
    simp only [mem_singleton_iff, Set.indicator, Pi.one_apply]
  simp only [hDet, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
