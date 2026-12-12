import BoseEinstein.HalfPeriodBridgeLaw
import BoseEinstein.HalfPeriodDiagonal
import BoseEinstein.HalfPeriodRawKernel

/-!
# Endpoint marginals of a canonical half-period

The first branch has endpoint density given by the product of the
labelled and the bosonic kernels. Symmetry makes both endpoint laws
equal to the normalized heat diagonal.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

def canonicalHalfEndpointDensity (b : Box) (v : Interaction) (T : Temperature)
    (p : LabelledEndpoints b) : ℝ≥0∞ :=
  (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
    ENNReal.ofReal (interactionKernel b v (T.val⁻¹ / 2) p *
      symmetrizedHeatKernel b v (T.val⁻¹ / 2) p)

theorem measurable_canonicalHalfEndpointDensity (b : Box) (v : Interaction) (T : Temperature) :
    Measurable (canonicalHalfEndpointDensity b v T) :=
  ((measurable_interactionKernel b v _).mul (measurable_symmetrizedHeatKernel b v _)).ennreal_ofReal.const_mul _

set_option maxHeartbeats 450000 in
theorem map_canonicalHalfMeasure_endpoints (b : Box) (v : Interaction) (T : Temperature) :
    (canonicalHalfMeasure b v T).map (bridgeSampleEndpoints b) =
      (EndpointVolume b).withDensity (canonicalHalfEndpointDensity b v T) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  have h : bridgeSampleEndpoints b ∘ (branchToBridgeSample b ∘ firstBranch b) =
      Prod.fst ∘ firstBranch b := by
    funext p
    exact bridgeSampleEndpoints_branchToBridgeSample b (firstBranch b p)
  rw [canonicalHalfMeasure, Measure.map_map (measurable_bridgeSampleEndpoints b)
    ((measurable_branchToBridgeSample b).comp (measurable_firstBranch b)),
    h, ← Measure.map_map measurable_fst (measurable_firstBranch b),
    map_canonicalLoopMeasure_firstBranch, map_fst_withDensity_prod (measurable_firstBranchDensity b v T)]
  apply withDensity_congr_ae
  refine Eventually.of_forall (fun p ↦ ?_)
  dsimp only [firstBranchDensity, canonicalHalfEndpointDensity]
  have hB := measurable_loopBranchWeight_at b v t p
  rw [lintegral_const_mul _ (hB.mul_const _), lintegral_mul_const _ hB, lintegral_loopBranchWeight,
    ← ofReal_interactionKernel b v ht, ← ENNReal.ofReal_mul (interactionKernel_nonneg b v t p)]

/-- The normalized heat-diagonal density of either endpoint. -/
def canonicalHalfPositionDensity (b : Box) (v : Interaction) (T : Temperature)
    (X : Configuration b) : ℝ≥0∞ :=
  (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
    ENNReal.ofReal (heatDiagonalDensity b v (T.val⁻¹ / 2) X)

theorem measurable_canonicalHalfPositionDensity (b : Box) (v : Interaction) (T : Temperature) :
    Measurable (canonicalHalfPositionDensity b v T) :=
  (measurable_heatDiagonalDensity b v _).ennreal_ofReal.const_mul _

def canonicalHalfPositionMeasure (b : Box) (v : Interaction) (T : Temperature) : Measure (Configuration b) :=
  volume.withDensity (canonicalHalfPositionDensity b v T)

theorem map_canonicalHalfMeasure_start (b : Box) (v : Interaction) (T : Temperature) :
    (canonicalHalfMeasure b v T).map Prod.snd = canonicalHalfPositionMeasure b v T := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  change (canonicalHalfMeasure b v T).map (Prod.fst ∘ bridgeSampleEndpoints b) = _
  rw [← Measure.map_map measurable_fst (measurable_bridgeSampleEndpoints b),
    map_canonicalHalfMeasure_endpoints, map_fst_withDensity_prod (measurable_canonicalHalfEndpointDensity b v T)]
  apply withDensity_congr_ae
  refine Eventually.of_forall (fun X ↦ ?_)
  let f (Y : Configuration b) := interactionKernel b v t (X, Y) * symmetrizedHeatKernel b v t (X, Y)
  have hF : Measurable f := ((measurable_interactionKernel b v t).mul
    (measurable_symmetrizedHeatKernel b v t)).comp (measurable_const.prodMk measurable_id)
  have hn (Y : Configuration b) : 0 ≤ f Y :=
    mul_nonneg (interactionKernel_nonneg b v t _) (symmetrizedHeatKernel_nonneg b v t _)
  obtain ⟨C, hC, hB⟩ := interactionKernel_bounded b v ht
  obtain ⟨D, _, hB'⟩ := symmetrizedHeatKernel_bounded b v ht
  have hI : Integrable f := by
    refine (integrable_const (C*D)).mono' hF.aestronglyMeasurable (Eventually.of_forall (fun Y ↦ ?_))
    rw [Real.norm_of_nonneg (hn Y)]
    exact mul_le_mul (hB (X, Y)) (hB' (X, Y)) (symmetrizedHeatKernel_nonneg b v t _) hC
  change (∫⁻ Y, (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * ENNReal.ofReal (f Y)) =
    (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * ENNReal.ofReal (heatDiagonalDensity b v t X)
  rw [lintegral_const_mul _ hF.ennreal_ofReal, heatDiagonalDensity_eq_integral_raw_mul_symmetrized b v ht,
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn)]

theorem map_canonicalHalfMeasure_end (b : Box) (v : Interaction) (T : Temperature) :
    (canonicalHalfMeasure b v T).map (Prod.snd ∘ bridgeSampleEndpoints b) =
      canonicalHalfPositionMeasure b v T := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  let μ := (EndpointVolume b).withDensity (canonicalHalfEndpointDensity b v T)
  have hS : MeasurePreserving (Prod.swap : LabelledEndpoints b → LabelledEndpoints b)
      (EndpointVolume b) (EndpointVolume b) := Measure.measurePreserving_swap
  have hP : (canonicalHalfEndpointDensity b v T) ∘ Prod.swap =ᵐ[EndpointVolume b]
      canonicalHalfEndpointDensity b v T := by
    filter_upwards [interactionKernel_symmetric_ae b v ht, symmetrizedHeatKernel_symmetric_ae b v ht] with p hp hq
    simp only [Function.comp_apply, canonicalHalfEndpointDensity, Prod.swap]
    rw [← hp, ← hq]
  have hM : μ.map Prod.swap = μ := by
    change ((EndpointVolume b).withDensity _).map _ = _
    rw [← withDensity_congr_ae hP]
    exact map_withDensity_comp_of_preserving hS (measurable_canonicalHalfEndpointDensity b v T)
  rw [← Measure.map_map measurable_snd (measurable_bridgeSampleEndpoints b), map_canonicalHalfMeasure_endpoints]
  change μ.map (Prod.fst ∘ Prod.swap) = _
  rw [← Measure.map_map measurable_fst measurable_swap, hM]
  dsimp only [μ]
  rw [← map_canonicalHalfMeasure_endpoints b v T,
    Measure.map_map measurable_fst (measurable_bridgeSampleEndpoints b)]
  exact map_canonicalHalfMeasure_start b v T

theorem isProbabilityMeasure_canonicalHalfPositionMeasure (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T) :
    IsProbabilityMeasure (canonicalHalfPositionMeasure b v T) := by
  rw [← map_canonicalHalfMeasure_start]
  let _ := isProbabilityMeasure_canonicalHalfMeasure b v T hZ
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance

end
end BoseEinstein
