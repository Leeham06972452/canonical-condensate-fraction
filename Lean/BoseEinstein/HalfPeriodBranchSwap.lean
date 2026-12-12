import BoseEinstein.HalfPeriodBranchMarginal

/-!
# Interchanging the two canonical half bridges

Swapping the half bridges changes the closing permutation to its inverse
and relabels the outside endpoint. The loop measure is invariant under
this operation, so either branch has the same law from the midpoint.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

private def swapFixedLoopBranches (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (p : LoopPathSample b) : LoopPathSample b :=
  ((p.1.1, relabelConfiguration b σ p.1.2), p.2.2, p.2.1)

private theorem measurePreserving_swapFixedLoopBranches (b : Box)
    (σ : Equiv.Perm (Fin b.particles)) :
    MeasurePreserving (swapFixedLoopBranches b σ)
      ((EndpointVolume b).prod ((loopBranchReference b).prod (loopBranchReference b)))
      ((EndpointVolume b).prod ((loopBranchReference b).prod (loopBranchReference b))) :=
  ((MeasurePreserving.id (volume : Measure (Configuration b))).prod
    (measurePreserving_relabelConfiguration b σ)).prod Measure.measurePreserving_swap

private theorem map_fixedPermutationLoopMeasure_swapFixedLoopBranches (b : Box) (v : Interaction)
    (t : ℝ) (σ : Equiv.Perm (Fin b.particles)) :
    (fixedPermutationLoopMeasure b v t σ).map (swapFixedLoopBranches b σ) =
      fixedPermutationLoopMeasure b v t σ⁻¹ := by
  let U := swapFixedLoopBranches b σ
  have hU := measurePreserving_swapFixedLoopBranches b σ
  have hs := map_withDensity_comp_of_preserving hU (measurable_loopSampleWeight b v t σ⁻¹)
  change (Measure.withDensity _ _).map U = fixedPermutationLoopMeasure b v t σ⁻¹ at hs
  rw [← hs]
  congr 1
  apply withDensity_congr_ae
  refine Eventually.of_forall (fun p ↦ ?_)
  let q : LabelledEndpoints b := (p.1.1, relabelConfiguration b σ p.1.2)
  have h : relabelConfiguration b σ⁻¹ q.2 = p.1.2 := by
    funext i
    simp [q, relabelConfiguration_apply]
  change loopBranchWeight b v t p.1 p.2.1 * loopBranchWeight b v t q p.2.2 =
    loopBranchWeight b v t q p.2.2 *
      loopBranchWeight b v t (p.1.1, relabelConfiguration b σ⁻¹ q.2) p.2.1
  rw [h]
  exact mul_comm _ _

def swapCanonicalLoopBranches (b : Box) (p : CanonicalLoopSample b) : CanonicalLoopSample b :=
  (p.1⁻¹, swapFixedLoopBranches b p.1 p.2)

theorem measurable_swapCanonicalLoopBranches (b : Box) : Measurable (swapCanonicalLoopBranches b) := by
  apply measurable_from_prod_countable_right
  intro σ
  change Measurable (fun y : LoopPathSample b ↦ (σ⁻¹, swapFixedLoopBranches b σ y))
  exact measurable_const.prodMk (measurePreserving_swapFixedLoopBranches b σ).measurable

set_option maxHeartbeats 500000 in
theorem measurePreserving_swapCanonicalLoopBranches (b : Box) (v : Interaction) (T : Temperature) :
    MeasurePreserving (swapCanonicalLoopBranches b) (canonicalLoopMeasure b v T)
      (canonicalLoopMeasure b v T) := by
  let U := swapCanonicalLoopBranches b
  have hU := measurable_swapCanonicalLoopBranches b
  refine ⟨hU, ?_⟩
  let t := T.val⁻¹ / 2
  let G (σ : Equiv.Perm (Fin b.particles)) : Measure (CanonicalLoopSample b) :=
    (fixedPermutationLoopMeasure b v t σ).map (fun p ↦ (σ, p))
  have hMap (σ : Equiv.Perm (Fin b.particles)) : (G σ).map U = G σ⁻¹ := by
    have hm (τ : Equiv.Perm (Fin b.particles)) : Measurable (fun p : LoopPathSample b ↦ (τ, p)) :=
      measurable_const.prodMk measurable_id
    have hfix := (measurePreserving_swapFixedLoopBranches b σ).measurable
    unfold G
    rw [Measure.map_map hU (hm σ)]
    change (fixedPermutationLoopMeasure b v t σ).map ((fun p ↦ (σ⁻¹, p)) ∘ swapFixedLoopBranches b σ) = _
    rw [← Measure.map_map (hm σ⁻¹) hfix, map_fixedPermutationLoopMeasure_swapFixedLoopBranches]
  have hSum : (∑ σ : Equiv.Perm (Fin b.particles), G σ).map U = ∑ σ, G σ := by
    rw [← Measure.sum_fintype, Measure.map_sum hU.aemeasurable, congrArg Measure.sum (funext hMap),
      Measure.sum_fintype]
    let e : Equiv.Perm (Equiv.Perm (Fin b.particles)) := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
    simp only [Measure.sum_fintype]
    change (∑ σ, G (e σ)) = ∑ σ, G σ
    exact Equiv.sum_comp e G
  unfold canonicalLoopMeasure permutationLoopMeasure
  rw [Measure.map_smul _ hU.aemeasurable, Measure.map_smul _ hU.aemeasurable]
  exact congrArg (fun μ : Measure (CanonicalLoopSample b) ↦
    (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ •
      (ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) • μ)) hSum

/-- The second bridge, with its actual permuted outside endpoint. -/
def secondBranch (b : Box) (p : CanonicalLoopSample b) : BranchedEndpoints b :=
  ((p.2.1.1, relabelConfiguration b p.1 p.2.1.2), p.2.2.2)

theorem map_canonicalLoopMeasure_secondBranch (b : Box) (v : Interaction) (T : Temperature) :
    (canonicalLoopMeasure b v T).map (secondBranch b) =
      (canonicalLoopMeasure b v T).map (firstBranch b) := by
  have hu := measurePreserving_swapCanonicalLoopBranches b v T
  change (canonicalLoopMeasure b v T).map (firstBranch b ∘ swapCanonicalLoopBranches b) = _
  rw [← Measure.map_map (measurable_firstBranch b) hu.measurable, hu.map_eq]

end
end BoseEinstein
