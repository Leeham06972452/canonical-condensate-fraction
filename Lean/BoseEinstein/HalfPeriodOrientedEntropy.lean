import BoseEinstein.HalfPeriodParticleEntropy
import BoseEinstein.HalfPeriodBranchSwap

/-!
# Entropy in both orientations of the canonical half-periods

Both branches in the loop representation issue from the common midpoint.
The first branch is reversed when the loop is traversed from its outside
cut. Reversing and recentering increments preserves the free reference.
-/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

noncomputable section

/-- The lifted increments of the bridge from the midpoint to the
permuted outside endpoint. -/
def canonicalSecondHalfIncrementLaw (b : Box) (v : Interaction) (T : Temperature)
    (i : Fin b.particles) : Measure HalfIncrementPath :=
  (canonicalLoopMeasure b v T).map
    (fun p ↦ liftedHalfIncrements b (T.val⁻¹ / 2) (branchToBridgeSample b (secondBranch b p)) i)

theorem canonicalSecondHalfIncrementLaw_eq (b : Box) (v : Interaction) (T : Temperature)
    (i : Fin b.particles) :
    canonicalSecondHalfIncrementLaw b v T i = canonicalHalfIncrementLaw b v T i := by
  let t := T.val⁻¹ / 2
  let G (p : BridgeSample b) := liftedHalfIncrements b t p i
  let F := G ∘ branchToBridgeSample b
  have hG : Measurable G := (measurable_pi_apply i).comp (measurable_liftedHalfIncrements b t)
  have hF : Measurable F := hG.comp (measurable_branchToBridgeSample b)
  have h₂ : Measurable (secondBranch b) := (measurable_firstBranch b).comp (measurable_swapCanonicalLoopBranches b)
  change (canonicalLoopMeasure b v T).map (F ∘ secondBranch b) =
    (canonicalHalfMeasure b v T).map G
  rw [← Measure.map_map hF h₂, map_canonicalLoopMeasure_secondBranch, canonicalHalfMeasure,
    Measure.map_map hG ((measurable_branchToBridgeSample b).comp (measurable_firstBranch b)),
    Measure.map_map hF (measurable_firstBranch b)]
  rfl

/-- The lifted increments of the first half when traversed toward the
midpoint from the outside cut. -/
def canonicalReversedHalfIncrementLaw (b : Box) (v : Interaction) (T : Temperature)
    (i : Fin b.particles) : Measure HalfIncrementPath :=
  (canonicalHalfIncrementLaw b v T i).map reverseHalfIncrement

private theorem isFiniteMeasure_canonicalHalfIncrementLaw (b : Box) (v : Interaction) (T : Temperature)
    (i : Fin b.particles) : IsFiniteMeasure (canonicalHalfIncrementLaw b v T i) := by
  by_cases hZ : 0 < interactionPartitionFunction b v T
  · let _ := isProbabilityMeasure_canonicalHalfIncrementLaw b v T hZ i
    infer_instance
  · have ht : 0 < T.val⁻¹ / 2 := div_pos (inv_pos.mpr T.property) (by positivity)
    have hp : permutationLoopMeasure b v (T.val⁻¹ / 2) = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      rw [permutationLoopMeasure_univ b v ht, ← interactionPartitionFunction_eq_symmetrizedCycleTrace b v T,
        ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hZ)]
    have hLoop : canonicalLoopMeasure b v T = 0 := by rw [canonicalLoopMeasure, hp, smul_zero]
    rw [canonicalHalfIncrementLaw, canonicalHalfMeasure, hLoop, Measure.map_zero, Measure.map_zero]
    infer_instance

theorem klDiv_canonicalReversedHalfIncrementLaw_le (b : Box) (v : Interaction) (T : Temperature)
    (i : Fin b.particles) :
    klDiv (canonicalReversedHalfIncrementLaw b v T i) (freeHalfIncrementLaw (T.val⁻¹ / 2)) ≤
      klDiv (canonicalHalfIncrementLaw b v T i) (freeHalfIncrementLaw (T.val⁻¹ / 2)) := by
  let _ := isFiniteMeasure_canonicalHalfIncrementLaw b v T i
  let ν := freeHalfIncrementLaw (T.val⁻¹ / 2)
  have hR := measurePreserving_reverseHalfIncrement (T.val⁻¹ / 2)
  have h := klDiv_map_le (canonicalHalfIncrementLaw b v T i) ν hR.measurable
  rwa [hR.map_eq] at h

theorem eventually_normalPhase_klDiv_orientedHalfIncrementLaws_le (v : Interaction) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ T : Temperature, idealTemperature ρ ≤ T.val →
      ∀ᶠ b in thermodynamic ρ, ∀ j ≤ b.particles, ∀ i : Fin j,
        klDiv (canonicalReversedHalfIncrementLaw ⟨j, b.side⟩ v T i) (freeHalfIncrementLaw (T.val⁻¹ / 2)) ≤
            ENNReal.ofReal (Real.log (192 * Real.exp 1 / confinementLowerConstant)) ∧
          klDiv (canonicalSecondHalfIncrementLaw ⟨j, b.side⟩ v T i) (freeHalfIncrementLaw (T.val⁻¹ / 2)) ≤
            ENNReal.ofReal (Real.log (192 * Real.exp 1 / confinementLowerConstant)) := by
  filter_upwards [eventually_normalPhase_klDiv_canonicalHalfIncrementLaw_le v] with ρ hρ
  intro T hT
  filter_upwards [hρ T hT] with b hb
  intro j hj i
  rw [canonicalSecondHalfIncrementLaw_eq]
  exact ⟨(klDiv_canonicalReversedHalfIncrementLaw_le ⟨j, b.side⟩ v T i).trans (hb j hj i), hb j hj i⟩

end
end BoseEinstein
