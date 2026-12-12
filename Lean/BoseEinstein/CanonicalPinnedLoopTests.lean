import BoseEinstein.CanonicalPinnedBranches
import BoseEinstein.CanonicalVacancyHalves

/-!
# Integrating endpoint and path tests in the normalized canonical loop
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Both half paths and their two cut positions as a single observable. -/
def canonicalLoopCutPaths (b : Box) (T : Temperature) (p : CanonicalLoopSample b) :
    LabelledEndpoints b × (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) :=
  (p.2.1, canonicalLoopHalfPath b T false p, canonicalLoopHalfPath b T true p)

theorem measurable_canonicalLoopCutPaths (b : Box) (T : Temperature) :
    Measurable (canonicalLoopCutPaths b T) :=
  measurable_snd.fst.prodMk ((measurable_canonicalLoopHalfPath b T false).prodMk
    (measurable_canonicalLoopHalfPath b T true))

set_option maxHeartbeats 950000 in
/-- Canonical path tests disintegrate at the two cuts into the weighted
pinned bridge factors, with the closing permutation retained. -/
theorem lintegral_canonicalLoopMeasure_pinnedBranches (b : Box) (v : Interaction) (T : Temperature)
    {f : LabelledEndpoints b × (ConfigurationPath b.particles b.side ×
      ConfigurationPath b.particles b.side) → ℝ≥0∞} (hf : Measurable f) :
    let t := T.val⁻¹ / 2
    (∫⁻ p, f (canonicalLoopCutPaths b T p) ∂canonicalLoopMeasure b v T) =
      (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
        (ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ e, let e' := (e.1, relabelConfiguration b σ e.2)
            (bridgeEndpointKernel b t (fun _ ↦ 1) e * bridgeEndpointKernel b t (fun _ ↦ 1) e') *
              ∫⁻ ω, f (e, ω) ∂(interactionPinnedBranchMeasure b v t e).prod (interactionPinnedBranchMeasure b v t e')
            ∂EndpointVolume b) := by
  intro t
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  let F := f ∘ canonicalLoopCutPaths b T
  have hF : Measurable F := hf.comp (measurable_canonicalLoopCutPaths b T)
  change (∫⁻ p, F p ∂canonicalLoopMeasure b v T) = _
  rw [canonicalLoopMeasure, permutationLoopMeasure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_finsetSum_measure]
  simp only [smul_eq_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro σ _
  have hσ : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  rw [lintegral_map hF hσ]
  exact lintegral_fixedPermutationLoopMeasure_pinnedBranches b v ht σ hf

end
end BoseEinstein
