import BoseEinstein.CanonicalHalfPaths
import BoseEinstein.HalfPeriodBranchSwap

/-!
# The two canonical half paths with their common starting cut
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private def canonicalLoopBranch (b : Box) (i : Bool) : CanonicalLoopSample b → BranchedEndpoints b :=
  if i then secondBranch b else firstBranch b

private theorem measurable_canonicalLoopBranch (b : Box) (i : Bool) :
    Measurable (canonicalLoopBranch b i) := by
  cases i
  · exact measurable_firstBranch b
  · exact (measurable_firstBranch b).comp (measurable_swapCanonicalLoopBranches b)

/-- Either bridge in the common-midpoint orientation of the loop. -/
def canonicalLoopHalfPath (b : Box) (T : Temperature) (i : Bool)
    (p : CanonicalLoopSample b) : ConfigurationPath b.particles b.side :=
  bridgeTrajectory b (T.val⁻¹ / 2) (branchToBridgeSample b (canonicalLoopBranch b i p))

theorem measurable_canonicalLoopHalfPath (b : Box) (T : Temperature) (i : Bool) :
    Measurable (canonicalLoopHalfPath b T i) :=
  (continuous_bridgeTrajectory b (T.val⁻¹ / 2)).measurable.comp
    ((measurable_branchToBridgeSample b).comp (measurable_canonicalLoopBranch b i))

private theorem map_canonicalLoopMeasure_branchSample (b : Box) (v : Interaction) (T : Temperature)
    (i : Bool) :
    (canonicalLoopMeasure b v T).map (branchToBridgeSample b ∘ canonicalLoopBranch b i) =
      canonicalHalfMeasure b v T := by
  cases i
  · rfl
  · let μ := canonicalLoopMeasure b v T
    have h₂ : Measurable (secondBranch b) := measurable_canonicalLoopBranch b true
    change μ.map (branchToBridgeSample b ∘ secondBranch b) = _
    rw [← Measure.map_map (measurable_branchToBridgeSample b) h₂, map_canonicalLoopMeasure_secondBranch,
      Measure.map_map (measurable_branchToBridgeSample b) (measurable_firstBranch b)]
    rfl

/-- Each of the two half paths has the canonical half-path law. -/
theorem measurePreserving_canonicalLoopHalfPath (b : Box) (v : Interaction) (T : Temperature) (i : Bool) :
    MeasurePreserving (canonicalLoopHalfPath b T i) (canonicalLoopMeasure b v T)
      (canonicalHalfPathMeasure b v T) := by
  refine ⟨measurable_canonicalLoopHalfPath b T i, ?_⟩
  change (canonicalLoopMeasure b v T).map
    (bridgeTrajectory b (T.val⁻¹ / 2) ∘ (branchToBridgeSample b ∘ canonicalLoopBranch b i)) = _
  rw [← Measure.map_map (continuous_bridgeTrajectory b (T.val⁻¹ / 2)).measurable
    ((measurable_branchToBridgeSample b).comp (measurable_canonicalLoopBranch b i)),
    map_canonicalLoopMeasure_branchSample]
  rfl

set_option maxHeartbeats 1100000 in
/-- The two canonical half paths have the common midpoint positions at
their start and the prescribed outside positions at their ends. -/
theorem canonicalLoopHalfPath_endpoints_ae (b : Box) (v : Interaction) (T : Temperature) (i : Bool) :
    ∀ᵐ p ∂canonicalLoopMeasure b v T,
      pathEndpoints b (canonicalLoopHalfPath b T i p) =
        (p.2.1.1, if i then relabelConfiguration b p.1 p.2.1.2 else p.2.1.2) := by
  let t := T.val⁻¹ / 2
  let F := branchToBridgeSample b ∘ canonicalLoopBranch b i
  have hF : MeasurePreserving F (canonicalLoopMeasure b v T) (canonicalHalfMeasure b v T) :=
    ⟨(measurable_branchToBridgeSample b).comp (measurable_canonicalLoopBranch b i),
      map_canonicalLoopMeasure_branchSample b v T i⟩
  have hEnd : ∀ᵐ p ∂canonicalHalfMeasure b v T,
      pathEndpoints b (bridgeTrajectory b t p) = bridgeSampleEndpoints b p := by
    rw [canonicalHalfMeasure_eq_withDensity]
    apply (ae_withDensity_iff (measurable_canonicalHalfDensity b v T)).mpr
    filter_upwards [bridgeTrajectory_endpoints_ae b t] with p hp _
    exact Prod.ext hp.1 hp.2
  filter_upwards [hF.quasiMeasurePreserving.ae hEnd] with p hp
  change pathEndpoints b (canonicalLoopHalfPath b T i p) = bridgeSampleEndpoints b (F p) at hp
  rw [show F p = branchToBridgeSample b (canonicalLoopBranch b i p) from rfl,
    bridgeSampleEndpoints_branchToBridgeSample] at hp
  exact hp.trans (by cases i <;> rfl)

end
end BoseEinstein
