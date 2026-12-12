import BoseEinstein.SparseProbeRootInitialBinMajorant
import OAI.Analysis.HardSphere.Bridges.WienerStart

/-! Read the very same direct bridge from its proposed root pin. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking

noncomputable section

private def sparseProbeReverseScalarBridge (f : C(Time, ℝ)) : C(Time, ℝ) :=
  f.comp reverseTime

private theorem measurable_sparseProbeReverseScalarBridge :
    Measurable sparseProbeReverseScalarBridge := (ContinuousMap.compCLM ℝ ℝ reverseTime).continuous.measurable

private theorem sparseProbeReverseScalarBridge_preserving :
    MeasurePreserving sparseProbeReverseScalarBridge bridgeLaw bridgeLaw := by
  refine ⟨measurable_sparseProbeReverseScalarBridge, ?_⟩
  rw [bridgeLaw_center, Measure.map_map measurable_sparseProbeReverseScalarBridge centerMap.continuous.measurable]
  have hEq : (sparseProbeReverseScalarBridge ∘ centerMap) =ᵐ[wiener] (centerMap ∘ reverseIncrements) := by
    filter_upwards [wiener_start_zero] with f hf
    ext q
    simp only [Function.comp_apply, sparseProbeReverseScalarBridge, ContinuousMap.comp_apply, centerMap_apply,
      reverseIncrements_apply, reverseTime_one, hf, zero_sub]
    change f (reverseTime q) - (1 - (q : ℝ)) * f 1 = _
    ring
  rw [Measure.map_congr hEq,
    ← Measure.map_map centerMap.continuous.measurable reverseIncrements.continuous.measurable,
    reverseIncrements_preserving.map_eq]

/-- Pathwise reversal of all three centered bridge coordinates. -/
def sparseProbeReverseBridge (β : Bridge.Noise) : Bridge.Noise :=
  fun j ↦ sparseProbeReverseScalarBridge (β j)

theorem sparseProbeReverseBridge_preserving :
    MeasurePreserving sparseProbeReverseBridge Bridge.law Bridge.law := by
  have h := sparseProbeReverseScalarBridge_preserving
  refine ⟨Measurable.of_eval fun j ↦ h.measurable.comp (measurable_pi_apply j), ?_⟩
  unfold Bridge.law sparseProbeReverseBridge
  rw [Measure.pi_map_pi (fun _ ↦ h.measurable.aemeasurable)]
  simp only [h.map_eq]

/-- The direct pinned path with its pins swapped is the exact reverse
physical path, with the same normalized bridge noise law. -/
theorem sparseProbe_openArmPinnedSamplePath_reverse (L : SideLength) (t : ℝ) (u v : Point)
    (β : Bridge.Noise) :
    reverseConfigurationPath 1 L (openArmPinnedSamplePath L t (u, v, β)) =
      openArmPinnedSamplePath L t (v, u, sparseProbeReverseBridge β) := by
  ext q i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp only [reverseConfigurationPath_apply, openArmPinnedSamplePath_apply]
  apply congrArg (fun x : Point ↦ localTorusPositionProject L x j)
  funext l
  change (1 - (1 - (q : ℝ))) * u l + (1 - (q : ℝ)) * v l +
      Real.sqrt (2 * t) * β l (reverseTime q) =
    (1 - (q : ℝ)) * v l + (q : ℝ) * u l + Real.sqrt (2 * t) * β l (reverseTime q)
  ring

/-- Reversing the sampled direct path is the actual normalized pinned
law with the opposite pin taken as its start. -/
theorem sparseProbe_openArmPinnedSamplePath_map_reverse (L : SideLength) (t : ℝ) (u v : Point) :
    Bridge.law.map (fun β ↦ reverseConfigurationPath 1 L (openArmPinnedSamplePath L t (u, v, β))) =
      Bridge.law.map (fun β ↦ openArmPinnedSamplePath L t (v, u, β)) := by
  let P (β : Bridge.Noise) := openArmPinnedSamplePath L t (v, u, β)
  have hP : Measurable P := (measurable_openArmPinnedSamplePath L t).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [show (fun β ↦ reverseConfigurationPath 1 L (openArmPinnedSamplePath L t (u, v, β))) =
      P ∘ sparseProbeReverseBridge from funext (sparseProbe_openArmPinnedSamplePath_reverse L t u v),
    ← Measure.map_map hP sparseProbeReverseBridge_preserving.measurable,
    sparseProbeReverseBridge_preserving.map_eq]

end
end BoseEinstein
