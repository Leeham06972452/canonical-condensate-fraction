import BoseEinstein.OpenArmWholePeriodStitchedLaw
import Mathlib.Probability.Kernel.Composition.Prod

/-! # The reconstructed measure of normalized whole-arm samples -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory OAI.HardSphere
open scoped ENNReal BigOperators

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private def exteriorPinKernel (q : s.Exterior) : Kernel s.ExposedArray (ConfigurationPath 1 b.side) where
  toFun z := wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ s.halfTime (s.exteriorEndpoints z q)
  measurable' := by
    have h := measurable_openArmCutPinnedMeasure ⟨1, b.side⟩ s.halfTime []
    have hEq : openArmCutPinnedMeasure ⟨1, b.side⟩ s.halfTime [] =
        wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ s.halfTime := funext (openArmCutPinnedMeasure_nil _ _)
    exact (hEq ▸ h).comp (s.measurable_exteriorEndpoints q)

private instance (q : s.Exterior) : IsFiniteKernel (s.exteriorPinKernel q) := by
  obtain ⟨C, hC, h⟩ := bridgeEndpointKernel_bounded ⟨1, b.side⟩ s.halfTime.property
    (fun _ ↦ le_rfl (a := (1 : ℝ≥0∞)))
  refine ⟨C, hC.lt_top, fun z ↦ ?_⟩
  let e := s.exteriorEndpoints z q
  have := isProbabilityMeasure_freePinnedPathLaw ⟨1, b.side⟩ s.halfTime.property e
  change wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ s.halfTime e Set.univ ≤ C
  rw [wholePeriodElementaryPinnedMeasure, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact h e

private def armPinKernel (a : s.Arm) : Kernel s.ExposedArray (ConfigurationPath 1 b.side) :=
  (freePinnedPathKernel ⟨1, b.side⟩ s.armDuration.val).comap (fun z ↦ s.armEndpoints z a)
    (s.measurable_armEndpoints a)

private instance (a : s.Arm) : IsMarkovKernel (s.armPinKernel a) := by
  have := freePinnedPathKernel_isMarkov ⟨1, b.side⟩ s.armDuration.property
  exact Kernel.IsMarkovKernel.comap _ (s.measurable_armEndpoints a)

abbrev PriorSample := s.ExposedArray × (s.ExteriorArray × s.ArmArray)

/-- Once the exposed endpoints are fixed, exterior records and full
arms are sampled independently from their corresponding path measures. -/
def stitchedKernel [Fintype s.Exterior] : Kernel s.ExposedArray (s.ExteriorArray × s.ArmArray) :=
  (openArmFiniteProductKernel s.exteriorPinKernel).prod (openArmFiniteProductKernel s.armPinKernel)

instance [Fintype s.Exterior] : IsFiniteKernel s.stitchedKernel := by
  unfold stitchedKernel
  infer_instance

theorem stitchedKernel_apply [Fintype s.Exterior] (z : s.ExposedArray) :
    s.stitchedKernel z = (s.exteriorMeasure z).prod (s.armPrior z) :=
  Kernel.prod_apply _ _ z

/-- Recover the original endpoint configurations and elementary paths
by cutting each full arm and inserting its pieces at the physical slots. -/
def reconstruct (p : s.PriorSample) : LabelledEndpoints b × WholePeriodPathArray b :=
  (s.vertexRecords.symm ((fun a ↦ (s.cutArm (p.2.2 a)).1), p.1),
    s.pathRecords.symm ((fun a ↦ (s.cutArm (p.2.2 a)).2), p.2.1))

theorem measurable_reconstruct : Measurable s.reconstruct := by
  have hCut (a : s.Arm) : Measurable (fun p : s.PriorSample ↦ s.cutArm (p.2.2 a)) :=
    s.measurable_cutArm.comp ((measurable_pi_apply a).comp measurable_snd.snd)
  have hY : Measurable (fun p : s.PriorSample ↦ fun a ↦ (s.cutArm (p.2.2 a)).1) :=
    measurable_pi_iff.mpr (fun a ↦ (hCut a).fst)
  have hX : Measurable (fun p : s.PriorSample ↦ fun a ↦ (s.cutArm (p.2.2 a)).2) :=
    measurable_pi_iff.mpr (fun a ↦ (hCut a).snd)
  exact (s.vertexRecords.symm.measurable.comp (hY.prodMk measurable_fst)).prodMk
    (s.pathRecords.symm.measurable.comp (hX.prodMk measurable_snd.fst))

theorem measurable_armHeat : Measurable s.armHeat := by
  unfold armHeat
  exact Finset.measurable_prod _ (fun a _ ↦
    (measurable_bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val measurable_const).comp
      (s.measurable_armEndpoints a))

def priorWeight (v : Interaction) (p : s.PriorSample) : ℝ≥0∞ :=
  s.armHeat p.1 * wholePeriodChronologicalInteraction b v s.halfTime.val (s.reconstruct p).2

theorem measurable_priorWeight (v : Interaction) : Measurable (s.priorWeight v) :=
  (s.measurable_armHeat.comp measurable_fst).mul
    ((measurable_wholePeriodChronologicalInteraction b v s.halfTime.val).comp s.measurable_reconstruct.snd)

/-- Pushforward of the weighted exposed-endpoint, exterior and
independent normalized full-arm law is the original canonical law on
chronological slots. -/
theorem map_fixedTwoCutLoopMeasure_eq_stitched [Fintype s.Exposed] [Fintype s.Exterior] (v : Interaction) :
    (fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second).map
        (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second) =
      ((s.exposedVolume ⊗ₘ s.stitchedKernel).withDensity (s.priorWeight v)).map s.reconstruct := by
  refine Measure.ext_of_lintegral _ (fun f hf ↦ ?_)
  rw [lintegral_map hf (measurable_fixedTwoCutChronologicalPaths b s.halfTime s.first s.second),
    lintegral_map hf s.measurable_reconstruct]
  change _ = ∫⁻ p, (f ∘ s.reconstruct) p ∂(s.exposedVolume ⊗ₘ s.stitchedKernel).withDensity (s.priorWeight v)
  rw [lintegral_withDensity_eq_lintegral_mul _ (s.measurable_priorWeight v) (hf.comp s.measurable_reconstruct)]
  let G (p : s.PriorSample) := s.priorWeight v p * f (s.reconstruct p)
  have hG : Measurable G := (s.measurable_priorWeight v).mul (hf.comp s.measurable_reconstruct)
  change _ = ∫⁻ p, G p ∂s.exposedVolume ⊗ₘ s.stitchedKernel
  rw [Measure.lintegral_compProd hG, s.lintegral_fixedTwoCutLoopMeasure_stitchWholeArms v hf]
  refine lintegral_congr (μ := s.exposedVolume) (fun z ↦ ?_)
  let H (q : s.ExteriorArray × s.ArmArray) := G (z, q)
  have hH : Measurable H := hG.comp (measurable_const.prodMk measurable_id)
  change _ = ∫⁻ q, H q ∂s.stitchedKernel z
  rw [s.stitchedKernel_apply, lintegral_prod H hH.aemeasurable]
  refine lintegral_congr (μ := s.exteriorMeasure z) (fun ξ ↦ ?_)
  let T (ω : s.ArmArray) := s.fullArmTest v f z ω ξ
  have hT : Measurable T := by
    have hQ : Measurable (fun ω : s.ArmArray ↦ s.reconstruct (z, ξ, ω)) :=
      s.measurable_reconstruct.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact ((measurable_wholePeriodChronologicalInteraction b v s.halfTime.val).comp hQ.snd).mul (hf.comp hQ)
  change s.armHeat z * (∫⁻ ω, T ω ∂s.armPrior z) = ∫⁻ ω, H (ξ, ω) ∂s.armPrior z
  rw [← lintegral_const_mul _ hT]
  exact lintegral_congr (fun ω ↦ (mul_assoc _ _ _).symm)

end
end BoseEinstein.OpenArmWholePeriodStitch
