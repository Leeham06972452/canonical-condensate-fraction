import BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
import BoseEinstein.StaticProbeSubperiodDisintegration

/-! Separate a single phase-zero root from the exact chronological whole-period law. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private armPinKernel from BoseEinstein.OpenArmWholePeriodStitchedMeasure

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- Reinsert one phase-zero position into fixed exposed vertices. -/
def sparseRootInsert (root : s.Active) (z : s.RootRemovedExposed root → Torus b.side)
    (x : Torus b.side) : s.ExposedArray :=
  (s.splitRootExposed root).symm (x, z)

theorem measurable_sparseRootInsert (root : s.Active) :
    Measurable (fun p : Torus b.side × (s.RootRemovedExposed root → Torus b.side) ↦
      s.sparseRootInsert root p.2 p.1) := (s.splitRootExposed root).symm.measurable

/-- Both endpoints of every exterior path are independent of the reinserted root. -/
theorem exteriorMeasure_sparseRootInsert [Fintype s.Exterior] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (x y : Torus b.side) :
    s.exteriorMeasure (s.sparseRootInsert root z x) =
      s.exteriorMeasure (s.sparseRootInsert root z y) := by
  unfold exteriorMeasure
  congr 1
  funext q
  simpa only [sparseRootInsert] using congrArg
    (wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ s.halfTime)
    (s.exteriorEndpoints_insertRootExposed root x y z q)

private def sparseExteriorKernel [Fintype s.Exterior] (root : s.Active) :
    Kernel (s.RootRemovedExposed root → Torus b.side) s.ExteriorArray :=
  s.freezeExteriorKernel.comap (s.sparseRootInsert root · 0)
    ((s.measurable_sparseRootInsert root).comp measurable_prodMk_left)

private instance [Fintype s.Exterior] (root : s.Active) : IsFiniteKernel (s.sparseExteriorKernel root) := by
  unfold sparseExteriorKernel
  infer_instance

private theorem sparseExteriorKernel_apply [Fintype s.Exterior] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) :
    s.sparseExteriorKernel root z = s.exteriorMeasure (s.sparseRootInsert root z 0) := by
  rw [sparseExteriorKernel, Kernel.comap_apply, s.freezeExteriorKernel_apply]

/-- The conditional mass of the original arms with the phase-zero position integrated out.
The test can contain the exact repulsive-field weight and a root event. -/
def sparseWholePeriodRootMass (root : s.Active) (v : Interaction)
    (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (z : s.RootRemovedExposed root → Torus b.side) (ξ : s.ExteriorArray) : ℝ≥0∞ :=
  ∫⁻ x, s.armHeat (s.sparseRootInsert root z x) *
    ∫⁻ ω, s.fullArmTest v f (s.sparseRootInsert root z x) ω ξ
      ∂s.armPrior (s.sparseRootInsert root z x)

private theorem measurable_sparseWholePeriodMassIntegrand (v : Interaction)
    {f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : (s.ExposedArray × s.ExteriorArray) ↦
      s.armHeat p.1 * ∫⁻ ω, s.fullArmTest v f p.1 ω p.2 ∂s.armPrior p.1) := by
  let Q : Kernel (s.ExposedArray × s.ExteriorArray) s.ArmArray :=
    (openArmFiniteProductKernel (armPinKernel s)).comap Prod.fst measurable_fst
  have : IsFiniteKernel Q := by unfold Q; infer_instance
  have hR : Measurable (fun p : (s.ExposedArray × s.ExteriorArray) × s.ArmArray ↦
      s.reconstruct (p.1.1, (p.1.2, p.2))) :=
    s.measurable_reconstruct.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hF : Measurable (fun p : (s.ExposedArray × s.ExteriorArray) × s.ArmArray ↦
      s.fullArmTest v f p.1.1 p.2 p.1.2) :=
    ((measurable_wholePeriodChronologicalInteraction b v s.halfTime.val).comp hR.snd).mul (hf.comp hR)
  exact (s.measurable_armHeat.comp measurable_fst).mul (hF.lintegral_kernel_prod_right' (κ := Q))

set_option maxHeartbeats 900000 in
/-- The original branch integral is an exterior integral of the local root mass.
The frozen physical trajectories and all exposed vertices other than the root
have identical measures for every choice of the root. -/
theorem lintegral_fixedTwoCutLoopMeasure_sparseWholePeriodRootMass
    [Fintype s.Exposed] [Fintype s.Exterior] (root : s.Active) (v : Interaction)
    {f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second p)
      ∂fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second) =
    ∫⁻ z, ∫⁻ ξ, s.sparseWholePeriodRootMass root v f z ξ
      ∂s.exteriorMeasure (s.sparseRootInsert root z 0) ∂s.rootRemovedExposedVolume root := by
  let F (p : s.ExposedArray × s.ExteriorArray) :=
    s.armHeat p.1 * ∫⁻ ω, s.fullArmTest v f p.1 ω p.2 ∂s.armPrior p.1
  have hF : Measurable F := s.measurable_sparseWholePeriodMassIntegrand v hf
  let G (p : Torus b.side × (s.RootRemovedExposed root → Torus b.side)) :=
    ∫⁻ ξ, F (s.sparseRootInsert root p.2 p.1, ξ) ∂s.sparseExteriorKernel root p.2
  let K : Kernel (Torus b.side × (s.RootRemovedExposed root → Torus b.side)) s.ExteriorArray :=
    (s.sparseExteriorKernel root).comap Prod.snd measurable_snd
  have : IsFiniteKernel K := by unfold K; infer_instance
  have hG : Measurable G := (hF.comp
    (((s.measurable_sparseRootInsert root).comp measurable_fst).prodMk measurable_snd)).lintegral_kernel_prod_right'
      (κ := K)
  rw [s.lintegral_fixedTwoCutLoopMeasure_stitchWholeArms v hf]
  calc
    _ = ∫⁻ e, G (s.splitRootExposed root e) ∂s.exposedVolume := by
      apply lintegral_congr
      intro e
      simp only [G, s.sparseExteriorKernel_apply]
      have hPin := s.exteriorMeasure_sparseRootInsert root (s.splitRootExposed root e).2
        (s.splitRootExposed root e).1 0
      change s.exteriorMeasure ((s.splitRootExposed root).symm (s.splitRootExposed root e)) = _ at hPin
      rw [MeasurableEquiv.symm_apply_apply] at hPin
      rw [← hPin]
      exact lintegral_congr fun ξ ↦ congrArg (fun e ↦ F (e, ξ))
        ((s.splitRootExposed root).symm_apply_apply e).symm
    _ = ∫⁻ p, G p ∂(volume : Measure (Torus b.side)).prod (s.rootRemovedExposedVolume root) :=
      (s.measurePreserving_splitRootExposed root).lintegral_comp hG
    _ = _ := by
      rw [lintegral_prod_symm' G hG]
      apply lintegral_congr
      intro z
      simp only [G, sparseWholePeriodRootMass, s.sparseExteriorKernel_apply]
      exact lintegral_lintegral_swap (hF.comp
        (((s.measurable_sparseRootInsert root).comp (measurable_fst.prodMk measurable_const)).prodMk
          measurable_snd)).aemeasurable

/-- A conditional comparison can be integrated over the true unchanged exterior. -/
theorem lintegral_fixedTwoCutLoopMeasure_sparseWholePeriod_compare
    [Fintype s.Exposed] [Fintype s.Exterior] (root : s.Active) (v : Interaction)
    {old new : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞}
    (hOld : Measurable old) (hNew : Measurable new)
    (hLocal : ∀ z ξ, s.sparseWholePeriodRootMass root v old z ξ ≤
      s.sparseWholePeriodRootMass root v new z ξ) :
    (∫⁻ p, old (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second p)
      ∂fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second) ≤
    ∫⁻ p, new (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second p)
      ∂fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second := by
  rw [s.lintegral_fixedTwoCutLoopMeasure_sparseWholePeriodRootMass root v hOld,
    s.lintegral_fixedTwoCutLoopMeasure_sparseWholePeriodRootMass root v hNew]
  exact lintegral_mono fun z ↦ lintegral_mono (hLocal z)

end
end BoseEinstein.OpenArmWholePeriodStitch
