import BoseEinstein.CanonicalTerminalCountMean
import BoseEinstein.FreeClosedCycleMass

/-! # A free closed cycle rooted in a terminal region -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere
open scoped ENNReal
open private uniformConfigurationShift from BoseEinstein.CuttingTranslations
open private windingDisplacement_translate from BoseEinstein.ConfinedSingletonTranslation
open private translateLoopPathSample from BoseEinstein.CanonicalTerminalCountMean

noncomputable section

private theorem freePermutationLoopMeasure_translate (b : Box) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (z : Torus b.side) :
    MeasurePreserving (translateLoopPathSample b z) (freePermutationLoopMeasure b t σ)
      (freePermutationLoopMeasure b t σ) := by
  let a := uniformConfigurationShift b z
  let E := translateLoopPathSample b z
  let _ := configurationVolume_isAddHaarMeasure b
  let _ : (volume : Measure (Configuration b)).IsAddRightInvariant :=
    IsAddLeftInvariant.isAddRightInvariant
  let _ := sfinite_loopPathReference b
  have hT := measurePreserving_add_right (volume : Measure (Configuration b)) a
  have hR : MeasurePreserving E (loopPathReference b) (loopPathReference b) :=
    (hT.prod hT).prod (MeasurePreserving.id ((loopBranchReference b).prod (loopBranchReference b)))
  let W := freeLoopSampleWeight b t σ
  have hW : W ∘ E = W := by
    funext p
    have hShift (Y : Configuration b) :
        relabelConfiguration b σ (Y + a) = relabelConfiguration b σ Y + a := by
      funext i
      simp only [relabelConfiguration_apply, Pi.add_apply, a, uniformConfigurationShift]
    change freeLoopBranchWeight b t (p.1.1 + a, p.1.2 + a) p.2.1 *
        freeLoopBranchWeight b t (p.1.1 + a, relabelConfiguration b σ (p.1.2 + a)) p.2.2 =
      freeLoopBranchWeight b t p.1 p.2.1 * freeLoopBranchWeight b t
        (p.1.1, relabelConfiguration b σ p.1.2) p.2.2
    rw [hShift]
    unfold freeLoopBranchWeight
    rw [windingDisplacement_translate b a p.1 p.2.1.1,
      windingDisplacement_translate b a (p.1.1, relabelConfiguration b σ p.1.2) p.2.2.1]
  refine ⟨hR.measurable, ?_⟩
  have hMap := map_withDensity_comp_of_preserving hR (measurable_freeLoopSampleWeight b t σ)
  change ((loopPathReference b).withDensity (W ∘ E)).map E = (loopPathReference b).withDensity W at hMap
  rw [hW] at hMap
  exact hMap

/-- The closed phase-zero position of one cycle label. -/
def closedCycleRootPosition (b : Box) (i : Fin b.particles) (p : LoopPathSample b) : Torus b.side :=
  p.1.2 i

theorem measurable_closedCycleRootPosition (b : Box) (i : Fin b.particles) :
    Measurable (closedCycleRootPosition b i) :=
  (measurable_pi_apply i).comp measurable_fst.snd

/-- For a finite free loop measure, the phase-zero root has Haar volume
weighted by the total loop mass. -/
theorem freePermutationLoopMeasure_root_real (b : Box) (t : ℝ) (σ : Equiv.Perm (Fin b.particles))
    [IsFiniteMeasure (freePermutationLoopMeasure b t σ)] (i : Fin b.particles)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    let μ := freePermutationLoopMeasure b t σ
    μ.real (closedCycleRootPosition b i ⁻¹' A) =
      ((volume : Measure (Torus b.side)).real A / b.volume) * μ.real univ := by
  intro μ
  let f := closedCycleRootPosition b i
  have hf : Measurable f := measurable_closedCycleRootPosition b i
  let _ := localState_torusVolume_isAddHaarMeasure b.side
  let _ : (μ.map f).IsAddLeftInvariant := isAddLeftInvariant_map_of_equivariant μ f hf
    (translateLoopPathSample b) (fun z ↦ (freePermutationLoopMeasure_translate b t σ z).measurable)
    (fun z ↦ (freePermutationLoopMeasure_translate b t σ z).map_eq)
    (fun z p ↦ add_comm (p.1.2 i) z) (fun _ ↦ measurable_const.add measurable_id)
  have hVolume : (volume : Measure (Torus b.side)).real univ = b.volume := localState_torusVolumeReal b.side
  have h := stationary_measure_real_apply (μ.map f) volume (by rw [hVolume]; exact b.volume_pos) A
  rw [hVolume] at h
  simpa only [measureReal_def, Measure.map_apply hf hA,
    Measure.map_apply hf MeasurableSet.univ, preimage_univ] using h

/-- Fixing one root in any terminal region replaces one torus volume by
the volume of the region in the free closed-cycle return weight. -/
theorem freePermutationLoopMeasure_finRotate_root (b : Box) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (i : Fin (n + 1)) {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    freePermutationLoopMeasure (b.withParticles (n + 1)) t (finRotate (n + 1))
      (closedCycleRootPosition (b.withParticles (n + 1)) i ⁻¹' A) =
        (volume : Measure (Torus b.side)) A * freeTorusHeatKernel b.side ((n + 1 : ℕ) * (2 * t)) 0 0 := by
  let B := b.withParticles (n + 1)
  let μ := freePermutationLoopMeasure B t (finRotate (n + 1))
  let k := freeTorusHeatKernel b.side ((n + 1 : ℕ) * (2 * t)) 0 0
  have hk : k ≠ ∞ := freeTorusHeatKernel_ne_top b.side (by positivity) 0 0
  have hMass : μ univ = ENNReal.ofReal b.volume * k := freePermutationLoopMeasure_finRotate_univ b ht n
  let _ : IsFiniteMeasure μ := ⟨by rw [hMass]; exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk).lt_top⟩
  have h := freePermutationLoopMeasure_root_real B t (finRotate (n + 1)) i hA
  change μ.real (closedCycleRootPosition B i ⁻¹' A) =
    ((volume : Measure (Torus b.side)).real A / b.volume) * μ.real univ at h
  rw [show μ.real univ = (μ univ).toReal from rfl, hMass, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal b.volume_pos.le] at h
  change μ (closedCycleRootPosition B i ⁻¹' A) = volume A * k
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, h]
  have hCancel : ((volume : Measure (Torus b.side)).real A / b.volume) * (b.volume * k.toReal) =
      volume.real A * k.toReal := by field_simp [b.volume_pos.ne']
  rw [hCancel, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal hk]

end
end BoseEinstein
