import BoseEinstein.OpenArmWholePeriodStitchedMeasure
import BoseEinstein.OpenArmLiftedPinnedProductLaw
import BoseEinstein.OpenArmPinnedPathReverse

/-! # Physical lifts of the canonical whole-period arms -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory OAI.HardSphere
open scoped ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

abbrev FreezeExterior := s.ExposedArray × s.ExteriorArray

abbrev FreezeArm := OpenArmPhysicalArm s.Arm

abbrev FreezeSample := s.FreezeExterior × ((s.Active × Fin 2) → s.FreezeArm)

/-- The incoming arm is side zero, and the outgoing arm is side one. -/
def freezeArmIndex : s.Active × Fin 2 ≃ s.Arm :=
  (Equiv.refl s.Active).prodCongr (finTwoEquiv.trans Equiv.boolNot)

/-- Both lifted arms run from the outer anchor to the mark. -/
def freezePins (a : s.Arm) (z : s.ExposedArray) : LabelledEndpoints ⟨1, b.side⟩ :=
  if a.2 then s.armEndpoints z a else (s.armEndpoints z a).swap

theorem measurable_freezePins (a : s.Arm) : Measurable (s.freezePins a) := by
  change Measurable (fun z : s.ExposedArray ↦ if a.2 then s.armEndpoints z a else (s.armEndpoints z a).swap)
  by_cases ha : a.2 = true
  · simp only [ite_eq_left ha]
    exact s.measurable_armEndpoints a
  · simp only [ite_eq_right ha]
    exact measurable_swap.comp (s.measurable_armEndpoints a)

/-- The arm law retains the assignment, lifted pins and bridge noise. -/
def freezeArmKernel (j : s.Active × Fin 2) : Kernel s.FreezeExterior s.FreezeArm :=
  (openArmTaggedLiftedPinnedKernel (s.freezeArmIndex j) b.side s.armDuration.property).comap
    (fun z ↦ s.freezePins (s.freezeArmIndex j) z.1)
    ((s.measurable_freezePins (s.freezeArmIndex j)).comp measurable_fst)

instance (j : s.Active × Fin 2) : IsMarkovKernel (s.freezeArmKernel j) := by
  unfold freezeArmKernel
  infer_instance

/-- The recorded tag and the projected anchor and mark pins are the original
exposed data almost surely under each arm kernel. -/
theorem freezeArmKernel_pins_ae (j : s.Active × Fin 2) (z : s.FreezeExterior) :
    ∀ᵐ p ∂s.freezeArmKernel j z, p.1 = s.freezeArmIndex j ∧
      openArmPhysicalAnchor b.side p = (s.freezePins (s.freezeArmIndex j) z.1).1 0 ∧
      localTorusPositionProject b.side p.2.2.1 = (s.freezePins (s.freezeArmIndex j) z.1).2 0 := by
  let tag := s.freezeArmIndex j
  let e := s.freezePins tag z.1
  let P := {p : s.FreezeArm | p.1 = tag ∧ openArmPhysicalAnchor b.side p = e.1 0 ∧
    localTorusPositionProject b.side p.2.2.1 = e.2 0}
  have hAnchor : Measurable (openArmPhysicalAnchor (B := s.Arm) b.side) :=
    (continuous_localTorusPositionProject b.side).measurable.comp measurable_snd.fst
  have hMark : Measurable (fun p : s.FreezeArm ↦ localTorusPositionProject b.side p.2.2.1) :=
    (continuous_localTorusPositionProject b.side).measurable.comp measurable_snd.snd.fst
  have hP : MeasurableSet P := (measurable_fst (measurableSet_singleton tag)).inter
    ((measurableSet_eq_fun hAnchor measurable_const).inter (measurableSet_eq_fun hMark measurable_const))
  have hTag : Measurable (Prod.mk tag : OpenArmPinnedSample → s.FreezeArm) := measurable_prodMk_left
  unfold freezeArmKernel
  rw [Kernel.comap_apply, openArmTaggedLiftedPinnedKernel, Kernel.map_apply _ hTag]
  exact (ae_map_iff hTag.aemeasurable hP).mpr <|
    (openArmLiftedPinnedKernel_pins_ae b.side s.armDuration.property e).mono (fun _ h ↦ ⟨rfl, h⟩)

/-- Read an arm in the chronological order used by the reconstructed loop. -/
def chronologicalFreezeArm (a : s.Arm) (ω : s.FreezeArm) : ConfigurationPath 1 b.side :=
  let path := openArmPinnedSamplePath b.side s.armDuration.val ω.2
  if a.2 then path else reverseConfigurationPath 1 b.side path

theorem measurable_chronologicalFreezeArm (a : s.Arm) : Measurable (s.chronologicalFreezeArm a) := by
  let path := openArmPinnedSamplePath b.side s.armDuration.val ∘ (Prod.snd : s.FreezeArm → OpenArmPinnedSample)
  have hp : Measurable path := (measurable_openArmPinnedSamplePath b.side s.armDuration.val).comp measurable_snd
  change Measurable (fun p : s.FreezeArm ↦ if a.2 then path p else reverseConfigurationPath 1 b.side (path p))
  by_cases ha : a.2 = true
  · simp only [ite_eq_left ha]
    exact hp
  · simp only [ite_eq_right ha]
    exact (reverseConfigurationPath_continuous 1 b.side).measurable.comp hp

theorem map_freezeArmKernel_chronological (j : s.Active × Fin 2) (z : s.FreezeExterior) :
    (s.freezeArmKernel j z).map (s.chronologicalFreezeArm (s.freezeArmIndex j)) =
      freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.armEndpoints z.1 (s.freezeArmIndex j)) := by
  let a := s.freezeArmIndex j
  let path := openArmPinnedSamplePath b.side s.armDuration.val ∘ (Prod.snd : s.FreezeArm → OpenArmPinnedSample)
  have hp : Measurable path := (measurable_openArmPinnedSamplePath b.side s.armDuration.val).comp measurable_snd
  have hPath : (s.freezeArmKernel j z).map path =
      freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.freezePins a z.1) := by
    unfold freezeArmKernel
    rw [Kernel.comap_apply, ← Kernel.map_apply _ hp, openArmTaggedLiftedPinnedKernel_map_path]
    rfl
  change (s.freezeArmKernel j z).map (s.chronologicalFreezeArm a) =
    freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.armEndpoints z.1 a)
  cases ha : a.2
  · have hread : s.chronologicalFreezeArm a = reverseConfigurationPath 1 b.side ∘ path := by
      funext p
      simp only [chronologicalFreezeArm, ha, Bool.false_eq_true, ite_false, path, Function.comp_apply]
    rw [hread, ← Measure.map_map (reverseConfigurationPath_continuous 1 b.side).measurable hp, hPath]
    calc
      _ = freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.freezePins a z.1).swap :=
        map_freePinnedPathLaw_reverse ⟨1, b.side⟩ s.armDuration.val (s.freezePins a z.1)
      _ = _ := by simp only [freezePins, ha, Bool.false_eq_true, ite_false, Prod.swap_swap]
  · have hread : s.chronologicalFreezeArm a = path := by
      funext p
      simp only [chronologicalFreezeArm, ha, ite_true, path, Function.comp_apply]
    rw [hread, hPath]
    simp only [freezePins, ha, ite_true]

/-- The frozen bath prior contains the exposed vertices and the independent
exterior elementary paths. -/
def freezeExteriorKernel [Fintype s.Exterior] : Kernel s.ExposedArray s.ExteriorArray :=
  s.stitchedKernel.map Prod.fst

instance [Fintype s.Exterior] : IsFiniteKernel s.freezeExteriorKernel := by
  unfold freezeExteriorKernel
  infer_instance

theorem freezeExteriorKernel_apply [Fintype s.Exterior] (z : s.ExposedArray) :
    s.freezeExteriorKernel z = s.exteriorMeasure z := by
  rw [freezeExteriorKernel, Kernel.map_apply _ measurable_fst, s.stitchedKernel_apply, Measure.map_fst_prod,
    measure_univ, one_smul]

def freezeExteriorMeasure [Fintype s.Exposed] [Fintype s.Exterior] : Measure s.FreezeExterior :=
  s.exposedVolume ⊗ₘ s.freezeExteriorKernel

instance [Fintype s.Exposed] [Fintype s.Exterior] : IsFiniteMeasure s.freezeExteriorMeasure := by
  unfold freezeExteriorMeasure
  infer_instance

/-- Drop the lift and the tag, retaining the exposed data and the
chronologically oriented torus paths. -/
def projectFreezeSample (p : s.FreezeSample) : s.PriorSample :=
  (p.1.1, p.1.2, fun a ↦ s.chronologicalFreezeArm a (p.2 (s.freezeArmIndex.symm a)))

theorem measurable_projectFreezeSample : Measurable s.projectFreezeSample :=
  measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_pi_iff.mpr fun a ↦
    (s.measurable_chronologicalFreezeArm a).comp ((measurable_pi_apply _).comp measurable_snd)))

private theorem map_freezeArmArray_chronological (z : s.FreezeExterior) :
    (openArmProductKernel s.freezeArmKernel z).map
      (fun ω a ↦ s.chronologicalFreezeArm a (ω (s.freezeArmIndex.symm a))) = s.armPrior z.1 := by
  let π : (s.Active × Fin 2 → ConfigurationPath 1 b.side) ≃ᵐ s.ArmArray :=
    MeasurableEquiv.piCongrLeft (fun _ : s.Arm ↦ ConfigurationPath 1 b.side) s.freezeArmIndex
  let φ (ω : s.Active × Fin 2 → s.FreezeArm) (j : s.Active × Fin 2) :=
    s.chronologicalFreezeArm (s.freezeArmIndex j) (ω j)
  let μ (a : s.Arm) := freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.armEndpoints z.1 a)
  have hμ (a : s.Arm) : IsProbabilityMeasure (μ a) :=
    isProbabilityMeasure_freePinnedPathLaw _ s.armDuration.property _
  have hφ : Measurable φ :=
    measurable_pi_iff.mpr fun j ↦ (s.measurable_chronologicalFreezeArm _).comp (measurable_pi_apply j)
  have hπ : MeasurePreserving π (Measure.pi fun j ↦ μ (s.freezeArmIndex j)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ s.freezeArmIndex
  have hΦ : (Measure.pi (fun j ↦ s.freezeArmKernel j z)).map φ =
      Measure.pi (fun j ↦ μ (s.freezeArmIndex j)) := by
    rw [show φ = fun ω j ↦ s.chronologicalFreezeArm (s.freezeArmIndex j) (ω j) from rfl,
      Measure.pi_map_pi (fun j ↦ (s.measurable_chronologicalFreezeArm (s.freezeArmIndex j)).aemeasurable)]
    exact congrArg Measure.pi (funext fun j ↦ s.map_freezeArmKernel_chronological j z)
  have hComp : (fun (ω : s.Active × Fin 2 → s.FreezeArm) a ↦
      s.chronologicalFreezeArm a (ω (s.freezeArmIndex.symm a))) = π ∘ φ := by
    funext ω a
    simp [π, φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  change (Measure.pi (fun j ↦ s.freezeArmKernel j z)).map _ = Measure.pi μ
  rw [hComp, ← Measure.map_map π.measurable hφ, hΦ, hπ.map_eq]

/-- The augmented reference law projects exactly to the checked stitched law. -/
theorem measurePreserving_projectFreezeSample [Fintype s.Exposed] [Fintype s.Exterior] :
    MeasurePreserving s.projectFreezeSample
      (s.freezeExteriorMeasure ⊗ₘ openArmProductKernel s.freezeArmKernel)
      (s.exposedVolume ⊗ₘ s.stitchedKernel) := by
  refine ⟨s.measurable_projectFreezeSample, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  let g := f ∘ s.projectFreezeSample
  have hg : Measurable g := hf.comp s.measurable_projectFreezeSample
  rw [lintegral_map hf s.measurable_projectFreezeSample]
  change (∫⁻ p, g p ∂s.freezeExteriorMeasure ⊗ₘ openArmProductKernel s.freezeArmKernel) = _
  rw [Measure.lintegral_compProd hg, freezeExteriorMeasure,
    Measure.lintegral_compProd hg.lintegral_kernel_prod_right', Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro z
  let F (q : s.ExteriorArray × s.ArmArray) := f (z, q)
  have hF : Measurable F := hf.comp measurable_prodMk_left
  rw [s.freezeExteriorKernel_apply, s.stitchedKernel_apply, lintegral_prod F hF.aemeasurable]
  apply lintegral_congr
  intro ξ
  let φ (ω : s.Active × Fin 2 → s.FreezeArm) (a : s.Arm) :=
    s.chronologicalFreezeArm a (ω (s.freezeArmIndex.symm a))
  have hφ : Measurable φ := measurable_pi_iff.mpr fun a ↦
    (s.measurable_chronologicalFreezeArm a).comp (measurable_pi_apply _)
  change (∫⁻ ω, F (ξ, φ ω) ∂openArmProductKernel s.freezeArmKernel (z, ξ)) =
    ∫⁻ a, F (ξ, a) ∂s.armPrior z
  have hMap := lintegral_map (μ := openArmProductKernel s.freezeArmKernel (z, ξ))
    (f := fun a : s.ArmArray ↦ F (ξ, a)) (hF.comp measurable_prodMk_left) hφ
  rw [s.map_freezeArmArray_chronological] at hMap
  exact hMap.symm

def freezeWeight (v : Interaction) : s.FreezeSample → ℝ≥0∞ :=
  s.priorWeight v ∘ s.projectFreezeSample

theorem measurable_freezeWeight (v : Interaction) : Measurable (s.freezeWeight v) :=
  (s.measurable_priorWeight v).comp s.measurable_projectFreezeSample

/-- The lifted, tagged law with the original canonical density reconstructs
the physical closed law in chronological slots. -/
theorem map_fixedTwoCutLoopMeasure_eq_liftedFreeze [Fintype s.Exposed] [Fintype s.Exterior]
    (v : Interaction) :
    (fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second).map
      (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second) =
      ((s.freezeExteriorMeasure ⊗ₘ openArmProductKernel s.freezeArmKernel).withDensity (s.freezeWeight v)).map
        (s.reconstruct ∘ s.projectFreezeSample) := by
  rw [s.map_fixedTwoCutLoopMeasure_eq_stitched v,
    ← Measure.map_map s.measurable_reconstruct s.measurable_projectFreezeSample, freezeWeight,
    map_withDensity_comp_of_preserving s.measurePreserving_projectFreezeSample (s.measurable_priorWeight v)]

end
end BoseEinstein.OpenArmWholePeriodStitch
