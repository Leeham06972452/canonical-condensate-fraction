import BoseEinstein.OpenArmWholePeriodFreezeSlices

/-! # The physical lifts of the elementary whole-period exterior paths -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory OAI.HardSphere
open scoped ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

abbrev ExteriorLiftArray := s.Exterior → OpenArmPinnedSample

abbrev LiftedExterior := s.ExposedArray × s.ExteriorLiftArray

abbrev LiftedFreezeSample := s.LiftedExterior × ((s.Active × Fin 2) → s.FreezeArm)

private def exteriorHeat (q : s.Exterior) (z : s.ExposedArray) : ℝ≥0∞ :=
  bridgeEndpointKernel ⟨1, b.side⟩ s.halfTime.val (fun _ ↦ 1) (s.exteriorEndpoints z q)

private theorem measurable_exteriorHeat (q : s.Exterior) : Measurable (s.exteriorHeat q) :=
  (measurable_bridgeEndpointKernel ⟨1, b.side⟩ s.halfTime.val measurable_const).comp
    (s.measurable_exteriorEndpoints q)

private def exteriorLiftOne (q : s.Exterior) : Kernel s.ExposedArray OpenArmPinnedSample :=
  (((openArmLiftedPinnedKernel b.side s.halfTime.property).comap
    (fun z ↦ s.exteriorEndpoints z q) (s.measurable_exteriorEndpoints q))).withDensity
      (fun z _ ↦ s.exteriorHeat q z)

private theorem exteriorLiftOne_apply (q : s.Exterior) (z : s.ExposedArray) :
    s.exteriorLiftOne q z = s.exteriorHeat q z • openArmLiftedPinnedKernel b.side s.halfTime.property
      (s.exteriorEndpoints z q) := by
  have hHeat : Measurable (Function.uncurry (fun (z : s.ExposedArray) (_ : OpenArmPinnedSample) ↦
      s.exteriorHeat q z)) := (s.measurable_exteriorHeat q).comp measurable_fst
  unfold exteriorLiftOne
  rw [Kernel.withDensity_apply _ hHeat, Kernel.comap_apply, withDensity_const]

private instance (q : s.Exterior) : IsFiniteKernel (s.exteriorLiftOne q) := by
  obtain ⟨C, hC, hUpper⟩ := bridgeEndpointKernel_bounded ⟨1, b.side⟩ s.halfTime.property
    (fun _ ↦ le_rfl (a := (1 : ℝ≥0∞)))
  refine ⟨C, hC.lt_top, fun z ↦ ?_⟩
  rw [s.exteriorLiftOne_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact hUpper (s.exteriorEndpoints z q)

/-- Keep the actual exterior lifts in addition to the exposed vertices. -/
def exteriorLiftKernel [Fintype s.Exterior] : Kernel s.ExposedArray s.ExteriorLiftArray :=
  openArmFiniteProductKernel s.exteriorLiftOne

instance [Fintype s.Exterior] : IsFiniteKernel s.exteriorLiftKernel := by
  unfold exteriorLiftKernel
  infer_instance

def liftedExteriorMeasure [Fintype s.Exposed] [Fintype s.Exterior] : Measure s.LiftedExterior :=
  s.exposedVolume ⊗ₘ s.exteriorLiftKernel

instance [Fintype s.Exposed] [Fintype s.Exterior] : IsFiniteMeasure s.liftedExteriorMeasure := by
  unfold liftedExteriorMeasure
  infer_instance

/-- Each exterior lift retains the original two physical cut pins. -/
def ExteriorLiftFits (q : s.Exterior) (p : s.LiftedExterior) : Prop :=
  localTorusPositionProject b.side (p.2 q).1 = (s.exteriorEndpoints p.1 q).1 0 ∧
    localTorusPositionProject b.side (p.2 q).2.1 = (s.exteriorEndpoints p.1 q).2 0

theorem measurableSet_exteriorLiftFits (q : s.Exterior) :
    MeasurableSet {p | s.ExteriorLiftFits q p} := by
  have hLift := (measurable_pi_apply q).comp (measurable_snd : Measurable (Prod.snd : s.LiftedExterior → _))
  have hEnds := (s.measurable_exteriorEndpoints q).comp (measurable_fst : Measurable (Prod.fst : s.LiftedExterior → _))
  have hProject := (continuous_localTorusPositionProject b.side).measurable
  exact (measurableSet_eq_fun (hProject.comp hLift.fst) ((measurable_pi_apply 0).comp hEnds.fst)).inter
    (measurableSet_eq_fun (hProject.comp hLift.snd.fst) ((measurable_pi_apply 0).comp hEnds.snd))

theorem liftedExteriorMeasure_fits_ae [Fintype s.Exposed] [Fintype s.Exterior] :
    ∀ᵐ p ∂s.liftedExteriorMeasure, ∀ q, s.ExteriorLiftFits q p := by
  apply Measure.ae_compProd_of_ae_ae
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter s.measurableSet_exteriorLiftFits
  · filter_upwards with z
    rw [ae_all_iff]
    intro q
    change ∀ᵐ p ∂Measure.pi (fun i ↦ s.exteriorLiftOne i z), s.ExteriorLiftFits q (z, p)
    have hFit : ∀ᵐ p ∂s.exteriorLiftOne q z,
        localTorusPositionProject b.side p.1 = (s.exteriorEndpoints z q).1 0 ∧
          localTorusPositionProject b.side p.2.1 = (s.exteriorEndpoints z q).2 0 := by
      rw [s.exteriorLiftOne_apply]
      exact Measure.ae_smul_measure
        (openArmLiftedPinnedKernel_pins_ae b.side s.halfTime.property (s.exteriorEndpoints z q))
        (s.exteriorHeat q z)
    exact (Measure.quasiMeasurePreserving_eval (fun i ↦ s.exteriorLiftOne i z) q).ae hFit

def projectExteriorArray (p : s.ExteriorLiftArray) : s.ExteriorArray :=
  fun q ↦ openArmPinnedSamplePath b.side s.halfTime.val (p q)

theorem measurable_projectExteriorArray : Measurable s.projectExteriorArray :=
  measurable_pi_iff.mpr fun q ↦ (measurable_openArmPinnedSamplePath b.side s.halfTime.val).comp
    (measurable_pi_apply q)

private theorem map_exteriorLiftKernel [Fintype s.Exterior] (z : s.ExposedArray) :
    (s.exteriorLiftKernel z).map s.projectExteriorArray = s.exteriorMeasure z := by
  let φ := openArmPinnedSamplePath b.side s.halfTime.val
  have hφ : Measurable φ := measurable_openArmPinnedSamplePath b.side s.halfTime.val
  change (Measure.pi (fun q ↦ s.exteriorLiftOne q z)).map (fun p q ↦ φ (p q)) = _
  rw [Measure.pi_map_pi (fun _ ↦ hφ.aemeasurable)]
  apply congrArg Measure.pi
  funext q
  rw [s.exteriorLiftOne_apply, Measure.map_smul _ hφ.aemeasurable]
  change s.exteriorHeat q z • (openArmLiftedPinnedKernel b.side s.halfTime.property
    (s.exteriorEndpoints z q)).map (openArmPinnedSamplePath b.side s.halfTime.val) = _
  rw [map_openArmLiftedPinnedKernel_path b.side s.halfTime.property]
  rfl

def projectLiftedExterior (p : s.LiftedExterior) : s.FreezeExterior :=
  (p.1, s.projectExteriorArray p.2)

theorem measurable_projectLiftedExterior : Measurable s.projectLiftedExterior :=
  measurable_fst.prodMk (s.measurable_projectExteriorArray.comp measurable_snd)

theorem measurePreserving_projectLiftedExterior [Fintype s.Exposed] [Fintype s.Exterior] :
    MeasurePreserving s.projectLiftedExterior s.liftedExteriorMeasure s.freezeExteriorMeasure := by
  have hMap : s.exteriorLiftKernel.map s.projectExteriorArray = s.freezeExteriorKernel := by
    ext z : 1
    rw [Kernel.map_apply _ s.measurable_projectExteriorArray, s.map_exteriorLiftKernel,
      s.freezeExteriorKernel_apply]
  refine ⟨s.measurable_projectLiftedExterior, ?_⟩
  change (s.exposedVolume ⊗ₘ s.exteriorLiftKernel).map (Prod.map id s.projectExteriorArray) = s.freezeExteriorMeasure
  rw [← Measure.compProd_map s.measurable_projectExteriorArray, hMap]
  rfl

def liftedFreezeArmKernel (j : s.Active × Fin 2) : Kernel s.LiftedExterior s.FreezeArm :=
  (s.freezeArmKernel j).comap s.projectLiftedExterior s.measurable_projectLiftedExterior

instance (j : s.Active × Fin 2) : IsMarkovKernel (s.liftedFreezeArmKernel j) := by
  unfold liftedFreezeArmKernel
  infer_instance

def projectLiftedFreezeSample (p : s.LiftedFreezeSample) : s.FreezeSample :=
  (s.projectLiftedExterior p.1, p.2)

theorem measurable_projectLiftedFreezeSample : Measurable s.projectLiftedFreezeSample :=
  (s.measurable_projectLiftedExterior.comp measurable_fst).prodMk measurable_snd

private theorem liftedFreezeArmProduct_apply (z : s.LiftedExterior) :
    openArmProductKernel s.liftedFreezeArmKernel z = openArmProductKernel s.freezeArmKernel
      (s.projectLiftedExterior z) := by
  apply congrArg Measure.pi
  funext j
  exact Kernel.comap_apply _ _ _

set_option synthInstance.maxHeartbeats 120000 in
/-- Projection from the fully lifted exterior and arm reference law retains
the exact physical torus sample. -/
theorem measurePreserving_projectLiftedFreezeSample [Fintype s.Exposed] [Fintype s.Exterior] :
    MeasurePreserving s.projectLiftedFreezeSample
      (s.liftedExteriorMeasure ⊗ₘ openArmProductKernel s.liftedFreezeArmKernel)
      (s.freezeExteriorMeasure ⊗ₘ openArmProductKernel s.freezeArmKernel) := by
  refine ⟨s.measurable_projectLiftedFreezeSample, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  have hF := hf.comp s.measurable_projectLiftedFreezeSample
  rw [lintegral_map hf s.measurable_projectLiftedFreezeSample]
  change (∫⁻ p, (f ∘ s.projectLiftedFreezeSample) p ∂s.liftedExteriorMeasure ⊗ₘ
    openArmProductKernel s.liftedFreezeArmKernel) = _
  rw [Measure.lintegral_compProd hF, Measure.lintegral_compProd hf]
  rw [← s.measurePreserving_projectLiftedExterior.map_eq]
  rw [lintegral_map (hf.lintegral_kernel_prod_right' (κ := openArmProductKernel s.freezeArmKernel))
    s.measurable_projectLiftedExterior]
  exact lintegral_congr fun z ↦ by rw [s.liftedFreezeArmProduct_apply]; rfl

def liftedFreezeWeight (v : Interaction) : s.LiftedFreezeSample → ℝ≥0∞ :=
  s.freezeWeight v ∘ s.projectLiftedFreezeSample

theorem measurable_liftedFreezeWeight (v : Interaction) : Measurable (s.liftedFreezeWeight v) :=
  (s.measurable_freezeWeight v).comp s.measurable_projectLiftedFreezeSample

/-- The physical canonical reconstruction also holds when every exterior
lift is kept as part of the frozen bath record. -/
theorem map_fixedTwoCutLoopMeasure_eq_fullyLiftedFreeze [Fintype s.Exposed] [Fintype s.Exterior]
    (v : Interaction) :
    (fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second).map
      (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second) =
      ((s.liftedExteriorMeasure ⊗ₘ openArmProductKernel s.liftedFreezeArmKernel).withDensity
        (s.liftedFreezeWeight v)).map ((s.reconstruct ∘ s.projectFreezeSample) ∘ s.projectLiftedFreezeSample) := by
  rw [s.map_fixedTwoCutLoopMeasure_eq_liftedFreeze v,
    ← Measure.map_map (s.measurable_reconstruct.comp s.measurable_projectFreezeSample)
      s.measurable_projectLiftedFreezeSample, liftedFreezeWeight,
    map_withDensity_comp_of_preserving s.measurePreserving_projectLiftedFreezeSample (s.measurable_freezeWeight v)]

end
end BoseEinstein.OpenArmWholePeriodStitch
