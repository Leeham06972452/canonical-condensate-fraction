import BoseEinstein.OpenArmWholePeriodStitchFibres

/-! # The canonical whole-period law in exposed and full-arm coordinates -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory MarkedSegment OAI.HardSphere
open scoped ENNReal BigOperators

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private def elementaryKernel (B : Box) (d : {t : ℝ // 0 < t}) :
    Kernel (LabelledEndpoints B) (ConfigurationPath B.particles B.side) where
  toFun := wholePeriodElementaryPinnedMeasure B d
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro u hu
    simp only [wholePeriodElementaryPinnedMeasure, Measure.smul_apply, smul_eq_mul]
    exact (measurable_bridgeEndpointKernel B d.val measurable_const).mul
      ((freePinnedPathKernel B d.val).measurable_coe hu)

private instance elementaryKernel_isFinite (B : Box) (d : {t : ℝ // 0 < t}) : IsFiniteKernel (elementaryKernel B d) := by
  obtain ⟨C, hC, h⟩ := bridgeEndpointKernel_bounded B d.property (fun _ ↦ le_rfl (a := (1 : ℝ≥0∞)))
  refine ⟨C, hC.lt_top, fun e ↦ ?_⟩
  have := isProbabilityMeasure_freePinnedPathLaw B d.property e
  change wholePeriodElementaryPinnedMeasure B d e Set.univ ≤ C
  rw [wholePeriodElementaryPinnedMeasure, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact h e

private theorem measurable_slotEndpoints (q : Bool × Fin b.particles) :
    Measurable (fun e ↦ wholePeriodSlotEndpoints b s.first s.second e q) := by
  have hv (p : Bool × Fin b.particles) : Measurable (fun e ↦ wholePeriodVertexPosition b s.first e p) := by
    simp only [← wholePeriodVertexEquiv_apply]
    exact (measurable_pi_apply p).comp (wholePeriodVertexEquiv b s.first).measurable
  exact (measurable_pi_iff.mpr fun _ ↦ hv (originalWholePeriodEdge s.closure q).1).prodMk
    (measurable_pi_iff.mpr fun _ ↦ hv (originalWholePeriodEdge s.closure q).2)

private def slotKernel (q : Bool × Fin b.particles) :
    Kernel (LabelledEndpoints b) (ConfigurationPath 1 b.side) :=
  (elementaryKernel ⟨1, b.side⟩ s.halfTime).comap
    (fun e ↦ wholePeriodSlotEndpoints b s.first s.second e q) (s.measurable_slotEndpoints q)

private instance (q : Bool × Fin b.particles) : IsFiniteKernel (s.slotKernel q) := by
  let := elementaryKernel_isFinite ⟨1, b.side⟩ s.halfTime
  exact Kernel.IsFiniteKernel.comap (elementaryKernel ⟨1, b.side⟩ s.halfTime) (s.measurable_slotEndpoints q)

private def slotProductKernel : Kernel (LabelledEndpoints b) (WholePeriodPathArray b) :=
  openArmFiniteProductKernel s.slotKernel

private instance : IsFiniteKernel s.slotProductKernel := by
  unfold slotProductKernel
  infer_instance

private theorem slotProductKernel_apply (e : LabelledEndpoints b) :
    s.slotProductKernel e = Measure.pi (s.slotMeasure e) := rfl

def jointVolume : Measure s.JointArray :=
  Measure.pi (fun _ : s.Arm ↦ Measure.pi fun _ : Fin s.lengths.length ↦
    (volume : Measure (Configuration ⟨1, b.side⟩)))

instance : IsFiniteMeasure s.jointVolume := by
  unfold jointVolume
  infer_instance

def exposedVolume [Fintype s.Exposed] : Measure s.ExposedArray :=
  Measure.pi (fun _ ↦ (volume : Measure (Torus b.side)))

instance [Fintype s.Exposed] : IsFiniteMeasure s.exposedVolume := by
  unfold exposedVolume
  infer_instance

private def weighedTest (v : Interaction) (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (p : LabelledEndpoints b × WholePeriodPathArray b) : ℝ≥0∞ :=
  wholePeriodChronologicalInteraction b v s.halfTime.val p.2 * f p

private theorem measurable_weighedTest (v : Interaction)
    {f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞} (hf : Measurable f) :
    Measurable (s.weighedTest v f) :=
  ((measurable_wholePeriodChronologicalInteraction b v s.halfTime.val).comp measurable_snd).mul hf

/-- Interaction and observable in coordinates of exposed vertices,
internal arm joints and physical paths. -/
def stitchedTest (v : Interaction) (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (z : s.ExposedArray) (y : s.JointArray) (p : s.PieceArray × s.ExteriorArray) : ℝ≥0∞ :=
  s.weighedTest v f (s.vertexRecords.symm (y, z), s.pathRecords.symm p)

theorem measurable_stitchedTest_sections (v : Interaction)
    {f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞} (hf : Measurable f) (z : s.ExposedArray) :
    Measurable (fun p : s.JointArray × (s.PieceArray × s.ExteriorArray) ↦ s.stitchedTest v f z p.1 p.2) :=
  (s.measurable_weighedTest v hf).comp
    ((s.vertexRecords.symm.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk
      (s.pathRecords.symm.measurable.comp measurable_snd))

theorem lintegral_fixedTwoCutLoopMeasure_stitchPieces [Fintype s.Exposed] [Fintype s.Exterior]
    (v : Interaction) {f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second p)
        ∂fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second) =
      ∫⁻ z, ∫⁻ y, ∫⁻ p, s.stitchedTest v f z y p
        ∂(Measure.pi (fun a ↦ s.armPieceKernel z a (y a))).prod (s.exteriorMeasure z)
        ∂s.jointVolume ∂s.exposedVolume := by
  let F := s.weighedTest v f
  have hF : Measurable F := s.measurable_weighedTest v hf
  let G (e : LabelledEndpoints b) := ∫⁻ a, F (e, a) ∂s.slotProductKernel e
  have hG : Measurable G := hF.lintegral_kernel_prod_right'
  let L (q : s.JointArray × s.ExposedArray) := G (s.vertexRecords.symm q)
  have hL : Measurable L := hG.comp s.vertexRecords.symm.measurable
  have hVol : MeasurePreserving s.vertexRecords (EndpointVolume b) (s.jointVolume.prod s.exposedVolume) :=
    s.measurePreserving_vertexRecords
  let R (z : s.ExposedArray) (y : s.JointArray) := ∫⁻ p, s.stitchedTest v f z y p
    ∂(Measure.pi (fun a ↦ s.armPieceKernel z a (y a))).prod (s.exteriorMeasure z)
  have hLR (z : s.ExposedArray) (y : s.JointArray) : L (y, z) = R z y := by
    let e := s.vertexRecords.symm (y, z)
    let Q (p : s.PieceArray × s.ExteriorArray) : LabelledEndpoints b × WholePeriodPathArray b :=
      (e, s.pathRecords.symm p)
    let T := F ∘ Q
    have hQ : Measurable Q := measurable_const.prodMk s.pathRecords.symm.measurable
    have hT : Measurable T := hF.comp hQ
    have hTF (a : WholePeriodPathArray b) : F (e, a) = T (s.pathRecords a) := by
      change F (e, a) = F (e, s.pathRecords.symm (s.pathRecords a))
      rw [s.pathRecords.symm_apply_apply]
    calc
      L (y, z) = ∫⁻ a, T (s.pathRecords a) ∂Measure.pi (s.slotMeasure e) :=
        lintegral_congr hTF
      _ = ∫⁻ p, T p ∂(Measure.pi (s.slotMeasure e)).map s.pathRecords :=
        (lintegral_map hT s.pathRecords.measurable).symm
      _ = R z y := congrArg (fun ν ↦ ∫⁻ p, T p ∂ν) (s.map_slotMeasure_pathRecords y z)
  have hCanonical :
      (∫⁻ p, f (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second p)
        ∂fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second) = ∫⁻ e, G e ∂EndpointVolume b :=
    lintegral_fixedTwoCutLoopMeasure_chronologicalPaths b v s.halfTime s.first s.second hf
  exact hCanonical.trans ((hVol.symm.lintegral_comp hG).symm.trans
    ((lintegral_prod_symm' L hL).trans
      (lintegral_congr (μ := s.exposedVolume) fun z ↦ lintegral_congr (μ := s.jointVolume) (hLR z))))

def armDuration := openArmChainDuration s.halfTime s.lengths

theorem armDuration_val : s.armDuration.val = (halfPieces k : ℝ) * s.halfTime.val := by
  have h : (halfPieces k - 1 : ℕ) + 1 = halfPieces k := by
    unfold halfPieces
    omega
  unfold armDuration lengths
  rw [openArmChainDuration_replicate]
  simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ ↦ (n : ℝ) * s.halfTime.val) h

def armHeat (z : s.ExposedArray) : ℝ≥0∞ :=
  ∏ a, bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1) (s.armEndpoints z a)

abbrev ArmArray := s.Arm → ConfigurationPath 1 b.side

def armPrior (z : s.ExposedArray) : Measure s.ArmArray :=
  Measure.pi (fun a ↦ freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.armEndpoints z a))

instance (z : s.ExposedArray) : IsProbabilityMeasure (s.armPrior z) := by
  have (a : s.Arm) : IsProbabilityMeasure (freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.armEndpoints z a)) :=
    isProbabilityMeasure_freePinnedPathLaw _ s.armDuration.property _
  unfold armPrior
  infer_instance

/-- Numbered cut of one sampled full chronological arm. -/
def cutArm (ω : ConfigurationPath 1 b.side) :
    OpenArmFinJoints ⟨1, b.side⟩ s.lengths.length × OpenArmFinPieces ⟨1, b.side⟩ s.lengths.length :=
  openArmNumberedChain ⟨1, b.side⟩ s.lengths.length (openArmChainCut ⟨1, b.side⟩ s.halfTime s.lengths ω)

theorem measurable_cutArm : Measurable s.cutArm :=
  (measurable_openArmNumberedChain _ _).comp (measurable_openArmChainCut _ _ _)

/-- The canonical weight and observable evaluated after reconstruction
from the sampled full arms and the unchanged exterior paths. -/
def fullArmTest (v : Interaction) (f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞)
    (z : s.ExposedArray) (ω : s.ArmArray) (ξ : s.ExteriorArray) : ℝ≥0∞ :=
  s.stitchedTest v f z (fun a ↦ (s.cutArm (ω a)).1) (fun a ↦ (s.cutArm (ω a)).2, ξ)

private theorem lintegral_exterior_first {Y X E : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace E] (μ : Measure Y) (ν : Measure E) [SFinite μ] [SFinite ν]
    (κ : Kernel Y X) [IsFiniteKernel κ] {F : Y × (X × E) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, ∫⁻ p, F (y, p) ∂(κ y).prod ν ∂μ) = ∫⁻ ξ, ∫⁻ y, ∫⁻ x, F (y, (x, ξ)) ∂κ y ∂μ ∂ν := by
  let G (p : Y × E) := ∫⁻ x, F (p.1, (x, p.2)) ∂κ p.1
  let κ' : Kernel (Y × E) X := κ.comap Prod.fst measurable_fst
  have : IsFiniteKernel κ' := Kernel.IsFiniteKernel.comap κ measurable_fst
  have hT : Measurable (fun p : (Y × E) × X ↦ (p.1.1, (p.2, p.1.2))) :=
    measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
  have hG : Measurable G := (hF.comp hT).lintegral_kernel_prod_right' (κ := κ')
  calc
    _ = ∫⁻ y, ∫⁻ ξ, G (y, ξ) ∂ν ∂μ := by
      apply lintegral_congr
      intro y
      exact lintegral_prod_symm' _ (hF.comp measurable_prodMk_left)
    _ = _ := lintegral_lintegral_swap hG.aemeasurable

private theorem lintegral_stitchWholeArms [Fintype s.Exterior]
    (v : Interaction) {f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞} (hf : Measurable f) (z : s.ExposedArray) :
    (∫⁻ y, ∫⁻ p, s.stitchedTest v f z y p
      ∂(Measure.pi (fun a ↦ s.armPieceKernel z a (y a))).prod (s.exteriorMeasure z) ∂s.jointVolume) =
      ∫⁻ ξ, s.armHeat z * ∫⁻ ω, s.fullArmTest v f z ω ξ ∂s.armPrior z ∂s.exteriorMeasure z := by
  let κ : Kernel s.JointArray s.PieceArray := openArmIndependentKernels (s.armPieceKernel z)
  have : IsFiniteKernel κ := inferInstanceAs (IsFiniteKernel (openArmIndependentKernels (s.armPieceKernel z)))
  let L (ξ : s.ExteriorArray) := ∫⁻ y, ∫⁻ x, s.stitchedTest v f z y (x, ξ) ∂κ y ∂s.jointVolume
  let R (ξ : s.ExteriorArray) := s.armHeat z * ∫⁻ ω, s.fullArmTest v f z ω ξ ∂s.armPrior z
  have hLR (ξ : s.ExteriorArray) : L ξ = R ξ := by
    let C := s.Arm → OpenArmFinJoints ⟨1, b.side⟩ s.lengths.length × OpenArmFinPieces ⟨1, b.side⟩ s.lengths.length
    let T (c : C) : s.JointArray × (s.PieceArray × s.ExteriorArray) :=
      ((fun a ↦ (c a).1), ((fun a ↦ (c a).2), ξ))
    have hY : Measurable (fun c : C ↦ fun a ↦ (c a).1) :=
      measurable_pi_iff.mpr (fun a ↦ (measurable_pi_apply a).fst)
    have hX : Measurable (fun c : C ↦ fun a ↦ (c a).2) :=
      measurable_pi_iff.mpr (fun a ↦ (measurable_pi_apply a).snd)
    have hT : Measurable T := hY.prodMk (hX.prodMk measurable_const)
    let F (c : C) := s.stitchedTest v f z (T c).1 (T c).2
    have hF : Measurable F := (s.measurable_stitchedTest_sections v hf z).comp hT
    exact lintegral_openArmIndependentNumberedChains ⟨1, b.side⟩ s.halfTime s.lengths (s.armEndpoints z) (f := F) hF
  exact (lintegral_exterior_first s.jointVolume (s.exteriorMeasure z) κ (s.measurable_stitchedTest_sections v hf z)).trans
    (lintegral_congr (μ := s.exteriorMeasure z) (f := L) (g := R) hLR)

/-- For the original fixed two-cut canonical law, draw exposed endpoints
and retain their heat factors. Given those endpoints, the unweighted arms
are independent normalized pinned paths, independent of the exterior
paths. Reconstruction supplies the original canonical interaction and
any measurable observable of the original chronological sample. -/
theorem lintegral_fixedTwoCutLoopMeasure_stitchWholeArms [Fintype s.Exposed] [Fintype s.Exterior]
    (v : Interaction) {f : LabelledEndpoints b × WholePeriodPathArray b → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (fixedTwoCutChronologicalPaths b s.halfTime s.first s.second p)
        ∂fixedTwoCutLoopMeasure b v s.halfTime.val s.first s.second) =
      ∫⁻ z, ∫⁻ ξ, s.armHeat z * ∫⁻ ω, s.fullArmTest v f z ω ξ ∂s.armPrior z
        ∂s.exteriorMeasure z ∂s.exposedVolume :=
  (s.lintegral_fixedTwoCutLoopMeasure_stitchPieces v hf).trans
    (lintegral_congr (s.lintegral_stitchWholeArms v hf))

end
end BoseEinstein.OpenArmWholePeriodStitch
