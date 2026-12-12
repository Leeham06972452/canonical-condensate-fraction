import BoseEinstein.OpenArmWholePeriodOpenRootVertices
import BoseEinstein.OpenArmWholePeriodIndependentPins
import BoseEinstein.MarkedSegmentWholePeriodRootEligibility
import BoseEinstein.OpenArmWholePeriodLiftedMeasure

/-! Whole-arm stitching of an eligible open root with two independent mark pins. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

abbrev OpenRootStitchedSample (root : s.Active) :=
  s.OpenRootExposedArray root × (s.ExteriorArray × s.ArmArray)

/-- A chronological incoming arm ends at `y`; the outgoing arm starts at
`x`. All other exposed coordinates and all pins at the outer anchors
retain the same value. -/
def openRootArmPins (root : s.Active) (x y : Torus b.side) (z : s.OpenRootExposedArray root)
    (a : s.Arm) : LabelledEndpoints ⟨1, b.side⟩ :=
  s.armEndpoints ((s.splitRootExposed root).symm ((if a.2 then y else x), z)) a

theorem measurable_openRootArmPins (root : s.Active) (x y : Torus b.side) (a : s.Arm) :
    Measurable (fun z ↦ s.openRootArmPins root x y z a) :=
  (s.measurable_armEndpoints a).comp ((s.splitRootExposed root).symm.measurable.comp measurable_prodMk_left)

private def openRootExteriorKernel [Fintype s.Exterior] (root : s.Active) (x : Torus b.side) :
    Kernel (s.OpenRootExposedArray root) s.ExteriorArray :=
  s.freezeExteriorKernel.comap
    (fun z ↦ (s.splitRootExposed root).symm (x, z)) ((s.splitRootExposed root).symm.measurable.comp measurable_prodMk_left)

private instance [Fintype s.Exterior] (root : s.Active) (x : Torus b.side) :
    IsFiniteKernel (s.openRootExteriorKernel root x) := by
  unfold openRootExteriorKernel
  infer_instance

private def openRootArmKernel (root : s.Active) (x y : Torus b.side) (a : s.Arm) :
    Kernel (s.OpenRootExposedArray root) (ConfigurationPath 1 b.side) :=
  (freePinnedPathKernel ⟨1, b.side⟩ s.armDuration.val).comap
    (fun z ↦ s.openRootArmPins root x y z a) (s.measurable_openRootArmPins root x y a)

private instance (root : s.Active) (x y : Torus b.side) (a : s.Arm) :
    IsMarkovKernel (s.openRootArmKernel root x y a) := by
  let _ := freePinnedPathKernel_isMarkov ⟨1, b.side⟩ s.armDuration.property
  unfold openRootArmKernel
  infer_instance

def openRootStitchedKernel [Fintype s.Exterior] (root : s.Active) (x y : Torus b.side) :
    Kernel (s.OpenRootExposedArray root) (s.ExteriorArray × s.ArmArray) :=
  (s.openRootExteriorKernel root x).prod (openArmFiniteProductKernel (s.openRootArmKernel root x y))

instance [Fintype s.Exterior] (root : s.Active) (x y : Torus b.side) :
    IsFiniteKernel (s.openRootStitchedKernel root x y) := by
  unfold openRootStitchedKernel
  infer_instance

theorem openRootStitchedKernel_apply [Fintype s.Exterior] (root : s.Active) (x y : Torus b.side)
    (z : s.OpenRootExposedArray root) : s.openRootStitchedKernel root x y z =
      (s.exteriorMeasure ((s.splitRootExposed root).symm (x, z))).prod
        (Measure.pi (fun a ↦ freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.openRootArmPins root x y z a))) := by
  rw [openRootStitchedKernel, Kernel.prod_apply, openRootExteriorKernel, Kernel.comap_apply, s.freezeExteriorKernel_apply]
  rfl

def openRootStitchedHeat (root : s.Active) (x y : Torus b.side) (z : s.OpenRootExposedArray root) : ℝ≥0∞ :=
  ∏ a, bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1) (s.openRootArmPins root x y z a)

theorem measurable_openRootStitchedHeat (root : s.Active) (x y : Torus b.side) :
    Measurable (s.openRootStitchedHeat root x y) :=
  Finset.measurable_prod _ fun a _ ↦ (measurable_bridgeEndpointKernel _ _ measurable_const).comp
    (s.measurable_openRootArmPins root x y a)

/-- The original open path data recovered after cutting the total arms. -/
def reconstructOpenRoot (root : s.Active) (p : s.OpenRootStitchedSample root) :
    s.OpenRootVertexData root × WholePeriodPathArray b :=
  (s.openRootVertexUnsplit root ((fun a ↦ (s.cutArm (p.2.2 a)).1), p.1),
    s.pathRecords.symm ((fun a ↦ (s.cutArm (p.2.2 a)).2), p.2.1))

theorem measurable_reconstructOpenRoot (root : s.Active) : Measurable (s.reconstructOpenRoot root) := by
  have hCut (a : s.Arm) : Measurable (fun p : s.OpenRootStitchedSample root ↦ s.cutArm (p.2.2 a)) :=
    s.measurable_cutArm.comp ((measurable_pi_apply a).comp measurable_snd.snd)
  have hJoint := measurable_pi_iff.mpr (fun a ↦ (hCut a).fst)
  have hPiece := measurable_pi_iff.mpr (fun a ↦ (hCut a).snd)
  exact ((s.measurable_openRootVertexUnsplit root).comp (hJoint.prodMk measurable_fst)).prodMk
    (s.pathRecords.symm.measurable.comp (hPiece.prodMk measurable_snd.fst))

def openRootStitchedWeight (root : s.Active) (v : Interaction) (x y : Torus b.side)
    (p : s.OpenRootStitchedSample root) : ℝ≥0∞ :=
  s.openRootStitchedHeat root x y p.1 * wholePeriodChronologicalInteraction b v s.halfTime.val (s.reconstructOpenRoot root p).2

theorem measurable_openRootStitchedWeight (root : s.Active) (v : Interaction) (x y : Torus b.side) :
    Measurable (s.openRootStitchedWeight root v x y) :=
  ((s.measurable_openRootStitchedHeat root x y).comp measurable_fst).mul
    ((measurable_wholePeriodChronologicalInteraction _ _ _).comp (s.measurable_reconstructOpenRoot root).snd)

/-- Exact whole-arm prior for a fixed split eligible root. The reference
has one common exterior and independent normalized arms. -/
def openRootStitchedLaw [Fintype s.Exposed] [Fintype s.Exterior]
    (root : s.Active) (v : Interaction) (x y : Torus b.side) : Measure (s.OpenRootStitchedSample root) :=
  ((s.rootRemovedExposedVolume root) ⊗ₘ s.openRootStitchedKernel root x y).withDensity
    (s.openRootStitchedWeight root v x y)

/-- Moving the actual split pinned slot array into stitch records exposes
the product of the arms' internal pinned pieces and the original bath. -/
theorem map_openRootSlotKernel_pathRecords [Fintype s.Exterior] (root : s.Active) (x y : Torus b.side)
    (data : s.OpenRootVertexData root) :
    let j := (s.openRootVertexRecords root data).1
    let z := (s.openRootVertexRecords root data).2
    let Piece := fun a ↦ openArmFinPieceKernel ⟨1, b.side⟩ s.halfTime s.lengths (s.openRootArmPins root x y z a)
    (wholePeriodOpenRootSlotKernel b s.halfTime (s.RootName root) s.first s.second x y data).map
      s.pathRecords = (Measure.pi (fun a ↦ Piece a (j a))).prod (s.exteriorMeasure ((s.splitRootExposed root).symm (x, z))) := by
  intro j z Piece
  let name := s.RootName root
  have hRoot : s.first.symm name ∈ s.active := by
    change s.first.symm (s.first root.val) ∈ s.active
    rw [Equiv.symm_apply_apply]
    exact root.property
  let μ (q : Bool × Fin b.particles) := wholePeriodElementaryPinnedMeasure ⟨1, b.side⟩ s.halfTime
    (wholePeriodOpenRootSlotEndpoints b name s.first s.second x y data q)
  let _ (q : Bool × Fin b.particles) : IsFiniteMeasure (μ q) :=
    wholePeriodElementaryPinnedMeasure_isFinite ⟨1, b.side⟩ s.halfTime _
  change (Measure.pi μ).map s.pathRecords = _
  rw [(s.measurePreserving_pathRecords μ).map_eq]
  congr 1
  · apply congrArg Measure.pi
    funext a
    rw [show Piece a = _ from rfl, openArmFinPieceKernel_apply]
    apply congrArg Measure.pi
    funext i
    have hDuration : openArmPieceDuration s.halfTime s.lengths i = s.halfTime :=
      openArmPieceDuration_replicate s.halfTime (MarkedSegment.halfPieces k - 1) i
    rw [openArmFlatPieceMeasureAt_eq_vertices, (openArmJointCoordinates ⟨1, b.side⟩ s.lengths.length).apply_symm_apply,
      hDuration]
    unfold μ
    rw [s.openRootSlotEndpoints_stitched_arm name hRoot x y x data a i]
    dsimp only [name]
    rw [s.vertexRecords_openRootInsert root data, s.vertexRecords_openRootInsert root data]
    rfl
  · unfold exteriorMeasure
    apply congrArg Measure.pi
    funext q
    unfold μ
    rw [s.openRootSlotEndpoints_stitched_exterior name hRoot x y x data q]
    dsimp only [name]
    rw [s.vertexRecords_openRootInsert root data]

/-- The exact whole-period open law is the reconstructed stitched law.
The root has two prescribed pins, while the bath variables and strict
arm joints have their original common references. -/
theorem map_openRootStitchedLaw_reconstruct [Fintype s.Exposed] [Fintype s.Exterior]
    (root : s.Active) (v : Interaction) (x y : Torus b.side) :
    (s.openRootStitchedLaw root v x y).map (s.reconstructOpenRoot root) =
      wholePeriodOpenRootChronologicalLaw b v s.halfTime (s.RootName root) s.first s.second x y := by
  refine Measure.ext_of_lintegral _ (fun f hf ↦ ?_)
  rw [lintegral_map hf (s.measurable_reconstructOpenRoot root)]
  symm
  let ν := (volume : Measure (Configuration b)).prod (volume : Measure (BathConfiguration b (s.RootName root)))
  let K := wholePeriodOpenRootSlotKernel b s.halfTime (s.RootName root) s.first s.second x y
  let W := wholePeriodChronologicalInteraction b v s.halfTime.val
  let F (p : s.OpenRootVertexData root × WholePeriodPathArray b) := W p.2 * f p
  have hF : Measurable F := ((measurable_wholePeriodChronologicalInteraction _ _ _).comp measurable_snd).mul hf
  let G (d : s.OpenRootVertexData root) := ∫⁻ a, F (d, a) ∂K d
  have hG : Measurable G := hF.lintegral_kernel_prod_right'
  let L : s.JointArray × s.OpenRootExposedArray root → ℝ≥0∞ := G ∘ s.openRootVertexUnsplit root
  have hL : Measurable L := hG.comp (s.measurable_openRootVertexUnsplit root)
  let H (z : s.OpenRootExposedArray root) (p : s.JointArray × (s.PieceArray × s.ExteriorArray)) :=
    F (s.openRootVertexUnsplit root (p.1, z), s.pathRecords.symm p.2)
  have hH (z : s.OpenRootExposedArray root) : Measurable (H z) :=
    hF.comp (((s.measurable_openRootVertexUnsplit root).comp (measurable_fst.prodMk measurable_const)).prodMk
      (s.pathRecords.symm.measurable.comp measurable_snd))
  let Piece (z : s.OpenRootExposedArray root) (a : s.Arm) :=
    openArmFinPieceKernel ⟨1, b.side⟩ s.halfTime s.lengths (s.openRootArmPins root x y z a)
  let Exterior (z : s.OpenRootExposedArray root) := s.exteriorMeasure ((s.splitRootExposed root).symm (x, z))
  let Arms (z : s.OpenRootExposedArray root) := Measure.pi (fun a ↦
    freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val (s.openRootArmPins root x y z a))
  have hInner (j : s.JointArray) (z : s.OpenRootExposedArray root) : L (j, z) =
      ∫⁻ p, H z (j, p) ∂(Measure.pi (fun a ↦ Piece z a (j a))).prod (Exterior z) := by
    let data := s.openRootVertexUnsplit root (j, z)
    have hr := s.openRootVertexRecords_unsplit root (j, z)
    have hP := s.map_openRootSlotKernel_pathRecords root x y data
    dsimp only at hP
    change s.openRootVertexRecords root data = (j, z) at hr
    rw [hr] at hP
    rw [← hP]
    change L (j, z) = ∫⁻ p, (H z ∘ Prod.mk j) p ∂(K data).map s.pathRecords
    rw [lintegral_map ((hH z).comp measurable_prodMk_left) s.pathRecords.measurable]
    apply lintegral_congr
    intro a
    change F (data, a) = F (data, s.pathRecords.symm (s.pathRecords a))
    rw [s.pathRecords.symm_apply_apply]
  let readout := s.reconstructOpenRoot root
  have hReadout : Measurable readout := s.measurable_reconstructOpenRoot root
  let prior := (s.rootRemovedExposedVolume root) ⊗ₘ s.openRootStitchedKernel root x y
  let weight := s.openRootStitchedWeight root v x y
  have hWeight : Measurable weight := s.measurable_openRootStitchedWeight root v x y
  calc
    _ = ∫⁻ d, G d ∂ν := by
      change (∫⁻ p, f p ∂(ν ⊗ₘ K).withDensity (W ∘ Prod.snd)) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ ((measurable_wholePeriodChronologicalInteraction _ _ _).comp
        measurable_snd) hf]
      exact Measure.lintegral_compProd hF
    _ = ∫⁻ p, L p ∂s.jointVolume.prod (s.rootRemovedExposedVolume root) := by
      refine (lintegral_congr fun d ↦ ?_).trans ((s.measurePreserving_openRootVertexRecords root).lintegral_comp hL)
      change G d = G (s.openRootVertexUnsplit root (s.openRootVertexRecords root d))
      rw [s.openRootVertexUnsplit_records]
    _ = ∫⁻ z, ∫⁻ j, L (j, z) ∂s.jointVolume ∂s.rootRemovedExposedVolume root := lintegral_prod_symm' L hL
    _ = ∫⁻ z, ∫⁻ ξ, s.openRootStitchedHeat root x y z *
        ∫⁻ ω, F (readout (z, ξ, ω)) ∂Arms z ∂Exterior z ∂s.rootRemovedExposedVolume root := by
      apply lintegral_congr
      intro z
      simp_rw [hInner]
      exact s.lintegral_independentWholeArmPins (s.openRootArmPins root x y z) (Exterior z) (hH z)
    _ = ∫⁻ p, f (readout p) ∂s.openRootStitchedLaw root v x y := by
      change _ = ∫⁻ p, (f ∘ readout) p ∂prior.withDensity weight
      rw [lintegral_withDensity_eq_lintegral_mul _ hWeight (hf.comp hReadout),
        Measure.lintegral_compProd (hWeight.mul (hf.comp hReadout))]
      apply lintegral_congr
      intro z
      rw [s.openRootStitchedKernel_apply root x y z]
      have hP : Measurable (fun p : s.ExteriorArray × s.ArmArray ↦ weight (z, p) * f (readout (z, p))) :=
        (hWeight.mul (hf.comp hReadout)).comp measurable_prodMk_left
      let _ : IsProbabilityMeasure (Arms z) := by
        let _ (a : s.Arm) := isProbabilityMeasure_freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.property
          (s.openRootArmPins root x y z a)
        unfold Arms
        infer_instance
      change _ = ∫⁻ p, weight (z, p) * f (readout (z, p)) ∂(Exterior z).prod (Arms z)
      rw [lintegral_prod _ hP.aemeasurable]
      apply lintegral_congr
      intro ξ
      have hSect : Measurable (fun ω : s.ArmArray ↦ F (readout (z, ξ, ω))) :=
        (hF.comp hReadout).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [← lintegral_const_mul _ hSect]
      exact lintegral_congr (fun ω ↦ (mul_assoc _ _ _).symm)

/-- The whole-arm open prior retains the exact fixed-root scalar used by
the canonical open-cycle normalization. -/
theorem openRootStitchedLaw_univ [Fintype s.Exposed] [Fintype s.Exterior]
    (root : s.Active) (v : Interaction) (x y : Torus b.side) :
    s.openRootStitchedLaw root v x y Set.univ =
      openRootDensityTwoCuts b v s.halfTime.val (s.RootName root) s.first s.second x y := by
  rw [← wholePeriodOpenRootChronologicalLaw_univ _ _ _ _ _ _ _ _,
    ← s.map_openRootStitchedLaw_reconstruct root v x y,
    Measure.map_apply (s.measurable_reconstructOpenRoot root) MeasurableSet.univ, Set.preimage_univ]

end
end BoseEinstein.OpenArmWholePeriodStitch
