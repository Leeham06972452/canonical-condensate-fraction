import BoseEinstein.OpenArmWholePeriodOpenRootLiftedLaw

/-! The physical whole-period freezing law with distinct marked root ends. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private openRootExteriorLiftKernel openRootLiftedProductKernel from BoseEinstein.OpenArmWholePeriodOpenRootLiftedLaw
open private dropExteriorLifts from BoseEinstein.OpenArmWholePeriodPhysicalFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private abbrev Bath (root : s.Active) := s.RootRemovedExterior root

private def insertOpenRootExterior (root : s.Active) (x : Torus b.side) (z : s.Bath root) : s.LiftedExterior :=
  (s.splitRootLiftedExterior root).symm (z, x)

private theorem measurable_insertOpenRootExterior (root : s.Active) (x : Torus b.side) :
    Measurable (s.insertOpenRootExterior root x) :=
  (s.splitRootLiftedExterior root).symm.measurable.comp (measurable_id.prodMk measurable_const)

/-- The dynamical bath geometry keeps all exterior and frozen pieces and
uses the original physical clocks on both ends of the open root. -/
def openRootPhysicalFreezeGeometry [Fintype s.Exterior] (root : s.Active) (x : Torus b.side)
    (r u clearance : ℝ) (anchorCap visitorCap : ℕ) (fill : s.FreezeArm) :
    OpenArmLocalVertexFreezeGeometry (s.Bath root) s.Active s.Arm s.PhysicalFreezePiece s.PhysicalFreezeVertex b.side :=
  let G := s.physicalFreezeGeometry r u clearance anchorCap visitorCap fill
  let f := s.insertOpenRootExterior root x
  let hf := s.measurable_insertOpenRootExterior root x
  { sampled :=
      { layout := G.sampled.layout
        vertex := fun p ↦ G.sampled.vertex (f p.1, p.2)
        path := fun p ↦ G.sampled.path (f p.1, p.2)
        pieceClock := G.sampled.pieceClock
        measurable_vertex := fun v ↦ (G.sampled.measurable_vertex v).comp (hf.prodMap measurable_id)
        measurable_path_eval := fun p t ↦ (G.sampled.measurable_path_eval p t).comp (hf.prodMap measurable_id) }
    baseline := G.baseline
    anchor_eq := fun z ↦ G.anchor_eq (f z)
    vertex_eq := fun z ↦ G.vertex_eq (f z)
    path_eq := fun z ↦ G.path_eq (f z) }

/-- The incoming root ends at `y`, the outgoing root starts at `x`, and
every other mark keeps its shared position. -/
def openRootPhysicalFreezeEnds (root : s.Active) (x y : Torus b.side) (z : s.Bath root)
    (i : s.Active) (d : Fin 2) : Torus b.side :=
  if i = root then (if d = 0 then y else x) else s.physicalFreezeEnds (s.insertOpenRootExterior root x z) i d

theorem measurable_openRootPhysicalFreezeEnds (root : s.Active) (x y : Torus b.side) :
    Measurable (s.openRootPhysicalFreezeEnds root x y) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun d ↦ ?_
  unfold openRootPhysicalFreezeEnds
  split
  · exact measurable_const
  · exact (measurable_pi_apply d).comp ((measurable_pi_apply i).comp
      (s.measurable_physicalFreezeEnds.comp (s.measurable_insertOpenRootExterior root x)))

abbrev OpenRootFreezeSample (root : s.Active) := s.Bath root × ((s.Active × Fin 2) → s.FreezeArm)

private def openRootFreezeSampleEquiv (root : s.Active) :
    s.OpenRootLiftedSample root ≃ᵐ s.OpenRootFreezeSample root := MeasurableEquiv.prodAssoc.symm

private def openRootBathReference [Fintype s.Exposed] [Fintype s.Exterior] (root : s.Active) (x : Torus b.side) :
    Measure (s.Bath root) := s.rootRemovedExposedVolume root ⊗ₘ openRootExteriorLiftKernel s root x

private instance [Fintype s.Exposed] [Fintype s.Exterior] (root : s.Active) (x : Torus b.side) :
    IsFiniteMeasure (s.openRootBathReference root x) := by
  unfold openRootBathReference
  infer_instance

def openRootFreezeArmKernel (root : s.Active) (x y : Torus b.side) (j : s.Active × Fin 2) :
    Kernel (s.Bath root) s.FreezeArm := (s.openRootLiftedArmKernel root x y j).comap Prod.fst measurable_fst

instance (root : s.Active) (x y : Torus b.side) (j : s.Active × Fin 2) :
    IsMarkovKernel (s.openRootFreezeArmKernel root x y j) := by
  unfold openRootFreezeArmKernel
  infer_instance

private theorem measurePreserving_openRootFreezeSampleEquiv [Fintype s.Exposed] [Fintype s.Exterior]
    (root : s.Active) (x y : Torus b.side) :
    MeasurePreserving (s.openRootFreezeSampleEquiv root) (s.openRootLiftedReference root x y)
      (s.openRootBathReference root x ⊗ₘ openArmProductKernel (s.openRootFreezeArmKernel root x y)) := by
  refine ⟨(s.openRootFreezeSampleEquiv root).measurable, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  let g := f ∘ s.openRootFreezeSampleEquiv root
  have hg : Measurable g := hf.comp (s.openRootFreezeSampleEquiv root).measurable
  rw [lintegral_map hf (s.openRootFreezeSampleEquiv root).measurable]
  change (∫⁻ p, g p ∂(s.rootRemovedExposedVolume root) ⊗ₘ openRootLiftedProductKernel s root x y) = _
  rw [Measure.lintegral_compProd hg, openRootBathReference, Measure.lintegral_compProd hf,
    Measure.lintegral_compProd hf.lintegral_kernel_prod_right']
  apply lintegral_congr
  intro z
  rw [openRootLiftedProductKernel, Kernel.prod_apply]
  let g₀ (p : s.ExteriorLiftArray × ((s.Active × Fin 2) → s.FreezeArm)) := g (z, p)
  have hg₀ : Measurable g₀ := hg.comp measurable_prodMk_left
  change (∫⁻ p, g₀ p ∂(openRootExteriorLiftKernel s root x z).prod
    (openArmProductKernel (s.openRootLiftedArmKernel root x y) z)) = _
  rw [lintegral_prod _ hg₀.aemeasurable]
  rfl

def openRootFreezeSampleWeight (root : s.Active) (v : Interaction) (x y : Torus b.side) :
    s.OpenRootFreezeSample root → ℝ≥0∞ :=
  s.openRootLiftedWeight root v x y ∘ (s.openRootFreezeSampleEquiv root).symm

theorem measurable_openRootFreezeSampleWeight (root : s.Active) (v : Interaction) (x y : Torus b.side) :
    Measurable (s.openRootFreezeSampleWeight root v x y) :=
  (s.measurable_openRootLiftedWeight root v x y).comp (s.openRootFreezeSampleEquiv root).symm.measurable

def openRootFreezeSampleLaw [Fintype s.Exposed] [Fintype s.Exterior] (root : s.Active) (v : Interaction)
    (x y : Torus b.side) : Measure (s.OpenRootFreezeSample root) :=
  (s.openRootBathReference root x ⊗ₘ openArmProductKernel (s.openRootFreezeArmKernel root x y)).withDensity
    (s.openRootFreezeSampleWeight root v x y)

theorem map_openRootLiftedLaw_freezeSample [Fintype s.Exposed] [Fintype s.Exterior] (root : s.Active) (v : Interaction)
    (x y : Torus b.side) : (s.openRootLiftedLaw root v x y).map (s.openRootFreezeSampleEquiv root) =
      s.openRootFreezeSampleLaw root v x y := by
  have h : s.openRootLiftedWeight root v x y =
      s.openRootFreezeSampleWeight root v x y ∘ s.openRootFreezeSampleEquiv root := by
    funext p
    simp only [openRootFreezeSampleWeight, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [openRootLiftedLaw, h, map_withDensity_comp_of_preserving (s.measurePreserving_openRootFreezeSampleEquiv root x y)
    (s.measurable_openRootFreezeSampleWeight root v x y)]
  rfl

abbrev OpenRootFreezeRecord (root : s.Active) (F : Finset s.Active) :=
  s.Bath root × (FrozenArm F → s.FreezeArm)

abbrev OpenRootFreezeBranch (root : s.Active) (F : Finset s.Active) :=
  s.OpenRootFreezeRecord root F × (RemainingArm F → s.FreezeArm)

private def attachFreezeRecord (root : s.Active) (x : Torus b.side) (F : Finset s.Active) (z : s.OpenRootFreezeRecord root F) :
    s.PhysicalFreezeBranchRecord F := (s.insertOpenRootExterior root x z.1, z.2)

private theorem measurable_attachFreezeRecord (root : s.Active) (x : Torus b.side) (F : Finset s.Active) :
    Measurable (s.attachFreezeRecord root x F) :=
  ((s.measurable_insertOpenRootExterior root x).comp measurable_fst).prodMk measurable_snd

private def openRootFreezeRecordInteraction (root : s.Active) (x : Torus b.side) (v : Interaction)
    (F : Finset s.Active) (fill : s.FreezeArm) (z : s.OpenRootFreezeRecord root F) : ℝ≥0∞ :=
  let p := dropExteriorLifts s F (s.attachFreezeRecord root x F z)
  s.freezeHalfFactor F true v (.inl ()) p (fun _ ↦ fill) * s.freezeHalfFactor F false v (.inl ()) p (fun _ ↦ fill)

private theorem armHeat_ne_zero_ne_top (z : s.ExposedArray) : s.armHeat z ≠ 0 ∧ s.armHeat z ≠ ∞ :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun a _ ↦
      (freeEndpointKernel_pos_ne_top ⟨1, b.side⟩ s.armDuration.property (s.armEndpoints z a)).1.ne'),
    ENNReal.prod_ne_top (fun a _ ↦
      (freeEndpointKernel_pos_ne_top ⟨1, b.side⟩ s.armDuration.property (s.armEndpoints z a)).2)⟩

private theorem measurable_openRootFreezeRecordInteraction (root : s.Active) (x : Torus b.side) (v : Interaction)
    (F : Finset s.Active) (fill : s.FreezeArm) : Measurable (s.openRootFreezeRecordInteraction root x v F fill) := by
  let e := s.attachFreezeRecord root x F
  let heat (z : s.OpenRootFreezeRecord root F) := s.armHeat (e z).1.1
  let D := s.openRootFreezeRecordInteraction root x v F fill
  have hE : Measurable e := s.measurable_attachFreezeRecord root x F
  have hHeat : Measurable heat := s.measurable_armHeat.comp hE.fst.fst
  have h := ((s.measurable_physicalFreezeRecordDensity F v fill).comp hE).div hHeat
  change Measurable D
  have hD : (fun z ↦ (s.physicalFreezeRecordDensity F v fill (e z)) / heat z) = D := by
    funext z
    change (heat z * D z) / heat z = D z
    rw [mul_comm, ENNReal.mul_div_cancel_right (s.armHeat_ne_zero_ne_top (e z).1.1).1
      (s.armHeat_ne_zero_ne_top (e z).1.1).2]
  exact hD ▸ h

def openRootFreezeRecordDensity (root : s.Active) (v : Interaction) (x y : Torus b.side)
    (F : Finset s.Active) (fill : s.FreezeArm) (z : s.OpenRootFreezeRecord root F) : ℝ≥0∞ :=
  s.openRootStitchedHeat root x y z.1.1 * s.openRootFreezeRecordInteraction root x v F fill z

theorem measurable_openRootFreezeRecordDensity (root : s.Active) (v : Interaction) (x y : Torus b.side)
    (F : Finset s.Active) (fill : s.FreezeArm) : Measurable (s.openRootFreezeRecordDensity root v x y F fill) :=
  ((s.measurable_openRootStitchedHeat root x y).comp measurable_fst.fst).mul
    (s.measurable_openRootFreezeRecordInteraction root x v F fill)

def openRootFreezeUnaryDensity (root : s.Active) (v : Interaction) (x : Torus b.side)
    (F : Finset s.Active) (j : RemainingArm F) (p : s.OpenRootFreezeRecord root F × s.FreezeArm) : ℝ≥0∞ :=
  s.physicalFreezeUnaryDensity F v j (s.attachFreezeRecord root x F p.1, p.2)

theorem measurable_openRootFreezeUnaryDensity (root : s.Active) (v : Interaction) (x : Torus b.side)
    (F : Finset s.Active) (j : RemainingArm F) : Measurable (s.openRootFreezeUnaryDensity root v x F j) :=
  (s.measurable_physicalFreezeUnaryDensity F v j).comp ((s.measurable_attachFreezeRecord root x F).prodMap measurable_id)

def openRootFreezeMutualDensity (root : s.Active) (v : Interaction) (x : Torus b.side)
    (F : Finset s.Active) (p : s.OpenRootFreezeBranch root F) : ℝ≥0∞ :=
  s.physicalFreezeMutualDensity F v (s.attachFreezeRecord root x F p.1, p.2)

theorem measurable_openRootFreezeMutualDensity (root : s.Active) (v : Interaction) (x : Torus b.side)
    (F : Finset s.Active) : Measurable (s.openRootFreezeMutualDensity root v x F) :=
  (s.measurable_physicalFreezeMutualDensity F v).comp ((s.measurable_attachFreezeRecord root x F).prodMap measurable_id)

/-- Separate the open root heat factors from the actual physical
interaction, then reuse the frozen, unary and mutual path factors. -/
theorem openRootFreezeSampleWeight_eq_factors (root : s.Active) (v : Interaction) (x y : Torus b.side)
    (F : Finset s.Active) (fill : s.FreezeArm) (p : s.OpenRootFreezeSample root) :
    let q := exposeFrozenArmArray F p
    s.openRootFreezeSampleWeight root v x y p =
      (∏ j, s.openRootFreezeUnaryDensity root v x F j (q.1, q.2 j)) *
        (s.openRootFreezeRecordDensity root v x y F fill q.1 * s.openRootFreezeMutualDensity root v x F q) := by
  intro q
  let closed : s.LiftedFreezeSample := (s.insertOpenRootExterior root x p.1, p.2)
  let H := s.armHeat closed.1.1
  let A := wholePeriodChronologicalInteraction b v s.halfTime.val
    (s.reconstructOpenRoot root (s.projectOpenRootLiftedSample root ((s.openRootFreezeSampleEquiv root).symm p))).2
  let U := ∏ j, s.openRootFreezeUnaryDensity root v x F j (q.1, q.2 j)
  let D := s.openRootFreezeRecordInteraction root x v F fill q.1
  let M := s.openRootFreezeMutualDensity root v x F q
  obtain ⟨hNZ, hFin⟩ := s.armHeat_ne_zero_ne_top closed.1.1
  have hOld : H * A = U * ((H * D) * M) := s.liftedFreezeWeight_eq_branchFactors F v fill closed
  have hBase : H * A = H * (U * (D * M)) := hOld.trans (by ac_rfl)
  have hCancel := congrArg (fun z : ℝ≥0∞ ↦ H⁻¹ * z) hBase
  have hInv : H⁻¹ * H = 1 := ENNReal.inv_mul_cancel hNZ hFin
  have hA : A = U * (D * M) := by
    simpa only [← mul_assoc, hInv, one_mul] using hCancel
  change s.openRootStitchedHeat root x y p.1.1 * A = U * ((s.openRootStitchedHeat root x y p.1.1 * D) * M)
  rw [hA]
  ac_rfl

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]

def openRootPhysicalTerminal (root : s.Active) (x y : Torus b.side) (r u clearance : ℝ)
    (anchorCap visitorCap : ℕ) (fill : s.FreezeArm) : s.OpenRootFreezeSample root → Finset s.Active :=
  (s.openRootPhysicalFreezeGeometry root x r u clearance anchorCap visitorCap fill).terminalSet
    Finset.univ (s.openRootPhysicalFreezeEnds root x y)

/-- The actual terminal branch with distinct end positions for the open
root and the original common frozen bath reference. -/
def openRootFreezeBranchLaw (root : s.Active) (v : Interaction) (x y : Torus b.side) (r u clearance : ℝ)
    (anchorCap visitorCap : ℕ) (F : Finset s.Active) (fill : s.FreezeArm) : Measure (s.OpenRootFreezeBranch root F) :=
  let G := s.openRootPhysicalFreezeGeometry root x r u clearance anchorCap visitorCap fill
  let ends := s.openRootPhysicalFreezeEnds root x y
  let κ := s.openRootFreezeArmKernel root x y
  let record := s.openRootBathReference root x ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)
  let live := (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst
  let survivor := live.withDensity (fun z w ↦
    (univ.pi (G.allowedArms Finset.univ F ends fill z)).indicator
      (fun a ↦ ∏ j, s.openRootFreezeUnaryDensity root v x F j (z, a j)) w)
  (((record.restrict (G.validRecords Finset.univ F ends fill)).withDensity
      (s.openRootFreezeRecordDensity root v x y F fill)) ⊗ₘ survivor).withDensity (s.openRootFreezeMutualDensity root v x F)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
/-- Disintegrate an actual reopened terminal branch into its frozen
records, individually tested survivors, and original mutual density. -/
theorem map_restrict_openRootFreezeBranchLaw (root : s.Active) (v : Interaction) (x y : Torus b.side)
    (r u clearance : ℝ) (anchorCap visitorCap : ℕ) (F : Finset s.Active) (fill : s.FreezeArm) :
    (((s.openRootFreezeSampleLaw root v x y).restrict
      {p | s.openRootPhysicalTerminal root x y r u clearance anchorCap visitorCap fill p = F}).map
        (exposeFrozenArmArray F)) = s.openRootFreezeBranchLaw root v x y r u clearance anchorCap visitorCap F fill := by
  let G := s.openRootPhysicalFreezeGeometry root x r u clearance anchorCap visitorCap fill
  let _ : SigmaFinite (s.openRootBathReference root x) := IsFiniteMeasure.toSigmaFinite _
  exact G.map_weighted_restrict_terminalSet_eq (Finset.subset_univ F)
    (s.openRootPhysicalFreezeEnds root x y) (s.measurable_openRootPhysicalFreezeEnds root x y) fill
    (s.openRootBathReference root x) (s.openRootFreezeArmKernel root x y)
    (s.openRootFreezeUnaryDensity root v x F) (s.measurable_openRootFreezeUnaryDensity root v x F)
    (fun j p ↦ s.physicalFreezeUnaryDensity_le_one F v j (s.attachFreezeRecord root x F p.1, p.2))
    (s.measurable_openRootFreezeRecordDensity root v x y F fill) (s.measurable_openRootFreezeMutualDensity root v x F)
    (fun p _ ↦ s.openRootFreezeSampleWeight_eq_factors root v x y F fill p)

omit [DiscreteMeasurableSpace s.Arm] in
/-- The reordered lifted open law retains exactly the fixed-root scalar. -/
theorem openRootFreezeSampleLaw_univ (root : s.Active) (v : Interaction) (x y : Torus b.side) :
    s.openRootFreezeSampleLaw root v x y univ =
      openRootDensityTwoCuts b v s.halfTime.val (s.RootName root) s.first s.second x y := by
  rw [← s.map_openRootLiftedLaw_freezeSample root v x y, Measure.map_apply
    (s.openRootFreezeSampleEquiv root).measurable MeasurableSet.univ, preimage_univ,
    ← wholePeriodOpenRootChronologicalLaw_univ _ _ _ _ _ _ _ _,
    ← s.map_openRootLiftedLaw_reconstruct root v x y,
    Measure.map_apply ((s.measurable_reconstructOpenRoot root).comp (s.measurable_projectOpenRootLiftedSample root))
      MeasurableSet.univ, preimage_univ]

/-- Discarding any terminal freezing outcomes, including those that freeze
the root, gives a submeasure of the actual fixed-root open law. -/
theorem sum_openRootFreezeBranchLaw_mass_le (root : s.Active) (v : Interaction) (x y : Torus b.side)
    (r u clearance : ℝ) (anchorCap visitorCap : ℕ) (fill : s.FreezeArm) (FSet : Finset (Finset s.Active)) :
    (∑ F ∈ FSet, s.openRootFreezeBranchLaw root v x y r u clearance anchorCap visitorCap F fill univ) ≤
      openRootDensityTwoCuts b v s.halfTime.val (s.RootName root) s.first s.second x y := by
  let μ := s.openRootFreezeSampleLaw root v x y
  let term := s.openRootPhysicalTerminal root x y r u clearance anchorCap visitorCap fill
  let E (F : Finset s.Active) := {p | term p = F}
  have hMeas (F : Finset s.Active) : MeasurableSet (E F) :=
    (s.openRootPhysicalFreezeGeometry root x r u clearance anchorCap visitorCap fill).measurableSet_terminalSet_eq
      (Finset.subset_univ F) (s.openRootPhysicalFreezeEnds root x y) (s.measurable_openRootPhysicalFreezeEnds root x y) fill
  have hDis : (↑FSet : Set (Finset s.Active)).PairwiseDisjoint E := by
    intro F _ G _ hFG
    apply disjoint_left.mpr
    exact fun _ hF hG ↦ hFG (hF.symm.trans hG)
  have hBranch (F : Finset s.Active) : s.openRootFreezeBranchLaw root v x y r u clearance anchorCap visitorCap F fill univ = μ (E F) := by
    rw [← s.map_restrict_openRootFreezeBranchLaw root v x y r u clearance anchorCap visitorCap F fill,
      Measure.map_apply (exposeFrozenArmArray F).measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
  rw [show openRootDensityTwoCuts b v s.halfTime.val (s.RootName root) s.first s.second x y = μ univ from
    (s.openRootFreezeSampleLaw_univ root v x y).symm]
  simp_rw [hBranch]
  rw [← measure_biUnion_finset hDis (fun F _ ↦ hMeas F)]
  exact measure_mono (subset_univ _)

end
end BoseEinstein.OpenArmWholePeriodStitch
