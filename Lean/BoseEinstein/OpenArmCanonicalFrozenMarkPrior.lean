import BoseEinstein.OpenArmCanonicalSubperiodLiftedLaw

/-! # The mark-volume reference on a physical terminal freezing branch -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext
open scoped ENNReal

noncomputable section

/-- In exterior-first coordinates, move a middle independent variable to the end. -/
def moveIndependentMiddle {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace Z] : ((Y × X) × Z) ≃ᵐ ((Y × Z) × X) :=
  MeasurableEquiv.prodAssoc.trans (((MeasurableEquiv.refl Y).prodCongr
    MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)

theorem moveIndependentMiddle_preserving {Y X Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]
    (ν : Measure Y) [SigmaFinite ν] (μ : Measure X) [SigmaFinite μ]
    (K : Kernel Y Z) [IsFiniteKernel K] :
    MeasurePreserving (moveIndependentMiddle : ((Y × X) × Z) ≃ᵐ ((Y × Z) × X))
      ((ν.prod μ) ⊗ₘ K.comap Prod.fst measurable_fst) ((ν ⊗ₘ K).prod μ) := by
  let e : ((Y × X) × Z) ≃ᵐ ((Y × Z) × X) := moveIndependentMiddle
  refine ⟨e.measurable, Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  have hF : Measurable (fun p : (Y × X) × Z ↦ f ((p.1.1, p.2), p.1.2)) := hf.comp e.measurable
  have hInt : Measurable (fun p : Y × X ↦ ∫⁻ z, f ((p.1, z), p.2) ∂K p.1) := by
    simpa only [Kernel.comap_apply] using hF.lintegral_kernel_prod_right'
      (κ := K.comap Prod.fst measurable_fst)
  rw [lintegral_map hf e.measurable]
  change (∫⁻ p : (Y × X) × Z, f ((p.1.1, p.2), p.1.2)
    ∂(ν.prod μ) ⊗ₘ K.comap Prod.fst measurable_fst) = _
  rw [Measure.lintegral_compProd hF]
  simp only [Kernel.comap_apply]
  rw [lintegral_prod _ hInt.aemeasurable, lintegral_prod _ hf.aemeasurable]
  have hLast : Measurable (fun p : Y × Z ↦ ∫⁻ x, f (p, x) ∂μ) := hf.lintegral_prod_right'
  rw [Measure.lintegral_compProd hLast]
  apply lintegral_congr
  intro y
  let g (p : X × Z) := f ((y, p.2), p.1)
  have hg : Measurable g := hf.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  change (∫⁻ x, ∫⁻ z, g (x, z) ∂K y ∂μ) = ∫⁻ z, ∫⁻ x, g (x, z) ∂μ ∂K y
  exact (lintegral_prod _ hg.aemeasurable).symm.trans (lintegral_prod_symm' _ hg)

/-- Changing the base coordinates transports the conditional kernel by the inverse map. -/
theorem map_compProd_baseEquiv {Y Z A : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace A]
    (ν : Measure Y) [SFinite ν] (e : Y ≃ᵐ Z) (K : Kernel Y A) [IsSFiniteKernel K] :
    (ν ⊗ₘ K).map (e.prodCongr (MeasurableEquiv.refl A)) =
      (ν.map e) ⊗ₘ K.comap e.symm e.symm.measurable := by
  let M := e.prodCongr (MeasurableEquiv.refl A)
  let L := K.comap e.symm e.symm.measurable
  apply Measure.ext_of_lintegral
  intro f hf
  have hG : Measurable (fun z ↦ ∫⁻ a, f (z, a) ∂L z) := hf.lintegral_kernel_prod_right'
  have hF : Measurable (fun p : Y × A ↦ f (e p.1, p.2)) := hf.comp M.measurable
  rw [lintegral_map hf M.measurable]
  change (∫⁻ p : Y × A, f (e p.1, p.2) ∂ν ⊗ₘ K) = ∫⁻ p, f p ∂(ν.map e) ⊗ₘ L
  rw [Measure.lintegral_compProd hF, Measure.lintegral_compProd hf, lintegral_map hG e.measurable]
  simp only [L, Kernel.comap_apply, MeasurableEquiv.symm_apply_apply]

/-- The beginning of both exterior paths and the two joints and paths,
with no phase-zero mark positions. -/
abbrev SubperiodMarkExterior (b : Box) := Configuration b × SubperiodTwoHalfRecord b

/-- The unweighted physical exterior law, independent of the full mark list. -/
def subperiodMarkExteriorPrior (b : Box) (l : ℝ) : Measure (SubperiodMarkExterior b) :=
  (volume : Measure (Configuration b)) ⊗ₘ
    (subperiodOuterRecordKernel b l).comap (fun x ↦ (x, x)) (measurable_id.prodMk measurable_id)

theorem subperiodMarkExteriorPrior_isFinite (b : Box) {l : ℝ} (hl : 0 < l) :
    IsFiniteMeasure (subperiodMarkExteriorPrior b l) := by
  have := subperiodOuterRecordKernel_isFinite b hl
  unfold subperiodMarkExteriorPrior
  infer_instance

/-- Separate the canonical initial endpoint and paths from the mark positions. -/
def splitSubperiodOuterMarks (b : Box) :
    SubperiodOuterRecord b ≃ᵐ (SubperiodMarkExterior b × Configuration b) :=
  moveIndependentMiddle

theorem measurePreserving_splitSubperiodOuterMarks (b : Box) {l : ℝ} (hl : 0 < l) :
    MeasurePreserving (splitSubperiodOuterMarks b) (subperiodOuterRecordLaw b l)
      ((subperiodMarkExteriorPrior b l).prod volume) := by
  let K : Kernel (Configuration b) (SubperiodTwoHalfRecord b) :=
    (subperiodOuterRecordKernel b l).comap (fun x ↦ (x, x)) (measurable_id.prodMk measurable_id)
  have := subperiodOuterRecordKernel_isFinite b hl
  have hK : K.comap Prod.fst measurable_fst = subperiodOuterRecordKernel b l := by
    ext p : 1
    rw [Kernel.comap_apply, show K p.1 = subperiodOuterRecordKernel b l (p.1, p.1) from
      Kernel.comap_apply _ _ _, subperiodOuterRecordKernel_apply b hl, subperiodOuterRecordKernel_apply b hl]
    rfl
  have h := moveIndependentMiddle_preserving
    (volume : Measure (Configuration b)) (volume : Measure (Configuration b)) K
  rw [hK] at h
  exact h

/-- Positions of a fixed set of mark names and their complement. -/
abbrev FrozenMarkPositions (b : Box) (F : Finset (Fin b.particles)) := F → Torus b.side

abbrev UnfrozenMarkPositions (b : Box) (F : Finset (Fin b.particles)) :=
  {i : Fin b.particles // i ∉ F} → Torus b.side

abbrev SubperiodMarkedExterior (b : Box) (F : Finset (Fin b.particles)) :=
  SubperiodMarkExterior b × FrozenMarkPositions b F

abbrev CanonicalSubperiodLift (b : Box) := OpenArmPhysicalArm (Fin b.particles × Fin 2)

/-- An exterior record and the full set of frozen lifted trajectories. -/
abbrev SubperiodFrozenMarkExterior (b : Box) (F : Finset (Fin b.particles)) :=
  SubperiodMarkedExterior b F × (FrozenArm F → CanonicalSubperiodLift b)

/-- Move the unfrozen marks away from the exterior and frozen mark data. -/
def splitSubperiodMarkExterior (b : Box) (F : Finset (Fin b.particles)) :
    SubperiodOuterRecord b ≃ᵐ (SubperiodMarkedExterior b F × UnfrozenMarkPositions b F) :=
  (splitSubperiodOuterMarks b).trans (((MeasurableEquiv.refl (SubperiodMarkExterior b)).prodCongr
    ((splitConfinedGroups (fun _ ↦ Torus b.side) F).trans MeasurableEquiv.prodComm)).trans
      MeasurableEquiv.prodAssoc.symm)

private theorem measurePreserving_splitSubperiodMarkExterior (b : Box) {l : ℝ} (hl : 0 < l)
    (F : Finset (Fin b.particles)) :
    MeasurePreserving (splitSubperiodMarkExterior b F) (subperiodOuterRecordLaw b l)
      (((subperiodMarkExteriorPrior b l).prod (volume : Measure (FrozenMarkPositions b F))).prod
        (volume : Measure (UnfrozenMarkPositions b F))) := by
  let ν := subperiodMarkExteriorPrior b l
  let μF := (volume : Measure (FrozenMarkPositions b F))
  let μU := (volume : Measure (UnfrozenMarkPositions b F))
  have := subperiodMarkExteriorPrior_isFinite b hl
  have hSplit : MeasurePreserving (splitConfinedGroups (fun _ ↦ Torus b.side) F)
      (volume : Measure (Configuration b)) (μU.prod μF) := by
    simpa only [μU, μF, volume_pi] using
      measurePreserving_splitConfinedGroups F (fun _ : Fin b.particles ↦ (volume : Measure (Torus b.side)))
  have hMarks := (Measure.measurePreserving_swap (μ := μU) (ν := μF)).comp hSplit
  have hJoin := (measurePreserving_prodAssoc ν μF μU).symm MeasurableEquiv.prodAssoc
  exact hJoin.comp (((MeasurePreserving.id ν).prod hMarks).comp (measurePreserving_splitSubperiodOuterMarks b hl))

/-- The canonical pinned kernel for one original marked arm. -/
def canonicalSubperiodLiftKernel (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (j : Fin b.particles × Fin 2) :
    Kernel (SubperiodOuterRecord b) (CanonicalSubperiodLift b) :=
  (openArmTaggedLiftedPinnedKernel (subperiodCanonicalAnchorTag τ σ j) b.side hr).comap
    (subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j)
    (measurable_subperiodOuterArmEndpoint b τ σ (subperiodCanonicalAssignment τ σ) j)

instance (b : Box) {r : ℝ} (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (j : Fin b.particles × Fin 2) : IsMarkovKernel (canonicalSubperiodLiftKernel b hr τ σ j) := by
  unfold canonicalSubperiodLiftKernel
  infer_instance

/-- The physical frozen reference conditioned only on the exterior and
the frozen mark positions. The arbitrary completion of the unfrozen
positions never enters a frozen arm's pins. -/
def canonicalSubperiodFrozenKernel (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) :
    Kernel (SubperiodMarkedExterior b F) (FrozenArm F → CanonicalSubperiodLift b) :=
  (openArmProductKernel (fun j : FrozenArm F ↦ canonicalSubperiodLiftKernel b hr τ σ j.val)).comap
    (fun z ↦ (splitSubperiodMarkExterior b F).symm (z, 0))
    ((splitSubperiodMarkExterior b F).symm.measurable.comp (measurable_id.prodMk measurable_const))

instance (b : Box) {r : ℝ} (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (F : Finset (Fin b.particles)) : IsMarkovKernel (canonicalSubperiodFrozenKernel b hr τ σ F) := by
  unfold canonicalSubperiodFrozenKernel
  infer_instance

/-- The random physical exterior, frozen marks, and lifted frozen trajectories. -/
def canonicalSubperiodFrozenMarkPrior (b : Box) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) :
    Measure (SubperiodFrozenMarkExterior b F) :=
  ((subperiodMarkExteriorPrior b l).prod (volume : Measure (FrozenMarkPositions b F))) ⊗ₘ
    canonicalSubperiodFrozenKernel b hr τ σ F

/-- Separate the still-unobserved mark positions from the physical frozen record. -/
def splitCanonicalSubperiodFrozenMarks (b : Box) (F : Finset (Fin b.particles)) :
    (SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b)) ≃ᵐ
      (SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F) :=
  ((splitSubperiodMarkExterior b F).prodCongr (MeasurableEquiv.refl _)).trans moveIndependentMiddle

private theorem canonicalSubperiodFrozenKernel_comap_eq (b : Box) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) :
    (openArmProductKernel (fun j : FrozenArm F ↦ canonicalSubperiodLiftKernel b hr τ σ j.val)).comap
        (splitSubperiodMarkExterior b F).symm (splitSubperiodMarkExterior b F).symm.measurable =
      (canonicalSubperiodFrozenKernel b hr τ σ F).comap Prod.fst measurable_fst := by
  ext p : 1
  rw [Kernel.comap_apply, Kernel.comap_apply, canonicalSubperiodFrozenKernel, Kernel.comap_apply]
  change Measure.pi _ = Measure.pi _
  congr 1
  funext j
  change canonicalSubperiodLiftKernel b hr τ σ j.val ((splitSubperiodMarkExterior b F).symm p) =
    canonicalSubperiodLiftKernel b hr τ σ j.val ((splitSubperiodMarkExterior b F).symm (p.1, 0))
  simp only [canonicalSubperiodLiftKernel, Kernel.comap_apply, subperiodOuterArmEndpoint_canonical]
  congr 2
  funext _
  have hMark (u : UnfrozenMarkPositions b F) :
      ((splitSubperiodMarkExterior b F).symm (p.1, u)).1.2 j.val.1 = p.1.2 ⟨j.val.1, j.property⟩ := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (p.1.2, u) j.val.1 = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, j.property]
  rw [hMark p.2, hMark 0]

/-- The frozen reference of the actual canonical terminal slice separates
into its random physical record and ordinary volume on unfrozen marks. -/
theorem measurePreserving_splitCanonicalSubperiodFrozenMarks (b : Box) {l r : ℝ} (hl : 0 < l)
    (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) :
    MeasurePreserving (splitCanonicalSubperiodFrozenMarks b F)
      (subperiodOuterRecordLaw b l ⊗ₘ
        openArmProductKernel (fun j : FrozenArm F ↦ canonicalSubperiodLiftKernel b hr τ σ j.val))
      ((canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod volume) := by
  let κ := openArmProductKernel (fun j : FrozenArm F ↦ canonicalSubperiodLiftKernel b hr τ σ j.val)
  let ν := subperiodMarkExteriorPrior b l
  let μF := (volume : Measure (FrozenMarkPositions b F))
  let μU := (volume : Measure (UnfrozenMarkPositions b F))
  let e := splitSubperiodMarkExterior b F
  let J := canonicalSubperiodFrozenKernel b hr τ σ F
  have := subperiodOuterRecordLaw_isFinite b hl
  have : IsFiniteMeasure ν := subperiodMarkExteriorPrior_isFinite b hl
  have hE : MeasurePreserving (e.prodCongr (MeasurableEquiv.refl _))
      (subperiodOuterRecordLaw b l ⊗ₘ κ)
      (((ν.prod μF).prod μU) ⊗ₘ J.comap Prod.fst measurable_fst) := by
    refine ⟨(e.prodCongr (MeasurableEquiv.refl _)).measurable, ?_⟩
    rw [map_compProd_baseEquiv, (measurePreserving_splitSubperiodMarkExterior b hl F).map_eq]
    exact congrArg (fun η ↦ ((ν.prod μF).prod μU) ⊗ₘ η)
      (canonicalSubperiodFrozenKernel_comap_eq b hr τ σ F)
  exact (moveIndependentMiddle_preserving (ν.prod μF) μU J).comp hE

end
end BoseEinstein
