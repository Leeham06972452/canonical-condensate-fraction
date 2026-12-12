import BoseEinstein.OpenArmSubperiodRelinkFrozen

/-! # The split frozen reference in the physical closed record coordinates -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

variable (b : Box) (root : Fin b.particles)
variable (F : Finset (Fin b.particles)) (hRoot : root ∉ F)

/-- The still-varying phase-zero bath marks, with the distinguished mark
removed and the actual frozen marks kept outside this coordinate. -/
abbrev UnfrozenBathPositions := {i : Fin b.particles // i ∉ F ∧ i ≠ root} → Torus b.side

private def frozenBathIndex : {j : {i : Fin b.particles // i ≠ root} // j.val ∈ F} ≃ F where
  toFun j := ⟨j.val.val, j.property⟩
  invFun i := ⟨⟨i.val, fun he ↦ hRoot (he ▸ i.property)⟩, i.property⟩
  left_inv := by rintro ⟨⟨j, hj⟩, h⟩; rfl
  right_inv := by rintro ⟨j, h⟩; rfl

private def unfrozenBathIndex :
    {j : {i : Fin b.particles // i ≠ root} // j.val ∉ F} ≃ {i : Fin b.particles // i ∉ F ∧ i ≠ root} where
  toFun j := ⟨j.val.val, j.property, j.val.property⟩
  invFun i := ⟨⟨i.val, i.property.2⟩, i.property.1⟩
  left_inv := by rintro ⟨⟨j, hj⟩, h⟩; rfl
  right_inv := by rintro ⟨j, h⟩; rfl

/-- Separate the bath's frozen pins from its free positions. -/
def splitSubperiodBathPositions : BathConfiguration b root ≃ᵐ
    FrozenMarkPositions b F × UnfrozenBathPositions b root F :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {i : Fin b.particles // i ≠ root} ↦ Torus b.side)
    (fun j ↦ j.val ∈ F)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : F ↦ Torus b.side) (frozenBathIndex b root F hRoot)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : {i : Fin b.particles // i ∉ F ∧ i ≠ root} ↦ Torus b.side)
        (unfrozenBathIndex b root F)))

theorem measurePreserving_splitSubperiodBathPositions :
    MeasurePreserving (splitSubperiodBathPositions b root F hRoot) volume (volume.prod volume) := by
  let μ := (volume : Measure (Torus b.side))
  have hSplit := measurePreserving_piEquivPiSubtypeProd
    (fun _ : {i : Fin b.particles // i ≠ root} ↦ μ) (fun j ↦ j.val ∈ F)
  have hF := measurePreserving_piCongrLeft (fun _ : F ↦ μ) (frozenBathIndex b root F hRoot)
  have hU := measurePreserving_piCongrLeft
    (fun _ : {i : Fin b.particles // i ∉ F ∧ i ≠ root} ↦ μ) (unfrozenBathIndex b root F)
  exact (hF.prod hU).comp hSplit

@[simp] theorem splitSubperiodBathPositions_frozen (z : BathConfiguration b root) (j : F) :
    (splitSubperiodBathPositions b root F hRoot z).1 j =
      z ⟨j.val, fun he ↦ hRoot (he ▸ j.property)⟩ := rfl

/-- Put the physical exterior and the frozen phase-zero pins in the same
coordinates used by the closed canonical branch. -/
def splitSubperiodSplitMarkExterior : SubperiodSplitRecord b root ≃ᵐ
    SubperiodMarkedExterior b F × UnfrozenBathPositions b root F :=
  moveIndependentMiddle.trans (((MeasurableEquiv.refl (SubperiodMarkExterior b)).prodCongr
    (splitSubperiodBathPositions b root F hRoot)).trans MeasurableEquiv.prodAssoc.symm)

@[simp] theorem splitSubperiodSplitMarkExterior_exterior (z : SubperiodSplitRecord b root) :
    (splitSubperiodSplitMarkExterior b root F hRoot z).1.1 = (z.1.1, z.2) := rfl

@[simp] theorem splitSubperiodSplitMarkExterior_frozen (z : SubperiodSplitRecord b root) (j : F) :
    (splitSubperiodSplitMarkExterior b root F hRoot z).1.2 j =
      z.1.2 ⟨j.val, fun he ↦ hRoot (he ▸ j.property)⟩ := rfl

variable (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side)

theorem measurePreserving_splitSubperiodSplitMarkExterior {l : ℝ} (hl : 0 < l) :
    MeasurePreserving (splitSubperiodSplitMarkExterior b root F hRoot)
      (subperiodSplitRecordLaw b root τ σ x y l)
      (((subperiodMarkExteriorPrior b l).prod (volume : Measure (FrozenMarkPositions b F))).prod
        (volume : Measure (UnfrozenBathPositions b root F))) := by
  let ν := subperiodMarkExteriorPrior b l
  let μF := (volume : Measure (FrozenMarkPositions b F))
  let μU := (volume : Measure (UnfrozenBathPositions b root F))
  let K : Kernel (Configuration b) (SubperiodTwoHalfRecord b) :=
    (subperiodOuterRecordKernel b l).comap (fun x ↦ (x, x)) (measurable_id.prodMk measurable_id)
  have hν : IsFiniteMeasure ν := subperiodMarkExteriorPrior_isFinite b hl
  have := subperiodOuterRecordKernel_isFinite b hl
  have hK : K.comap Prod.fst measurable_fst =
      subperiodEndpointRecordKernel b (subperiodOpenRootPins b root τ x) (subperiodOpenRootPins b root σ y)
        (measurable_subperiodOpenRootPins b root τ x) (measurable_subperiodOpenRootPins b root σ y) l := by
    ext p : 1
    rw [Kernel.comap_apply, show K p.1 = subperiodOuterRecordKernel b l (p.1, p.1) from rfl,
      subperiodOuterRecordKernel_apply b hl, subperiodEndpointRecordKernel_apply b _ _ _ _ hl]
    rfl
  have hRecord := moveIndependentMiddle_preserving
    (volume : Measure (Configuration b)) (volume : Measure (BathConfiguration b root)) K
  rw [hK] at hRecord
  exact ((measurePreserving_prodAssoc ν μF μU).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id ν).prod (measurePreserving_splitSubperiodBathPositions b root F hRoot)).comp hRecord)

/-- Keep all observed frozen lifts and separate the remaining bath volume. -/
def splitSubperiodSplitFrozenMarks : SubperiodSplitFrozenArray b root F ≃ᵐ
    SubperiodFrozenMarkExterior b F × UnfrozenBathPositions b root F :=
  ((splitSubperiodSplitMarkExterior b root F hRoot).prodCongr (MeasurableEquiv.refl _)).trans
    moveIndependentMiddle

private theorem subperiodSplitFrozenKernel_comap_eq {r : ℝ} (hr : 0 < r) :
    (openArmProductKernel (fun j : FrozenArm F ↦ subperiodSplitLiftedKernel b hr root τ σ x y j.val)).comap
        (splitSubperiodSplitMarkExterior b root F hRoot).symm
        (splitSubperiodSplitMarkExterior b root F hRoot).symm.measurable =
      (canonicalSubperiodFrozenKernel b hr τ σ F).comap Prod.fst measurable_fst := by
  ext p : 1
  rw [Kernel.comap_apply, Kernel.comap_apply, canonicalSubperiodFrozenKernel, Kernel.comap_apply]
  change Measure.pi _ = Measure.pi _
  apply congrArg Measure.pi
  funext j
  let z := (splitSubperiodSplitMarkExterior b root F hRoot).symm p
  let q := (splitSubperiodMarkExterior b F).symm (p.1, 0)
  change subperiodSplitLiftedKernel b hr root τ σ x y j.val z = canonicalSubperiodLiftKernel b hr τ σ j.val q
  have hExt : (z.1.1, z.2) = p.1.1 := by
    rw [← splitSubperiodSplitMarkExterior_exterior b root F hRoot z,
      MeasurableEquiv.apply_symm_apply]
  have hQExt : (q.1.1, q.2) = p.1.1 := by
    change ((splitSubperiodMarkExterior b F) q).1.1 = _
    rw [MeasurableEquiv.apply_symm_apply]
  let i : F := ⟨j.val.1, j.property⟩
  have hMark := congrArg (fun z : SubperiodMarkedExterior b F × UnfrozenBathPositions b root F ↦ z.1.2 i)
    ((splitSubperiodSplitMarkExterior b root F hRoot).apply_symm_apply p)
  have hEnd : subperiodSplitMarkPosition b root x y z j.val.1 j.val.2 = p.1.2 i :=
    (subperiodSplitMarkPosition_bath b root x y z ⟨i.val, fun he ↦ hRoot (he ▸ i.property)⟩ j.val.2).trans hMark
  have hQMark : q.1.2 j.val.1 = p.1.2 i := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (p.1.2, (0 : UnfrozenMarkPositions b F)) j.val.1 = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, j.property, i]
  have hJoints : z.2 = q.2 := (congrArg Prod.snd hExt).trans (congrArg Prod.snd hQExt).symm
  simp only [subperiodSplitLiftedKernel, canonicalSubperiodLiftKernel, Kernel.comap_apply,
    subperiodSplitArmPins_eq_observed, subperiodOuterArmEndpoint_canonical, hJoints, hEnd, hQMark]

/-- The split frozen reference is exactly the same physical canonical
frozen measure times independent volume on the still-unfrozen bath positions. -/
theorem measurePreserving_splitSubperiodSplitFrozenMarks {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    MeasurePreserving (splitSubperiodSplitFrozenMarks b root F hRoot)
      (subperiodSplitRecordLaw b root τ σ x y l ⊗ₘ
        openArmProductKernel (fun j : FrozenArm F ↦ subperiodSplitLiftedKernel b hr root τ σ x y j.val))
      ((canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod
        (volume : Measure (UnfrozenBathPositions b root F))) := by
  let ν := subperiodMarkExteriorPrior b l
  let μF := (volume : Measure (FrozenMarkPositions b F))
  let μU := (volume : Measure (UnfrozenBathPositions b root F))
  let J := canonicalSubperiodFrozenKernel b hr τ σ F
  let K := openArmProductKernel (fun j : FrozenArm F ↦ subperiodSplitLiftedKernel b hr root τ σ x y j.val)
  let E := splitSubperiodSplitMarkExterior b root F hRoot
  have := subperiodSplitRecordLaw_isFinite b root τ σ x y hl
  have : IsFiniteMeasure ν := subperiodMarkExteriorPrior_isFinite b hl
  have hE : MeasurePreserving (E.prodCongr (MeasurableEquiv.refl _))
      (subperiodSplitRecordLaw b root τ σ x y l ⊗ₘ K)
      (((ν.prod μF).prod μU) ⊗ₘ J.comap Prod.fst measurable_fst) := by
    refine ⟨(E.prodCongr (MeasurableEquiv.refl _)).measurable, ?_⟩
    rw [map_compProd_baseEquiv, (measurePreserving_splitSubperiodSplitMarkExterior b root F hRoot τ σ x y hl).map_eq]
    exact congrArg (fun η ↦ ((ν.prod μF).prod μU) ⊗ₘ η)
      (subperiodSplitFrozenKernel_comap_eq b root F hRoot τ σ x y hr)
  exact (moveIndependentMiddle_preserving (ν.prod μF) μU J).comp hE

end
end BoseEinstein
