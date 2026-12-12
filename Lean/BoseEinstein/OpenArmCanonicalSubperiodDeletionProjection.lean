import BoseEinstein.OpenArmCanonicalSubperiodCellGibbs
import BoseEinstein.OpenArmCanonicalSubperiodDiagonalSummand
import BoseEinstein.DeletionTransportSiteFubini

/-! # Deleting the distinguished mark from the physical selected law -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (root : Fin b.particles) (F : Finset (Fin b.particles)) (hRoot : root ∉ F)

local notation "Pos" => Torus b.side
local notation "I" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "Bath" => UnfrozenBathPositions b root F
private def rootMarkIndex : I := ⟨root, hRoot⟩

local notation "idx" => rootMarkIndex b root F hRoot

private def remainingBathIndex : {i : I // i ≠ idx} ≃ {i : Fin b.particles // i ∉ F ∧ i ≠ root} where
  toFun i := ⟨i.val.val, i.val.property, fun he ↦ i.property (Subtype.ext he)⟩
  invFun i := ⟨⟨i.val, i.property.1⟩, fun he ↦ i.property.2 (congrArg (fun j : I ↦ j.val) he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Keep the frozen exterior and all nonroot marks, then expose the
distinguished mark as a separate final coordinate. -/
def splitCanonicalSubperiodRootBath :
    (Obs × (I → Pos)) ≃ᵐ ((Obs × Bath) × Pos) :=
  let split := (deletionSiteSplit (X := Pos) idx).trans
    ((MeasurableEquiv.piCongrLeft (fun _ : {i : Fin b.particles // i ∉ F ∧ i ≠ root} ↦ Pos)
      (remainingBathIndex b root F hRoot)).prodCongr (MeasurableEquiv.refl Pos))
  (((MeasurableEquiv.refl Obs).prodCongr split).trans MeasurableEquiv.prodAssoc.symm)

theorem measurePreserving_splitCanonicalSubperiodRootBath (ν : Measure Obs) [SFinite ν] :
    MeasurePreserving (splitCanonicalSubperiodRootBath b root F hRoot)
      (ν.prod (volume : Measure (I → Pos)))
      ((ν.prod (volume : Measure Bath)).prod (volume : Measure Pos)) := by
  let μ := (volume : Measure Pos)
  let μB := (volume : Measure Bath)
  have hE := measurePreserving_piCongrLeft (fun _ : {i : Fin b.particles // i ∉ F ∧ i ≠ root} ↦ μ)
    (remainingBathIndex b root F hRoot)
  have h := ((hE.prod (MeasurePreserving.id μ)).comp (measurePreserving_deletionSiteSplit μ idx))
  exact ((measurePreserving_prodAssoc ν μB μ).symm MeasurableEquiv.prodAssoc).comp
    ((MeasurePreserving.id ν).prod h)

set_option maxHeartbeats 1000000 in
theorem splitCanonicalSubperiodRootBath_diagonal (x : Pos) (z : SubperiodSplitFrozenArray b root F) :
    splitCanonicalSubperiodRootBath b root F hRoot
        (splitCanonicalSubperiodFrozenMarks b F (subperiodDiagonalClosedRecord b root x z.1, z.2)) =
      (splitSubperiodSplitFrozenMarks b root F hRoot z, x) := by
  let u := (splitRootConfiguration b root).symm (x, z.1.1.2)
  refine Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) ?_) ?_
  · funext i
    change u i.val = z.1.1.2 ⟨i.val, fun he ↦ hRoot (he ▸ i.property)⟩
    exact mergeRootConfiguration_bath b root x z.1.1.2 ⟨i.val, fun he ↦ hRoot (he ▸ i.property)⟩
  · funext i
    change u i.val = z.1.1.2 ⟨i.val, i.property.2⟩
    exact mergeRootConfiguration_bath b root x z.1.1.2 ⟨i.val, i.property.2⟩
  · change u root = x
    exact mergeRootConfiguration_root b root x _

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "m" => canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "base" => canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "κ" => Measure.prod (canonicalSubperiodFrozenMarkPrior b l hr τ σ F) (volume : Measure Bath)
local notation "split" => splitCanonicalSubperiodRootBath b root F hRoot
local notation "record" => splitSubperiodSplitFrozenMarks b root F hRoot

set_option maxHeartbeats 1000000 in
/-- Deleting a root in a measurable terminal set gives precisely the
integrated physical diagonal density at fixed assignments. -/
theorem map_canonicalSubperiodClosedSelectionSummand_deleteRoot (hl : 0 < l) (q : ℝ) (s : RemainingArm F → Bool)
    (Q : Set Pos) (hQ : MeasurableSet Q) :
    let P := canonicalSubperiodClosedSelectionSummand b v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s
    let test : Set (Obs × (I → Pos)) := {p | p.2 idx ∈ Q}
    (P.restrict test).map (Prod.fst ∘ split) =
      (κ).withDensity (fun p ↦ ∫⁻ x in Q,
        subperiodSplitPositiveBranchWeight b root v l hr τ σ F radius regularity clearance
          anchorCap visitorCap baseline fill hRoot q s x x ((record).symm p)) := by
  intro P test
  let f (p : Obs × (I → Pos)) := base p * ENNReal.ofReal ((m p.1).selectionWeight q s p.2)
  have hf : Measurable f := (measurable_canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ
    F radius regularity clearance anchorCap visitorCap baseline fill).mul
    (measurable_canonicalSubperiodCutoffSelectionWeight b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill q s).ennreal_ofReal
  have hTest : MeasurableSet test :=
    ((measurable_pi_apply idx).comp measurable_snd) hQ
  let g := test.indicator f ∘ (split).symm
  have hg : Measurable g := (hf.indicator hTest).comp (split).symm.measurable
  let ν := canonicalSubperiodFrozenMarkPrior b l hr τ σ F
  have hPrior := subperiodMarkExteriorPrior_isFinite b hl
  have : IsFiniteMeasure ν := by dsimp [ν, canonicalSubperiodFrozenMarkPrior]; infer_instance
  have : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  have : SFinite ν := inferInstance
  have hE := measurePreserving_splitCanonicalSubperiodRootBath b root F hRoot ν
  have hMap := map_withDensity_comp_of_preserving hE hg
  have hPull : g ∘ split = test.indicator f := by
    funext p
    simp only [g, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  rw [hPull] at hMap
  unfold P canonicalSubperiodClosedSelectionSummand
  change ((((canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod volume).withDensity f).restrict test).map
    (Prod.fst ∘ split) = _
  rw [restrict_withDensity hTest, ← withDensity_indicator hTest, ← Measure.map_map measurable_fst (split).measurable,
    hMap, map_fst_withDensity_prod hg]
  congr 1
  funext p
  rw [← lintegral_indicator hQ]
  apply lintegral_congr
  intro x
  let z := (record).symm p
  let c := splitCanonicalSubperiodFrozenMarks b F (subperiodDiagonalClosedRecord b root x z.1, z.2)
  have hp : (split).symm (p, x) = c := by
    apply (split).injective
    rw [(split).apply_symm_apply, splitCanonicalSubperiodRootBath_diagonal]
    exact congrArg (fun w ↦ (w, x)) ((record).apply_symm_apply p).symm
  have hPos : ((split).symm (p, x)).2 idx = x := by
    have h := congrArg Prod.snd ((split).apply_symm_apply (p, x))
    exact h
  change test.indicator f ((split).symm (p, x)) = Q.indicator _ x
  have he : ((split).symm (p, x)) ∈ test ↔ x ∈ Q := by
    change ((split).symm (p, x)).2 idx ∈ Q ↔ _
    rw [hPos]
  by_cases hx : x ∈ Q
  · rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx, hp]
    exact (subperiodSplitPositiveBranchWeight_diagonal_eq_closed b root v l hr τ σ F hRoot
      radius regularity clearance anchorCap visitorCap baseline fill q s x z).symm
  · rw [indicator_of_notMem (he.not.mpr hx), indicator_of_notMem hx]

end
end BoseEinstein
