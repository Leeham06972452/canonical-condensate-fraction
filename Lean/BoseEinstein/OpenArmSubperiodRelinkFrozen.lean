import BoseEinstein.OpenArmSubperiodRelinkFactors

/-! # The frozen reference under free subperiod relinking -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

variable (b : Box)
variable (τ σ τ' σ' : Equiv.Perm (Fin b.particles))
variable (F : Finset (Fin b.particles))
variable (hFrozen : ∀ d i, i ∈ F →
  (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)

include hFrozen in
theorem subperiodCanonicalAnchorTag_eq_of_frozen (j : FrozenArm F) :
    subperiodCanonicalAnchorTag τ σ j.val = subperiodCanonicalAnchorTag τ' σ' j.val :=
  Prod.ext (hFrozen j.val.2 j.val.1 j.property) rfl

include hFrozen in
/-- The closed frozen reference has the same law throughout the fibre of
canonical assignments with the specified frozen anchors. -/
theorem canonicalSubperiodFrozenMarkPrior_relink (l : ℝ) {r : ℝ} (hr : 0 < r) :
    canonicalSubperiodFrozenMarkPrior b l hr τ σ F =
      canonicalSubperiodFrozenMarkPrior b l hr τ' σ' F := by
  unfold canonicalSubperiodFrozenMarkPrior
  congr 1
  ext e : 1
  rw [canonicalSubperiodFrozenKernel, canonicalSubperiodFrozenKernel, Kernel.comap_apply, Kernel.comap_apply]
  change Measure.pi _ = Measure.pi _
  apply congrArg Measure.pi
  funext j
  simp only [canonicalSubperiodLiftKernel, Kernel.comap_apply, subperiodOuterArmEndpoint_canonical,
    subperiodCanonicalAnchorTag_eq_of_frozen b τ σ τ' σ' F hFrozen j]

include hFrozen in
/-- The closed endpoint density retains the same frozen free heat across
the fibre. All free heat choices lie in the corresponding arm factors. -/
theorem canonicalSubperiodFrozenHeat_relink (l r : ℝ) (e : SubperiodMarkedExterior b F) :
    canonicalSubperiodFrozenHeat b l r τ σ F e =
      canonicalSubperiodFrozenHeat b l r τ' σ' F e := by
  unfold canonicalSubperiodFrozenHeat
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [canonicalSubperiodArmHeat, hFrozen _ _ j.property]

variable (root : Fin b.particles) (x y x' y' : Torus b.side)

/-- The split reference for the exterior joint coordinates reads only
the common midpoint. Both original permutations can be changed here. -/
theorem subperiodSplitRecordLaw_relink {l : ℝ} (hl : 0 < l) :
    subperiodSplitRecordLaw b root τ σ x y l =
      subperiodSplitRecordLaw b root τ' σ' x' y' l := by
  unfold subperiodSplitRecordLaw subperiodEndpointRecordLaw
  congr 1
  ext z : 1
  rw [subperiodEndpointRecordKernel_apply b _ _ _ _ hl, subperiodEndpointRecordKernel_apply b _ _ _ _ hl]
  rfl

include hFrozen in
/-- The complete frozen prior in the split representation is independent
of both prescribed live pins and both free assignments. -/
theorem subperiodSplitFrozenPrior_relink {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (hRoot : root ∉ F) :
    (subperiodSplitRecordLaw b root τ σ x y l ⊗ₘ
      openArmProductKernel (fun j : FrozenArm F ↦ subperiodSplitLiftedKernel b hr root τ σ x y j.val)) =
      (subperiodSplitRecordLaw b root τ' σ' x' y' l ⊗ₘ
        openArmProductKernel (fun j : FrozenArm F ↦ subperiodSplitLiftedKernel b hr root τ' σ' x' y' j.val)) := by
  rw [subperiodSplitRecordLaw_relink b τ σ τ' σ' root x y x' y' hl]
  congr 1
  ext z : 1
  change Measure.pi _ = Measure.pi _
  apply congrArg Measure.pi
  funext j
  have hTag := subperiodCanonicalAnchorTag_eq_of_frozen b τ σ τ' σ' F hFrozen j
  have hEnd := subperiodSplitMarkPosition_eq_of_ne_root b root x y x' y' z
    (fun h ↦ hRoot (h ▸ j.property)) j.val.2
  simp only [subperiodSplitLiftedKernel, Kernel.comap_apply, subperiodSplitArmPins_eq_observed, hTag, hEnd]

end
end BoseEinstein
