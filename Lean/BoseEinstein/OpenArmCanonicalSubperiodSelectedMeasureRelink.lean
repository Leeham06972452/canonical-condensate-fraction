import BoseEinstein.OpenArmCanonicalSubperiodPositionRelink
import BoseEinstein.OpenArmCanonicalSubperiodSelectionRelink

/-! # Relinking the actual selected closed endpoint measure -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open scoped ENNReal

open private canonicalSubperiodRelinkPositions_apply relink_mem_frozen_iff
  from BoseEinstein.OpenArmCanonicalSubperiodPositionRelink
open private selection_eq_of_relabel_fixed from BoseEinstein.OpenArmSplitSubperiodRecordedSelection

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles))

local notation "Pos" => Torus b.side
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F
local notation "V" => RemainingArm F

theorem measurePreserving_canonicalSubperiodRelinkPositions
    (ρ : Equiv.Perm (Fin b.particles)) (hρ : ∀ i ∈ F, ρ i = i) :
    MeasurePreserving (canonicalSubperiodRelinkPositions b F ρ hρ) (volume : Measure U) volume := by
  unfold canonicalSubperiodRelinkPositions
  exact volume_measurePreserving_piCongrLeft (fun _ ↦ Pos) _

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ τ' σ' : Equiv.Perm (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "summand" => fun a c ↦ canonicalSubperiodClosedSelectionSummand b v l hr a c F
  radius regularity clearance anchorCap visitorCap baseline fill

set_option maxHeartbeats 1300000 in
/-- Relinking both half-assignments together preserves the actual
selected joint measure after renaming the corresponding positions. -/
theorem map_canonicalSubperiodClosedSelectionSummand_relink (hl : 0 < l)
    (ρ : Equiv.Perm (Fin b.particles)) (hρ : ∀ i ∈ F, ρ i = i)
    (hFrozen : ∀ d i, i ∈ F →
      (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)
    (hArm : ∀ j : V, (subperiodRelinkArm τ σ τ' σ' j.val).1 = ρ j.val.1)
    (q : ℝ) (s : V → Bool) :
    let rename := (MeasurableEquiv.refl Obs).prodCongr (canonicalSubperiodRelinkPositions b F ρ hρ)
    let arm := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
    (((summand τ σ) q s).map rename) = (summand τ' σ') q (s ∘ arm.symm) := by
  intro rename arm
  let ν := canonicalSubperiodFrozenMarkPrior b l hr τ σ F
  let ν' := canonicalSubperiodFrozenMarkPrior b l hr τ' σ' F
  let P := canonicalSubperiodRelinkPositions b F ρ hρ
  let pair := canonicalSubperiodRemainingPair b F
  let base a c := canonicalSubperiodPhysicalEndpointBase b v l hr a c Finset.univ F radius
    regularity clearance anchorCap visitorCap baseline fill
  let cut a c := canonicalSubperiodCutoffEndpointModel b v hr a c F radius
    regularity clearance anchorCap visitorCap baseline fill
  let weight a c t (z : Obs × U) := base a c z * ENNReal.ofReal (((cut a c) z.1).selectionWeight q t z.2)
  have hPrior := subperiodMarkExteriorPrior_isFinite b hl
  have : IsFiniteMeasure ν := by dsimp [ν, canonicalSubperiodFrozenMarkPrior]; infer_instance
  have : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  have hV : MeasurePreserving rename (ν.prod volume) (ν.prod volume) :=
    (MeasurePreserving.id ν).prod (measurePreserving_canonicalSubperiodRelinkPositions b F ρ hρ)
  have hν : ν = ν' := canonicalSubperiodFrozenMarkPrior_relink b τ σ τ' σ' F hFrozen l hr
  have hWeight : Measurable (weight τ' σ' (s ∘ arm.symm)) :=
    (measurable_canonicalSubperiodPhysicalEndpointBase b v l hr τ' σ' Finset.univ F radius regularity
      clearance anchorCap visitorCap baseline fill).mul
      (measurable_canonicalSubperiodCutoffSelectionWeight b v hr τ' σ' F radius regularity clearance
        anchorCap visitorCap baseline fill q (s ∘ arm.symm)).ennreal_ofReal
  have hEq (z : Obs × U) : weight τ σ s z = weight τ' σ' (s ∘ arm.symm) (rename z) := by
    have hPin (j : V) : z.2 (pair j) = (P z.2) (pair (arm j)) := by
      have he : (pair (arm j)).val = ρ j.val.1 := hArm j
      have hi : ρ j.val.1 ∉ F := he ▸ (arm j).property
      exact ((congrArg (P z.2) (Subtype.ext he)).trans
        (canonicalSubperiodRelinkPositions_apply b F ρ hρ z.2 j.val.1 j.property hi)).symm
    have hC := canonicalSubperiodCutoffSelectionWeight_relink b v hr τ σ τ' σ' F radius regularity
      clearance anchorCap visitorCap baseline fill hFrozen z.1 z.2 (P z.2) q s (fun j _ ↦ hPin j)
    have hB := canonicalSubperiodPhysicalEndpointBase_relink b F v l hr τ σ τ' σ' hFrozen
      radius regularity clearance anchorCap visitorCap baseline fill ρ hρ hArm z.1 z.2
    change base τ σ z * ENNReal.ofReal (((cut τ σ) z.1).selectionWeight q s z.2) =
      base τ' σ' (z.1, P z.2) * ENNReal.ofReal (((cut τ' σ') z.1).selectionWeight q (s ∘ arm.symm) (P z.2))
    rw [show base τ σ z = _ from hB, ← hC]
  change ((ν.prod volume).withDensity (weight τ σ s)).map rename =
    (ν'.prod volume).withDensity (weight τ' σ' (s ∘ arm.symm))
  rw [show weight τ σ s = (weight τ' σ' (s ∘ arm.symm)) ∘ rename from funext hEq,
    map_withDensity_comp_of_preserving hV hWeight, hν]

end
end BoseEinstein
