import BoseEinstein.OpenArmCanonicalSubperiodArmRelink
import BoseEinstein.OpenArmSubperiodRelinkFrozen

/-! # Relinking the physical closed endpoint base -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal

noncomputable section

variable (b : Box) (F : Finset (Fin b.particles))

local notation "I" => Fin b.particles
local notation "X" => Torus b.side
local notation "E" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F

private theorem relink_mem_frozen_iff (ρ : Equiv.Perm I) (hρ : ∀ i ∈ F, ρ i = i) (i : I) :
    ρ i ∈ F ↔ i ∈ F := by
  constructor
  · intro hi
    have he : ρ (ρ i) = ρ i := hρ (ρ i) hi
    rwa [ρ.injective he] at hi
  · intro hi
    rwa [hρ i hi]

/-- A simultaneous relinking pushes the position of each free mark to
its new name. -/
def canonicalSubperiodRelinkPositions (ρ : Equiv.Perm I) (hρ : ∀ i ∈ F, ρ i = i) : U ≃ᵐ U :=
  MeasurableEquiv.piCongrLeft (fun _ : {i : I // i ∉ F} ↦ X)
    (ρ.subtypeEquiv fun i ↦ not_congr (relink_mem_frozen_iff b F ρ hρ i).symm)

private theorem canonicalSubperiodRelinkPositions_apply (ρ : Equiv.Perm I)
    (hρ : ∀ i ∈ F, ρ i = i) (u : U) (i : I) (hi : i ∉ F) (hi' : ρ i ∉ F) :
    canonicalSubperiodRelinkPositions b F ρ hρ u ⟨ρ i, hi'⟩ = u ⟨i, hi⟩ := by
  let names : {i : I // i ∉ F} ≃ {i : I // i ∉ F} :=
    ρ.subtypeEquiv fun i ↦ not_congr (relink_mem_frozen_iff b F ρ hρ i).symm
  change (MeasurableEquiv.piCongrLeft (fun _ : {i : I // i ∉ F} ↦ X) names) u
    (names ⟨i, hi⟩) = u ⟨i, hi⟩
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ X) names u ⟨i, hi⟩

private theorem canonicalSubperiodMarkSeparation_relink (clearance : ℝ)
    (ρ : Equiv.Perm I) (hρ : ∀ i ∈ F, ρ i = i) (e : E) (u : U) :
    (e, canonicalSubperiodRelinkPositions b F ρ hρ u) ∈ canonicalSubperiodMarkSeparation b Finset.univ F clearance ↔
      (e, u) ∈ canonicalSubperiodMarkSeparation b Finset.univ F clearance := by
  let u' := canonicalSubperiodRelinkPositions b F ρ hρ u
  let full := splitConfinedGroups (fun _ : I ↦ X) F
  let x := full.symm (u, e.1.2)
  let y := full.symm (u', e.1.2)
  have hf (i : I) : ρ i ∈ F ↔ i ∈ F := relink_mem_frozen_iff b F ρ hρ i
  have hx (i : I) : y (ρ i) = x i := by
    by_cases hi : i ∈ F
    · have hRead (w : U) : full.symm (w, e.1.2) i = e.1.2 ⟨i, hi⟩ := by
        change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ X)
          (fun i ↦ i ∈ F)).symm (e.1.2, w) i = _
        simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
      rw [hρ i hi, show y i = e.1.2 ⟨i, hi⟩ from hRead u', show x i = e.1.2 ⟨i, hi⟩ from hRead u]
    · have hRead (w : U) (i : I) (hi : i ∉ F) : full.symm (w, e.1.2) i = w ⟨i, hi⟩ := by
        change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ X)
          (fun i ↦ i ∈ F)).symm (e.1.2, w) i = _
        simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
      rw [show y (ρ i) = u' ⟨ρ i, mt (hf i).mp hi⟩ from hRead u' _ _,
        show x i = u ⟨i, hi⟩ from hRead u _ _]
      exact canonicalSubperiodRelinkPositions_apply b F ρ hρ u i hi _
  change (∀ i ∈ Finset.univ \ F, ∀ j ∈ Finset.univ, j ≠ i →
    clearance < torusDistance b.side (y i) (y j)) ↔
    (∀ i ∈ Finset.univ \ F, ∀ j ∈ Finset.univ, j ≠ i →
      clearance < torusDistance b.side (x i) (x j))
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, forall_const]
  constructor
  · intro h i hi j hj
    simpa only [hx] using h (ρ i) (mt (hf i).mp hi) (ρ j) (ρ.injective.ne hj)
  · intro h i hi j hj
    obtain ⟨i, rfl⟩ := ρ.surjective i
    obtain ⟨j, rfl⟩ := ρ.surjective j
    simpa only [hx] using h i (mt (hf i).mpr hi) j (fun he ↦ hj (congrArg ρ he))

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (τ σ τ' σ' : Equiv.Perm (Fin b.particles))
variable (hFrozen : ∀ d i, i ∈ F →
  (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : CanonicalSubperiodLift b)

local notation "base" => canonicalSubperiodPhysicalEndpointBase b v l hr
local notation "dens" => canonicalSubperiodRecordedArmDensity b v hr

include hFrozen in
private theorem canonicalSubperiodFrozenRecordWeight_relink (e : E) :
    canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e =
    canonicalSubperiodFrozenRecordWeight b v l (r := r) τ' σ' F radius regularity clearance
      anchorCap visitorCap baseline fill e := by
  unfold canonicalSubperiodFrozenRecordWeight
  apply congrArg (fun f ↦ Set.indicator _ f e)
  funext p
  rw [canonicalSubperiodFrozenHeat_relink b τ σ τ' σ' F hFrozen l r p.1]
  have hF (d : Fin 2) : canonicalSubperiodLiftedFactor b v r τ' σ' F d (.inl ()) p.2 (fun _ ↦ fill) =
      canonicalSubperiodLiftedFactor b v r τ σ F d (.inl ()) p.2 (fun _ ↦ fill) :=
    canonicalSubperiodFrozenFactor_relink τ σ τ' σ' F hFrozen v r d p.2 (fun _ ↦ fill)
  rw [hF 0, hF 1]

include hFrozen in
/-- When both halves follow one permutation of the unfrozen names, the
physical closed endpoint base is unchanged in the corresponding positions. -/
theorem canonicalSubperiodPhysicalEndpointBase_relink
    (ρ : Equiv.Perm I) (hρ : ∀ i ∈ F, ρ i = i)
    (hArm : ∀ j : RemainingArm F,
      (subperiodRelinkArm τ σ τ' σ' j.val).1 = ρ j.val.1)
    (e : E) (u : U) :
    base τ σ Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill (e, u) =
      base τ' σ' Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill
        (e, canonicalSubperiodRelinkPositions b F ρ hρ u) := by
  let p := subperiodRelinkRemainingArm τ σ τ' σ' F hFrozen
  let u' := canonicalSubperiodRelinkPositions b F ρ hρ u
  let sep := canonicalSubperiodMarkSeparation b Finset.univ F clearance
  let a := dens τ σ Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill
  let a' := dens τ' σ' Finset.univ F radius regularity clearance anchorCap visitorCap baseline fill
  have hs : (e, u') ∈ sep ↔ (e, u) ∈ sep :=
    canonicalSubperiodMarkSeparation_relink b F clearance ρ hρ e u
  have hProduct :
      (∏ j : RemainingArm F, a j (e, u (canonicalSubperiodRemainingPair b F j))) =
        ∏ j : RemainingArm F, a' j (e, u' (canonicalSubperiodRemainingPair b F j)) := by
    rw [← p.prod_comp (fun j ↦ a' j (e, u' (canonicalSubperiodRemainingPair b F j)))]
    apply Finset.prod_congr rfl
    intro j _
    have hp : u' (canonicalSubperiodRemainingPair b F (p j)) =
        u (canonicalSubperiodRemainingPair b F j) := by
      have he : (canonicalSubperiodRemainingPair b F (p j)).val = ρ j.val.1 := hArm j
      have hi' : ρ j.val.1 ∉ F := he ▸ (p j).property
      exact (congrArg u' (Subtype.ext he)).trans
        (canonicalSubperiodRelinkPositions_apply b F ρ hρ u j.val.1 j.property hi')
    rw [hp]
    exact canonicalSubperiodRecordedArmDensity_relink b v hr F radius regularity clearance
      anchorCap visitorCap baseline fill τ σ τ' σ' hFrozen e _ j
  unfold canonicalSubperiodPhysicalEndpointBase
  rw [canonicalSubperiodFrozenRecordWeight_relink b F v l τ σ τ' σ' hFrozen radius regularity
    clearance anchorCap visitorCap baseline fill e]
  change _ * sep.indicator _ (e, u) = _ * sep.indicator _ (e, u')
  by_cases hp : (e, u) ∈ sep
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hs.mpr hp)]
    exact congrArg (_ * ·) hProduct
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hs.mp hp)]

end
end BoseEinstein
