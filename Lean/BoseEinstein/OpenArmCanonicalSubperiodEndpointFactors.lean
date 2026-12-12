import BoseEinstein.OpenArmSubperiodFreezeEndpointLocality

/-! # Local heat and interaction factors on the closed subperiod branch -/

namespace BoseEinstein

open OpenArmFreezeContext MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The free heat of one canonical lifted arm at its own phase-zero pin. -/
def canonicalSubperiodArmHeat (b : Box) (r : ℝ) (τ σ : Equiv.Perm (Fin b.particles))
    (e : SubperiodMarkExterior b) (j : Fin b.particles × Fin 2) (x : Torus b.side) : ℝ≥0∞ :=
  freeTorusHeatKernel b.side r ((subperiodHalfAt e.2 j.2).1
    ((subperiodCanonicalAssignment τ σ j.2).symm j.1)) x

/-- The exterior heat and the frozen-arm heat are functions of the
recorded pins only. -/
def canonicalSubperiodFrozenHeat (b : Box) (l r : ℝ) (τ σ : Equiv.Perm (Fin b.particles))
    (F : Finset (Fin b.particles)) (e : SubperiodMarkedExterior b F) : ℝ≥0∞ :=
  (bridgeEndpointKernel b l (fun _ ↦ 1) (e.1.1, e.1.2.1.1) *
    bridgeEndpointKernel b l (fun _ ↦ 1) (e.1.1, e.1.2.2.1)) *
      ∏ j : FrozenArm F, canonicalSubperiodArmHeat b r τ σ e.1 j.val (e.2 ⟨j.val.1, j.property⟩)

private theorem subperiodOuterHeat_eq_product (b : Box) (l r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (z : SubperiodOuterRecord b) :
    subperiodOuterHeat b l r τ σ z =
      (bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.1.1) *
        bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.2.1)) *
          ∏ j : Fin b.particles × Fin 2, canonicalSubperiodArmHeat b r τ σ (z.1.1, z.2) j (z.1.2 j.1) := by
  let h (j : Fin b.particles × Fin 2) := canonicalSubperiodArmHeat b r τ σ (z.1.1, z.2) j (z.1.2 j.1)
  have hHalf (d : Fin 2) :
      bridgeEndpointKernel b r (fun _ ↦ 1) ((subperiodHalfAt z.2 d).1,
        relabelConfiguration b (subperiodCanonicalAssignment τ σ d) z.1.2) =
      ∏ i : Fin b.particles, h (i, d) := by
    rw [bridgeEndpointKernel_const_one_eq_prod, ← Equiv.prod_comp (subperiodCanonicalAssignment τ σ d).symm]
    simp only [h, canonicalSubperiodArmHeat, relabelConfiguration_apply, Equiv.apply_symm_apply]
  have hProd : (∏ j, h j) = (∏ i : Fin b.particles, h (i, 0)) * ∏ i : Fin b.particles, h (i, 1) := by
    rw [← Equiv.prod_comp (Equiv.prodComm (Fin 2) (Fin b.particles)), Fintype.prod_prod_type, Fin.prod_univ_two]
    rfl
  change (bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.1.1) *
    bridgeEndpointKernel b r (fun _ ↦ 1) ((subperiodHalfAt z.2 0).1,
      relabelConfiguration b (subperiodCanonicalAssignment τ σ 0) z.1.2)) *
    (bridgeEndpointKernel b l (fun _ ↦ 1) (z.1.1, z.2.2.1) *
    bridgeEndpointKernel b r (fun _ ↦ 1) ((subperiodHalfAt z.2 1).1,
      relabelConfiguration b (subperiodCanonicalAssignment τ σ 1) z.1.2)) = _
  rw [hHalf 0, hHalf 1, hProd]
  ac_rfl

/-- Every remaining free heat factor uses only the frozen exterior and
one varying mark of the actual terminal slice. -/
theorem subperiodOuterHeat_eq_frozen_mul_arms (b : Box) (l r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (e : SubperiodMarkedExterior b F) (u : UnfrozenMarkPositions b F) :
    let z := (splitSubperiodMarkExterior b F).symm (e, u)
    subperiodOuterHeat b l r τ σ z = canonicalSubperiodFrozenHeat b l r τ σ F e *
      ∏ j : RemainingArm F, canonicalSubperiodArmHeat b r τ σ e.1 j.val (u ⟨j.val.1, j.property⟩) := by
  intro z
  have hmF (i : F) : z.1.2 i.val = e.2 i := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (e.2, u) i.val = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  have hmU (i : {i : Fin b.particles // i ∉ F}) : z.1.2 i.val = u i := by
    change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
      (fun i ↦ i ∈ F)).symm (e.2, u) i.val = _
    simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
  rw [subperiodOuterHeat_eq_product]
  let h (j : Fin b.particles × Fin 2) := canonicalSubperiodArmHeat b r τ σ e.1 j (z.1.2 j.1)
  have hProd : (∏ j, h j) =
      (∏ j : FrozenArm F, h j.val) * ∏ j : RemainingArm F, h j.val :=
    (Fintype.prod_subtype_mul_prod_subtype (fun j : Fin b.particles × Fin 2 ↦ j.1 ∈ F) h).symm
  have hF : (∏ j : FrozenArm F, h j.val) =
      ∏ j : FrozenArm F, canonicalSubperiodArmHeat b r τ σ e.1 j.val (e.2 ⟨j.val.1, j.property⟩) :=
    Finset.prod_congr rfl fun j _ ↦
      congrArg (canonicalSubperiodArmHeat b r τ σ e.1 j.val) (hmF ⟨j.val.1, j.property⟩)
  have hU : (∏ j : RemainingArm F, h j.val) =
      ∏ j : RemainingArm F, canonicalSubperiodArmHeat b r τ σ e.1 j.val (u ⟨j.val.1, j.property⟩) :=
    Finset.prod_congr rfl fun j _ ↦
      congrArg (canonicalSubperiodArmHeat b r τ σ e.1 j.val) (hmU ⟨j.val.1, j.property⟩)
  change (bridgeEndpointKernel b l (fun _ ↦ 1) (e.1.1, e.1.2.1.1) *
    bridgeEndpointKernel b l (fun _ ↦ 1) (e.1.1, e.1.2.2.1)) * (∏ j, h j) = _
  rw [hProd, hF, hU, ← mul_assoc]
  rfl

/-- The exact within-window interaction factors can be read directly
from the frozen and surviving lifted trajectories. -/
def canonicalSubperiodLiftedFactor (b : Box) (v : Interaction) (r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (d : Fin 2)
    (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)))
    (frozen : FrozenArm F → CanonicalSubperiodLift b) (live : RemainingArm F → CanonicalSubperiodLift b) :
    ℝ≥0∞ :=
  let read (_ : Fin b.particles × Fin 2) (_ : Unit) (a : CanonicalSubperiodLift b) :=
    openArmPinnedSamplePath b.side r a.2
  (subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) read
    (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)).factor
      subperiodArmInterval v r j ((), frozen) live

set_option maxHeartbeats 1300000 in
theorem measurable_canonicalSubperiodLiftedFactor (b : Box) (v : Interaction) (r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (d : Fin 2)
    (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F))) :
    Measurable (fun p : (FrozenArm F → CanonicalSubperiodLift b) × (RemainingArm F → CanonicalSubperiodLift b) ↦
      canonicalSubperiodLiftedFactor b v r τ σ F d j p.1 p.2) := by
  let read (_ : Fin b.particles × Fin 2) (_ : Unit) (a : CanonicalSubperiodLift b) :=
    openArmPinnedSamplePath b.side r a.2
  let pieces := subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) read
    (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)
  let T (p : (FrozenArm F → CanonicalSubperiodLift b) × (RemainingArm F → CanonicalSubperiodLift b)) :=
    (((), p.1), p.2)
  have hT : Measurable T := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  change Measurable ((fun p : (Unit × (FrozenArm F → CanonicalSubperiodLift b)) ×
    (RemainingArm F → CanonicalSubperiodLift b) ↦ pieces.factor subperiodArmInterval v r j p.1 p.2) ∘ T)
  exact (pieces.measurable_factor subperiodArmInterval v r j).comp hT

set_option maxHeartbeats 1000000 in
/-- The actual factors in the canonical endpoint law agree with reading
the lifted trajectories alone. -/
theorem canonicalSubperiodLiftedFactor_eq (b : Box) (v : Interaction) (r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (d : Fin 2)
    (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)))
    (z : SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b))
    (y : RemainingArm F → CanonicalSubperiodLift b) :
    let read (_ : Fin b.particles × Fin 2) (_ : SubperiodOuterRecord b) (a : CanonicalSubperiodLift b) :=
      openArmPinnedSamplePath b.side r a.2
    (subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) read
      (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)).factor
        subperiodArmInterval v r j z y = canonicalSubperiodLiftedFactor b v r τ σ F d j z.2 y := by
  intro read
  let assign := subperiodCanonicalAssignment τ σ d
  let pr := subperiodArmPieces F d assign read
    (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)
  let read' (_ : Fin b.particles × Fin 2) (_ : Unit) (a : CanonicalSubperiodLift b) :=
    openArmPinnedSamplePath b.side r a.2
  let pr' := subperiodArmPieces F d assign read'
    (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)
  have hPath (i : Fin b.particles) (k : Unit) :
      pr.path i k z y = pr'.path i k ((), z.2) y := by
    by_cases hi : assign i ∈ F <;>
      simp only [pr, pr', PhysicalPieces.path, subperiodArmPieces, hi, dite_true, dite_false, read, read']
  change pr.factor subperiodArmInterval v r j z y =
    pr'.factor subperiodArmInterval v r j ((), z.2) y
  unfold PhysicalPieces.factor
  apply Finset.prod_congr rfl
  intro e _
  have hOwner : pr.comparisonOwner e = pr'.comparisonOwner e := rfl
  rw [hOwner]
  split_ifs
  · simp only [PhysicalPieces.comparison, hPath]
  · rfl

end
end BoseEinstein
