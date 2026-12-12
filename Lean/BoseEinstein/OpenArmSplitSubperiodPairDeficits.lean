import BoseEinstein.OpenArmCanonicalSubperiodPairDeficits
import BoseEinstein.OpenArmSplitSubperiodCommonRemainder

/-! # Mutual interactions in the actual split-open subperiod slice -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal BigOperators

noncomputable section

variable {b : Box} (root : Fin b.particles) (v : Interaction) (r : ℝ)
variable (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))

local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "Arm" => SubperiodSplitArm b
local notation "Survivors" => RemainingArm F → Arm

private def splitPieces (d : Fin 2) : PhysicalPieces (b := b) F Arm (SubperiodSplitRecord b root) (fun _ ↦ Unit) :=
  subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) (subperiodSplitTrajectory b root r)
    (measurable_subperiodSplitTrajectory b root r)

private theorem splitFactor_eq_liftedFactor (d : Fin 2) (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)))
    (z : Z) (u : Survivors) :
    (splitPieces root r τ σ F d).factor subperiodArmInterval v r j z u =
      canonicalSubperiodLiftedFactor b v r τ σ F d j z.2 u := by
  let P := splitPieces root r τ σ F d
  let Q : PhysicalPieces (b := b) F Arm Unit (fun _ ↦ Unit) :=
    subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d)
      (fun _ _ a ↦ openArmPinnedSamplePath b.side r a.2)
      (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)
  have hPath (i : Fin b.particles) (k : Unit) : P.path i k z u = Q.path i k ((), z.2) u := by
    by_cases hi : subperiodCanonicalAssignment τ σ d i ∈ F <;>
      simp only [P, Q, PhysicalPieces.path, splitPieces, subperiodArmPieces, hi, dite_true, dite_false,
        Sum.elim_inr, subperiodSplitTrajectory]
  change P.factor subperiodArmInterval v r j z u = Q.factor subperiodArmInterval v r j ((), z.2) u
  unfold PhysicalPieces.factor
  apply Finset.prod_congr rfl
  intro e _
  have hOwner : P.comparisonOwner e = Q.comparisonOwner e := rfl
  rw [hOwner]
  split_ifs
  · simp only [PhysicalPieces.comparison, hPath]
  · rfl

/-- This is the final mutual density in `subperiodSplitSliceLaw`. -/
def subperiodSplitMutualDensity (z : Z) (u : Survivors) : ℝ≥0∞ :=
  (∏ e : Sym2 (RemainingArm F), (splitPieces root r τ σ F 0).factor
    subperiodArmInterval v r (.inr (.inr e)) z u) *
  ∏ e : Sym2 (RemainingArm F), (splitPieces root r τ σ F 1).factor
    subperiodArmInterval v r (.inr (.inr e)) z u

/-- At fixed lifts, the split-open mutual density is the same pair product
as on the closed side and has no exterior or fixed endpoint arguments. -/
theorem subperiodSplitMutualDensity_eq_pairProduct (z : Z) (u : Survivors) :
    subperiodSplitMutualDensity root v r τ σ F z u =
      ∏ e : CanonicalSubperiodPair.Edge τ σ F,
        ENNReal.ofReal (1 - CanonicalSubperiodPair.deficit τ σ F v r e (fun j ↦ u j.val)) := by
  have h (d : Fin 2) :
      (∏ e : Sym2 (RemainingArm F), (splitPieces root r τ σ F d).factor
        subperiodArmInterval v r (.inr (.inr e)) z u) =
        ∏ e : CanonicalSubperiodPair.HalfEdge τ σ F d,
          ENNReal.ofReal (1 - CanonicalSubperiodPair.deficit τ σ F v r ⟨d, e⟩ (fun j ↦ u j.val)) := by
    calc
      _ = ∏ e : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inr e)) z.2 u :=
        Finset.prod_congr rfl fun e _ ↦ splitFactor_eq_liftedFactor root v r τ σ F d (.inr (.inr e)) z u
      _ = _ := CanonicalSubperiodPair.prod_liftedFactor_half τ σ F v r d z.2 u
  unfold subperiodSplitMutualDensity
  rw [h 0, h 1, Fintype.prod_sigma, Fin.prod_univ_two]

theorem subperiodSplitMutualDensity_eq_of_lifts (z z' : Z) (u : Survivors) :
    subperiodSplitMutualDensity root v r τ σ F z u = subperiodSplitMutualDensity root v r τ σ F z' u :=
  (subperiodSplitMutualDensity_eq_pairProduct root v r τ σ F z u).trans
    (subperiodSplitMutualDensity_eq_pairProduct root v r τ σ F z' u).symm

theorem measurable_subperiodSplitMutualDensity :
    Measurable (fun p : Z × Survivors ↦ subperiodSplitMutualDensity root v r τ σ F p.1 p.2) := by
  simp only [subperiodSplitMutualDensity_eq_pairProduct]
  exact Finset.measurable_prod _ fun e _ ↦ ENNReal.measurable_ofReal.comp
    (measurable_const.sub ((CanonicalSubperiodPair.measurable_deficit τ σ F v r e).comp
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.val).comp measurable_snd)))

section SliceLaw

variable (l : ℝ) (hr : 0 < r) (x y : Torus b.side)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (S : Finset (Fin b.particles))

/-- The actual split slice has the product survivor kernel and the exact
lift-only interaction factor on the canonical surviving pair graph. -/
theorem subperiodSplitSliceLaw_eq_withDensity_pairProduct (fill : Arm) :
    let D := subperiodSplitFreezeData b root x y r radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    subperiodSplitSliceLaw b v l hr root τ σ x y G S F fill =
      ((((subperiodSplitFrozenReference b root l hr τ σ F x y).restrict
          (G.validRecords S F D.markPosition fill)).withDensity
          (fun z ↦ subperiodSplitHeat b root τ σ x y l r z.1 *
            subperiodSplitFrozenInteraction b root r fill τ σ v l z)) ⊗ₘ
        subperiodSplitSurvivorKernel b root v τ σ F hr x y radius regularity clearance
          anchorCap visitorCap baseline S fill).withDensity
            (fun p ↦ ∏ e : CanonicalSubperiodPair.Edge τ σ F,
              ENNReal.ofReal (1 - CanonicalSubperiodPair.deficit τ σ F v r e (fun j ↦ p.2 j.val))) := by
  intro D G
  let μ := (subperiodSplitFrozenReference b root l hr τ σ F x y).restrict (G.validRecords S F D.markPosition fill)
  let H (z : Z) := subperiodSplitHeat b root τ σ x y l r z.1 * subperiodSplitFrozenInteraction b root r fill τ σ v l z
  let κ := subperiodSplitSurvivorKernel b root v τ σ F hr x y radius regularity clearance
    anchorCap visitorCap baseline S fill
  let J (p : Z × Survivors) := subperiodSplitMutualDensity root v r τ σ F p.1 p.2
  have hSlice : subperiodSplitSliceLaw b v l hr root τ σ x y G S F fill = ((μ.withDensity H) ⊗ₘ κ).withDensity J := by
    unfold subperiodSplitSliceLaw subperiodDynamicSliceLaw
    dsimp only
    congr 2
    apply congrArg μ.withDensity
    funext z
    unfold H subperiodSplitFrozenInteraction
    dsimp only
    exact mul_assoc _ _ _
  exact hSlice.trans (congrArg (((μ.withDensity H) ⊗ₘ κ).withDensity)
    (funext fun p ↦ subperiodSplitMutualDensity_eq_pairProduct root v r τ σ F p.1 p.2))

end SliceLaw

namespace CanonicalSubperiodPair

/-- A bath comparison has both of its original trajectories away from
the distinguished mark. -/
def IsBathEdge (e : Edge τ σ F) : Prop :=
  (left τ σ F e).val.1 ≠ root ∧ (right τ σ F e).val.1 ≠ root

instance (e : Edge τ σ F) : Decidable (IsBathEdge root τ σ F e) := by
  unfold IsBathEdge
  infer_instance

abbrev BathEdge := {e : Edge τ σ F // IsBathEdge root τ σ F e}

theorem ne_root_of_mem_ends (e : BathEdge root τ σ F) (j : ends τ σ F e.val) : j.val.val.1 ≠ root := by
  have h : j.val = left τ σ F e.val ∨ j.val = right τ σ F e.val := by
    simpa [ends] using j.property
  exact h.elim (fun h ↦ h ▸ e.property.1) (fun h ↦ h ▸ e.property.2)

end CanonicalSubperiodPair

open CanonicalSubperiodPair

/-- Product of the physical pair factors entirely within the surviving
bath. Its argument contains just the bath lifts. -/
def subperiodSplitBathMutualDensity (u : SubperiodSplitBathArm root F → Arm) : ℝ≥0∞ :=
  ∏ e : BathEdge root τ σ F, ENNReal.ofReal
    (1 - deficit τ σ F v r e.val (fun j ↦ u ⟨j.val, ne_root_of_mem_ends root τ σ F e j⟩))

theorem measurable_subperiodSplitBathMutualDensity :
    Measurable (subperiodSplitBathMutualDensity root v r τ σ F) :=
  Finset.measurable_prod _ fun e _ ↦ ENNReal.measurable_ofReal.comp
    (measurable_const.sub ((measurable_deficit τ σ F v r e.val).comp
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply
        (⟨j.val, ne_root_of_mem_ends root τ σ F e j⟩ : SubperiodSplitBathArm root F))))

/-- The factor removed from the bath test consists exactly of the
comparisons incident to one of the two root lifts. -/
theorem subperiodSplitMutualDensity_eq_bath_mul_root (z : Z) (u : Survivors) :
    subperiodSplitMutualDensity root v r τ σ F z u =
      subperiodSplitBathMutualDensity root v r τ σ F (fun j ↦ u j.val) *
        ∏ e : {e : Edge τ σ F // ¬ IsBathEdge root τ σ F e},
          ENNReal.ofReal (1 - deficit τ σ F v r e.val (fun j ↦ u j.val)) := by
  rw [subperiodSplitMutualDensity_eq_pairProduct]
  exact (Fintype.prod_subtype_mul_prod_subtype (IsBathEdge root τ σ F)
    (fun e ↦ ENNReal.ofReal (1 - deficit τ σ F v r e (fun j ↦ u j.val)))).symm

end
end BoseEinstein
