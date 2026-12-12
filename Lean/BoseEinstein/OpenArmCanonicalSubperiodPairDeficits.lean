import BoseEinstein.OpenArmCanonicalSubperiodEndpointFactors
import BoseEinstein.OpenArmPhysicalMutualProduct

/-! # The surviving pair graph of the canonical subperiod terminal slice -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal BigOperators

noncomputable section

namespace CanonicalSubperiodPair

variable {b : Box} (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))

abbrev Comparison := OpenArmCutComparison (b := b) (fun _ ↦ Unit)

/-- A surviving original comparison is one ordered pair of distinct
original labels whose assigned marks both remain free in this half. -/
def Live (d : Fin 2) (e : Comparison (b := b)) : Prop :=
  subperiodCanonicalAssignment τ σ d e.1 ∉ F ∧ subperiodCanonicalAssignment τ σ d e.2.1.val ∉ F

instance (d : Fin 2) (e : Comparison (b := b)) : Decidable (Live τ σ F d e) := by
  unfold Live
  infer_instance

abbrev HalfEdge (d : Fin 2) := {e : Comparison (b := b) // Live τ σ F d e}
abbrev Edge := (d : Fin 2) × HalfEdge τ σ F d

def left (e : Edge τ σ F) : RemainingArm F :=
  ⟨(subperiodCanonicalAssignment τ σ e.1 e.2.val.1, e.1), e.2.property.1⟩

def right (e : Edge τ σ F) : RemainingArm F :=
  ⟨(subperiodCanonicalAssignment τ σ e.1 e.2.val.2.1.val, e.1), e.2.property.2⟩

theorem left_ne_right (e : Edge τ σ F) : left τ σ F e ≠ right τ σ F e := by
  intro h
  exact e.2.val.2.1.property.ne ((subperiodCanonicalAssignment τ σ e.1).injective
    (congrArg (fun j : RemainingArm F ↦ j.val.1) h))

theorem left_same_half (e : Edge τ σ F) : (left τ σ F e).val.2 = e.1 := rfl

theorem right_same_half (e : Edge τ σ F) : (right τ σ F e).val.2 = e.1 := rfl

def ends (e : Edge τ σ F) : Finset (RemainingArm F) := {left τ σ F e, right τ σ F e}

theorem ends_card (e : Edge τ σ F) : (ends τ σ F e).card = 2 := by
  simp [ends, left_ne_right]

def leftEnd (e : Edge τ σ F) : ends τ σ F e := ⟨left τ σ F e, by simp [ends]⟩

def rightEnd (e : Edge τ σ F) : ends τ σ F e := ⟨right τ σ F e, by simp [ends]⟩

private def interval : OpenArmCutInterval := ⟨0, 1, zero_lt_one⟩

/-- Deficit of the exact physical comparison of the two lifted
trajectories associated with an edge. -/
def deficit (v : Interaction) (r : ℝ) (e : Edge τ σ F) (a : ends τ σ F e → CanonicalSubperiodLift b) : ℝ :=
  openArmCanonicalPairDeficit b.side v (interval.overlap interval) (interval.phase interval r)
    (openArmPinnedSamplePath b.side r (a (leftEnd τ σ F e)).2,
      openArmPinnedSamplePath b.side r (a (rightEnd τ σ F e)).2)

theorem measurable_deficit (v : Interaction) (r : ℝ) (e : Edge τ σ F) :
    Measurable (deficit τ σ F v r e) :=
  (measurable_openArmCanonicalPairDeficit b.side v (interval.isClosed_overlap interval) _).comp
    (((measurable_openArmPinnedSamplePath b.side r).comp (measurable_pi_apply (leftEnd τ σ F e)).snd).prodMk
      ((measurable_openArmPinnedSamplePath b.side r).comp (measurable_pi_apply (rightEnd τ σ F e)).snd))

theorem deficit_mem_Icc (v : Interaction) (r : ℝ) (e : Edge τ σ F)
    (a : ends τ σ F e → CanonicalSubperiodLift b) : deficit τ σ F v r e a ∈ Set.Icc (0 : ℝ) 1 :=
  openArmCanonicalPairDeficit_mem_Icc _ _ _ _ _

private def pieces (r : ℝ) (d : Fin 2) :
    PhysicalPieces (b := b) F (CanonicalSubperiodLift b) Unit (fun _ ↦ Unit) :=
  subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d)
    (fun _ _ a ↦ openArmPinnedSamplePath b.side r a.2)
    (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)

private theorem mem_mutual_iff (r : ℝ) (d : Fin 2) (e : Comparison (b := b)) :
    e ∈ (pieces τ σ F r d).mutualComparisons ↔ Live τ σ F d e := by
  classical
  have hNe : subperiodCanonicalAssignment τ σ d e.1 ≠ subperiodCanonicalAssignment τ σ d e.2.1.val :=
    (subperiodCanonicalAssignment τ σ d).injective.ne e.2.1.property.ne
  by_cases hL : subperiodCanonicalAssignment τ σ d e.1 ∈ F <;>
    by_cases hR : subperiodCanonicalAssignment τ σ d e.2.1.val ∈ F <;>
    simp [PhysicalPieces.mutualComparisons, PhysicalPieces.comparisonOwner, pieces,
      subperiodArmPieces, openArmCutComparisonOwner, Live, hL, hR, hNe] <;> rfl

private theorem comparison_eq_complement (v : Interaction) (r : ℝ) (d : Fin 2)
    (e : HalfEdge τ σ F d) (frozen : FrozenArm F → CanonicalSubperiodLift b)
    (live : RemainingArm F → CanonicalSubperiodLift b) :
    (pieces τ σ F r d).comparison subperiodArmInterval v r e.val ((), frozen) live =
      ENNReal.ofReal (1 - deficit τ σ F v r ⟨d, e⟩ (fun j ↦ live j.val)) := by
  have hL := e.property.1
  have hR := e.property.2
  simp only [PhysicalPieces.comparison, PhysicalPieces.path, pieces, subperiodArmPieces, hL, hR,
    dite_false, Sum.elim_inr, deficit, leftEnd, rightEnd, left, right, openArmCanonicalPairDeficit, sub_sub_cancel]
  rfl

theorem prod_liftedFactor_half (v : Interaction) (r : ℝ) (d : Fin 2)
    (frozen : FrozenArm F → CanonicalSubperiodLift b) (live : RemainingArm F → CanonicalSubperiodLift b) :
    (∏ a : Sym2 (RemainingArm F), canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inr a)) frozen live) =
      ∏ e : HalfEdge τ σ F d, ENNReal.ofReal (1 - deficit τ σ F v r ⟨d, e⟩ (fun j ↦ live j.val)) := by
  let P := pieces τ σ F r d
  let C := P.mutualComparisons
  let w (e : Comparison (b := b)) := P.comparison subperiodArmInterval v r e ((), frozen) live
  let E : (↑C : Type _) ≃ HalfEdge τ σ F d :=
    Equiv.subtypeEquivRight (mem_mutual_iff τ σ F r d)
  have hP : (∏ a : Sym2 (RemainingArm F), P.factor subperiodArmInterval v r (.inr (.inr a)) ((), frozen) live) =
      ∏ e ∈ C, w e := by
    convert P.prod_mutual_factors_eq_prod_mutualComparisons subperiodArmInterval v r ((), frozen) live using 1
    congr 1
    exact congrArg (@Finset.univ (Sym2 (RemainingArm F))) (Subsingleton.elim _ _)
  calc
    _ = ∏ e ∈ C, w e := hP
    _ = ∏ e : C, w e.val := (Finset.prod_coe_sort C w).symm
    _ = ∏ e : HalfEdge τ σ F d, w (E.symm e).val := (Equiv.prod_comp E.symm (fun e : C ↦ w e.val)).symm
    _ = _ := Finset.prod_congr rfl (fun e _ ↦ comparison_eq_complement τ σ F v r d e frozen live)

/-- The mutual factor in the actual frozen subperiod endpoint law is
the product of pair complements over the same-half surviving arm graph. -/
theorem prod_canonicalFactor_eq_deficits (v : Interaction) (r : ℝ)
    (z : SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b))
    (live : RemainingArm F → CanonicalSubperiodLift b) :
    let read (_ : Fin b.particles × Fin 2) (_ : SubperiodOuterRecord b) (a : CanonicalSubperiodLift b) :=
      openArmPinnedSamplePath b.side r a.2
    let factor (d : Fin 2) := (subperiodArmPieces F d (subperiodCanonicalAssignment τ σ d) read
      (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)).factor
        subperiodArmInterval v r
    ((∏ e, factor 0 (.inr (.inr e)) z live) * ∏ e, factor 1 (.inr (.inr e)) z live) =
      ∏ e : Edge τ σ F, ENNReal.ofReal (1 - deficit τ σ F v r e (fun j ↦ live j.val)) := by
  intro read factor
  have h (d : Fin 2) : (∏ e, factor d (.inr (.inr e)) z live) =
      ∏ e : HalfEdge τ σ F d, ENNReal.ofReal (1 - deficit τ σ F v r ⟨d, e⟩ (fun j ↦ live j.val)) := by
    calc
      _ = ∏ e, canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inr e)) z.2 live :=
        Finset.prod_congr rfl (fun e _ ↦ canonicalSubperiodLiftedFactor_eq b v r τ σ F d (.inr (.inr e)) z live)
      _ = _ := prod_liftedFactor_half τ σ F v r d z.2 live
  rw [h 0, h 1, Fintype.prod_sigma, Fin.prod_univ_two]

end CanonicalSubperiodPair
end
end BoseEinstein
