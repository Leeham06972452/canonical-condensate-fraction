import BoseEinstein.OpenArmFreezePhysicalFactors
import BoseEinstein.OpenArmSubperiodPhysicalPieces

/-! # The actual elementary edge product of a terminal branch -/
namespace BoseEinstein.OpenArmFreezeContext.PhysicalPieces

open MeasureTheory Set Classical
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

variable {b : Box} {P : Fin b.particles → Type*} [∀ i, Fintype (P i)]
variable {I A Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {F : Finset I}

private def isMutual (v : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F))) : Bool :=
  match v with | .inr (.inr _) => true | _ => false

/-- The elementary comparisons that involve two distinct surviving arms. -/
def mutualComparisons (pieces : PhysicalPieces (b := b) F A Ω P) : Finset (OpenArmCutComparison P) :=
  Finset.univ.filter fun e ↦ isMutual (pieces.comparisonOwner e)

/-- Expanding the unordered mutual factors gives exactly the original
elementary comparisons with two distinct surviving arm owners. -/
theorem prod_mutual_factors_eq_prod_mutualComparisons [Fintype I]
    (pieces : PhysicalPieces (b := b) F A Ω P)
    (cut : (i : Fin b.particles) → P i → OpenArmCutInterval) (v : Interaction) (r : ℝ)
    (z : Ω × (FrozenArm F → A)) (y : RemainingArm F → A) :
    (∏ a : Sym2 (RemainingArm F), pieces.factor cut v r (.inr (.inr a)) z y) =
      ∏ e ∈ pieces.mutualComparisons, pieces.comparison cut v r e z y := by
  let C := pieces.mutualComparisons
  have hMap (e : C) : ∃ a : Sym2 (RemainingArm F), pieces.comparisonOwner e.val = .inr (.inr a) := by
    have he : isMutual (pieces.comparisonOwner e.val) = true := (Finset.mem_filter.mp e.property).2
    cases h : pieces.comparisonOwner e.val with
    | inl _ => rw [h] at he; cases he
    | inr a => cases a with
      | inl _ => rw [h] at he; cases he
      | inr a => exact ⟨a, rfl⟩
  let f (e : C) := (hMap e).choose
  have hClass (e : C) : pieces.comparisonOwner e.val = .inr (.inr (f e)) := (hMap e).choose_spec
  calc
    _ = ∏ a : Sym2 (RemainingArm F), ∏ e : C,
        if f e = a then pieces.comparison cut v r e.val z y else 1 := by
      apply Finset.prod_congr rfl
      intro a _
      have hOwner (e : OpenArmCutComparison P) (he : e ∉ C) : pieces.comparisonOwner e ≠ .inr (.inr a) := by
        intro h
        exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp only [h, isMutual]⟩)
      unfold factor
      rw [← Finset.prod_subset (Finset.subset_univ C) (fun e _ he ↦ ite_eq_right (hOwner e he))]
      rw [← Finset.prod_coe_sort C]
      apply Finset.prod_congr rfl
      intro e _
      simp only [hClass, Sum.inr.injEq]
    _ = ∏ e : C, pieces.comparison cut v r e.val z y := by
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro e _
      exact Fintype.prod_ite_eq (f e) (fun _ ↦ pieces.comparison cut v r e.val z y)
    _ = _ := by
      change _ = ∏ e ∈ C, pieces.comparison cut v r e z y
      exact Finset.prod_coe_sort C (fun e ↦ pieces.comparison cut v r e z y)

end
end BoseEinstein.OpenArmFreezeContext.PhysicalPieces
