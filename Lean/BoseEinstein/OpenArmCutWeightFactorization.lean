import BoseEinstein.OpenArmPairWeightAggregation
import Mathlib.Data.Sym.Sym2

/-! # Frozen, individual, and mutual factors of the physical cut weight -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- Assign an elementary comparison to the frozen bath, a single arm, or
the unordered pair of distinct arms involved. An absent arm label denotes
a frozen or exterior piece. -/
def openArmCutComparisonOwner {V : Type*} [DecidableEq V] :
    Option V → Option V → Unit ⊕ (V ⊕ Sym2 V)
  | none, none => .inl ()
  | some i, none | none, some i => .inr (.inl i)
  | some i, some j => if i = j then .inr (.inl i) else .inr (.inr s(i, j))

/-- The physical comparisons partition into one frozen product, one product
per surviving arm and one product per unordered pair of surviving arms. -/
theorem prod_openArmCutComparisonOwner {T V M : Type*} [Fintype V] [DecidableEq V] [CommMonoid M]
    (s : Finset T) (left right : T → Option V) (weight : T → M) :
    let factor (j : Unit ⊕ (V ⊕ Sym2 V)) :=
      ∏ i ∈ s.filter (fun i ↦ openArmCutComparisonOwner (left i) (right i) = j), weight i
    (∏ i ∈ s, weight i) = factor (.inl ()) *
      ((∏ v : V, factor (.inr (.inl v))) * (∏ e : Sym2 V, factor (.inr (.inr e)))) := by
  classical
  intro factor
  calc
    _ = ∏ j, factor j := (Finset.prod_fiberwise_of_maps_to (t := Finset.univ)
      (fun i _ ↦ Finset.mem_univ (openArmCutComparisonOwner (left i) (right i))) weight).symm
    _ = _ := by simp only [Fintype.prod_sum_type, Fintype.prod_unique]

variable {b : Box} {P : Fin b.particles → Type*} [∀ i, Fintype (P i)]

/-- An elementary comparison of two physical pieces, ordered by the
original labels so each particle pair is counted once. -/
abbrev OpenArmCutComparison (P : Fin b.particles → Type*) :=
  Σ i : Fin b.particles, Σ j : {j : Fin b.particles // i < j}, P i × P j.val

/-- The physical factor of one elementary comparison. -/
def openArmCutComparisonWeight (interaction : Interaction) (t : ℝ) (ω : ConfigurationPath b.particles b.side)
    (cut : (i : Fin b.particles) → P i → OpenArmCutInterval) (e : OpenArmCutComparison P) : ℝ≥0∞ :=
  (cut e.1 e.2.2.1).pairFactor (cut e.2.1.val e.2.2.2) b interaction t ω e.1 e.2.1.val

/-- A physical period with a finite cut partition has the three factors used
in freezing-history disintegration. Each factor is the product of exactly
the original comparisons assigned to it. -/
theorem interactionPathWeight_eq_frozen_individual_mutual {V : Type*} [Fintype V] [DecidableEq V]
    (interaction : Interaction) {t : ℝ} (ht : 0 ≤ t) (ω : ConfigurationPath b.particles b.side)
    (cut : (i : Fin b.particles) → P i → OpenArmCutInterval) (hCover : ∀ i s, ∃! k, s ∈ (cut i k).owned)
    (owner : (i : Fin b.particles) → P i → Option V) :
    let factor (j : Unit ⊕ (V ⊕ Sym2 V)) :=
      ∏ e : OpenArmCutComparison P,
        if openArmCutComparisonOwner (owner e.1 e.2.2.1) (owner e.2.1.val e.2.2.2) = j
          then openArmCutComparisonWeight interaction t ω cut e else 1
    interactionPathWeight b interaction t ω = factor (.inl ()) *
      ((∏ v : V, factor (.inr (.inl v))) * (∏ e : Sym2 V, factor (.inr (.inr e)))) := by
  classical
  intro factor
  have hAll : interactionPathWeight b interaction t ω =
      ∏ e : OpenArmCutComparison P, openArmCutComparisonWeight interaction t ω cut e := by
    rw [interactionPathWeight_eq_prod_cutPairFactors interaction ht ω cut hCover]
    symm
    unfold OpenArmCutComparison
    simp only [Fintype.prod_sigma, Fintype.prod_prod_type, openArmCutComparisonWeight]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [Finset.subtype_univ] using Finset.prod_subtype_eq_prod_filter (s := Finset.univ)
      (p := fun j : Fin b.particles ↦ i < j)
      (fun j ↦ ∏ p : P i, ∏ q : P j, (cut i p).pairFactor (cut j q) b interaction t ω i j)
  rw [hAll, prod_openArmCutComparisonOwner Finset.univ (fun e : OpenArmCutComparison P ↦ owner e.1 e.2.2.1)
    (fun e ↦ owner e.2.1.val e.2.2.2)]
  simp only [Finset.prod_filter, factor]

end
end BoseEinstein
