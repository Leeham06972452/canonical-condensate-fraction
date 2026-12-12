import BoseEinstein.DeletionTransportRetainedConditional
import BoseEinstein.DeletionTransportRouteTilts
import BoseEinstein.DeletionTransportEndpoint

/-! # The surviving Gibbs weight after either route deletion -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I]

/-- The hard exclusion Gibbs weight on all distinct pairs. -/
def deletionCompleteGibbsWeight (bad : X → X → Prop) [DecidableRel bad]
    (f : I → X → ℝ) (u : I → X) : ℝ :=
  deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2)
    f (fun x y ↦ if bad x y then 0 else 1) u

theorem deletionCompleteGibbsWeight_eq_indicator (bad : X → X → Prop) [DecidableRel bad]
    (f : I → X → ℝ) (u : I → X) :
    deletionCompleteGibbsWeight bad f u =
      (if ∀ i j, i ≠ j → ¬ bad (u i) (u j) then ∏ i, f i (u i) else 0) :=
  deletionPositionGibbsWeight_complete_eq_indicator bad f u

/-- A deleted coordinate must avoid every position that remains. -/
def deletionRouteEndpointAllowed {m : ℕ} (bad : X → X → Prop) (y : Fin m → X) : Set X :=
  {z | ∀ i, ¬ bad z (y i)}

private theorem deletionCompleteGibbsWeight_cons {m : ℕ}
    (bad : X → X → Prop) [DecidableRel bad] (hSymm : ∀ x y, bad x y ↔ bad y x)
    (f : Fin (m + 1) → X → ℝ) (y : Fin m → X) (z : X) :
    deletionCompleteGibbsWeight bad f (Fin.cons z y) =
      deletionCompleteGibbsWeight bad (fun i ↦ f i.succ) y *
        (deletionRouteEndpointAllowed bad y).indicator (f 0) z := by
  classical
  have hSplit : (∀ i j : Fin (m + 1), i ≠ j → ¬ bad
      (Fin.cons (α := fun _ ↦ X) z y i) (Fin.cons (α := fun _ ↦ X) z y j)) ↔
      (∀ i j : Fin m, i ≠ j → ¬ bad (y i) (y j)) ∧ z ∈ deletionRouteEndpointAllowed bad y := by
    constructor
    · intro h
      exact ⟨fun i j hij ↦ by simpa using h i.succ j.succ (fun he ↦ hij (Fin.succ_inj.mp he)),
        fun i ↦ by simpa using h 0 i.succ i.succ_ne_zero.symm⟩
    · rintro ⟨h, hz⟩ i j
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · refine Fin.cases ?_ (fun j _ ↦ ?_) j
        · exact fun hne ↦ (hne rfl).elim
        · simpa using hz j
      · refine Fin.cases ?_ (fun j hne ↦ ?_) j
        · intro _
          simpa using ((hSymm (y i) z).not.mpr (hz i))
        · simpa using h i j (fun he ↦ hne (congrArg Fin.succ he))
  simp only [deletionCompleteGibbsWeight_eq_indicator, hSplit]
  have hp := Fin.prod_univ_succ (fun i : Fin (m + 1) ↦ f i (Fin.cons (α := fun _ ↦ X) z y i))
  simp only [Fin.cons_zero, Fin.cons_succ] at hp
  rw [hp]
  by_cases h : ∀ i j : Fin m, i ≠ j → ¬ bad (y i) (y j)
  · by_cases hz : z ∈ deletionRouteEndpointAllowed bad y
    · simp [hz, mul_comm]
    · simp [hz]
  · simp [h]

private theorem deletionCompleteGibbsWeight_snoc {m : ℕ}
    (bad : X → X → Prop) [DecidableRel bad] (hSymm : ∀ x y, bad x y ↔ bad y x)
    (f : Fin (m + 1) → X → ℝ) (y : Fin m → X) (z : X) :
    deletionCompleteGibbsWeight bad f (Fin.snoc y z) =
      deletionCompleteGibbsWeight bad (fun i ↦ f i.castSucc) y *
        (deletionRouteEndpointAllowed bad y).indicator (f (Fin.last m)) z := by
  classical
  have hSplit : (∀ i j : Fin (m + 1), i ≠ j → ¬ bad
      (Fin.snoc (α := fun _ ↦ X) y z i) (Fin.snoc (α := fun _ ↦ X) y z j)) ↔
      (∀ i j : Fin m, i ≠ j → ¬ bad (y i) (y j)) ∧ z ∈ deletionRouteEndpointAllowed bad y := by
    constructor
    · intro h
      exact ⟨fun i j hij ↦ by simpa using h i.castSucc j.castSucc (fun he ↦ hij (Fin.castSucc_inj.mp he)),
        fun i ↦ by simpa using h (Fin.last m) i.castSucc i.castSucc_ne_last.symm⟩
    · rintro ⟨h, hz⟩ i j
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · refine Fin.lastCases ?_ (fun j _ ↦ ?_) j
        · exact fun hne ↦ (hne rfl).elim
        · simpa using hz j
      · refine Fin.lastCases ?_ (fun j hne ↦ ?_) j
        · intro _
          simpa using ((hSymm (y i) z).not.mpr (hz i))
        · simpa using h i j (fun he ↦ hne (congrArg Fin.castSucc he))
  simp only [deletionCompleteGibbsWeight_eq_indicator, hSplit]
  have hp := Fin.prod_univ_castSucc (fun i : Fin (m + 1) ↦ f i (Fin.snoc (α := fun _ ↦ X) y z i))
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hp
  rw [hp]
  by_cases h : ∀ i j : Fin m, i ≠ j → ¬ bad (y i) (y j)
  · by_cases hz : z ∈ deletionRouteEndpointAllowed bad y
    · simp [hz]
    · simp [hz]
  · simp [h]

variable {A : Type*}

/-- In Change 1, deletion of the initial label leaves the product of the
edge targets with the full mutual exclusion of the surviving positions. -/
theorem deletionRouteChange1_weight_cons {m : ℕ}
    (bad : X → X → Prop) [DecidableRel bad] (hSymm : ∀ x y, bad x y ↔ bad y x)
    (mark : Fin (m + 1) ↪ A) (f : A → X → ℝ) (g : Fin m → X → ℝ)
    (fixed : Set X) (y : Fin m → X) (z : X) :
    deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (deletionRouteChange1 mark f g (mark i)))
        (Fin.cons z y) =
      deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i)) y *
        (deletionRouteEndpointAllowed bad y).indicator (fixed.indicator (f (mark 0))) z := by
  rw [deletionCompleteGibbsWeight_cons bad hSymm]
  simp_rw [deletionRouteChange1_succ, deletionRouteChange1_initial]

/-- Change 2 leaves exactly the same surviving weight in the edge slots. -/
theorem deletionRouteChange2_weight_snoc {m : ℕ}
    (bad : X → X → Prop) [DecidableRel bad] (hSymm : ∀ x y, bad x y ↔ bad y x)
    (mark : Fin (m + 1) ↪ A) (f : A → X → ℝ) (g : Fin m → X → ℝ)
    (fixed : Set X) (y : Fin m → X) (z : X) :
    deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (deletionRouteChange2 mark f g (mark i)))
        (Fin.snoc y z) =
      deletionCompleteGibbsWeight bad (fun i ↦ fixed.indicator (g i)) y *
        (deletionRouteEndpointAllowed bad y).indicator (fixed.indicator (f (mark (Fin.last m)))) z := by
  rw [deletionCompleteGibbsWeight_snoc bad hSymm]
  simp_rw [deletionRouteChange2_castSucc, deletionRouteChange2_final]

end
end BoseEinstein
