import BoseEinstein.ColdGraphEndpointSum

/-! # Weighted multiplicities at a fixed ordered bath-length profile -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {m k : ℕ}

/-- The ordered string slots use exactly the sum of the lengths at the
individual bath labels. -/
theorem coldGraph_card_stringSlots (l : Fin m → Fin (k + 1)) :
    Fintype.card (Σ j : Fin m, Fin (l j).val) = ∑ j, (l j).val := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem coldGraph_card_closedComplement (l : Fin m → Fin (k + 1))
    (o : (Σ j : Fin m, Fin (l j).val) ↪ Fin k) :
    (by classical exact Fintype.card {i : Fin k // i ∉ Set.range o}) = k - ∑ j, (l j).val := by
  classical
  change Fintype.card ↑((Set.range o)ᶜ) = _
  rw [Fintype.card_compl_set, Fintype.card_fin, Fintype.card_range, coldGraph_card_stringSlots]

/-- The normalized physical ring contribution with exactly the stated
number of closed marks. -/
def coldGraphClosedRingCoefficient {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (U : X × X → ℝ≥0∞) (r : ℕ) : ℝ≥0∞ :=
  (∑ σ : Equiv.Perm (Fin r),
    ∫⁻ x : Fin r → X, ∏ i, U (x i, x (σ i)) ∂Measure.pi (fun _ : Fin r ↦ μ)) /
    (r.factorial : ℝ≥0∞)

private theorem lintegral_closedRing_rename {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (U : X × X → ℝ≥0∞) (e : ι ≃ κ) (σ : Equiv.Perm ι) :
    (∫⁻ x : κ → X, ∏ i, U (x i, x ((e.permCongr σ) i)) ∂Measure.pi (fun _ : κ ↦ μ)) =
      ∫⁻ x : ι → X, ∏ i, U (x i, x (σ i)) ∂Measure.pi (fun _ : ι ↦ μ) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ ↦ X) e
  have hE := measurePreserving_piCongrLeft (fun _ : κ ↦ μ) e
  let F (x : κ → X) := ∏ i, U (x i, x (e.permCongr σ i))
  change (∫⁻ x, F x ∂Measure.pi (fun _ : κ ↦ μ)) = _
  rw [← hE.lintegral_comp_emb E.measurableEmbedding F]
  apply lintegral_congr
  intro x
  unfold F
  rw [← e.prod_comp]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- A fixed complement can be numbered canonically for summation. No
individual component weight depends on the particular numbering. -/
theorem coldGraph_sum_closedLabels_eq_numbered {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (U : X × X → ℝ≥0∞) (l : Fin m → Fin (k + 1))
    (o : (Σ j : Fin m, Fin (l j).val) ↪ Fin k) :
    (by
      classical
      let C := {i : Fin k // i ∉ Set.range o}
      exact ∑ σ : Equiv.Perm C,
        ∫⁻ x : C → X, ∏ i, U (x i, x (σ i)) ∂Measure.pi (fun _ : C ↦ μ)) =
      ∑ σ : Equiv.Perm (Fin (k - ∑ j, (l j).val)),
        ∫⁻ x : Fin (k - ∑ j, (l j).val) → X, ∏ i, U (x i, x (σ i))
          ∂Measure.pi (fun _ : Fin (k - ∑ j, (l j).val) ↦ μ) := by
  classical
  let C := {i : Fin k // i ∉ Set.range o}
  let r := k - ∑ j, (l j).val
  let E : Fin r ≃ C := (Fintype.equivFinOfCardEq (coldGraph_card_closedComplement l o)).symm
  let V (σ : Equiv.Perm C) := ∫⁻ x : C → X, ∏ i, U (x i, x (σ i)) ∂Measure.pi (fun _ : C ↦ μ)
  change (∑ σ : Equiv.Perm C, V σ) = _
  rw [← E.permCongr.sum_comp V]
  exact Finset.sum_congr rfl fun σ _ ↦ lintegral_closedRing_rename μ U E σ

set_option maxHeartbeats 1500000 in
/-- Summing over the labelled ordered open assignments and the physical
closed permutations leaves precisely the normalized closed coefficient.
The fixed bath-label weight receives no additional multiplicity. -/
theorem coldGraph_sum_fixedProfile_div_factorial {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (U : X × X → ℝ≥0∞) (l : Fin m → Fin (k + 1)) (W : ℝ≥0∞)
    (hl : (∑ j, (l j).val) ≤ k) :
    (by
      classical
      exact (∑ o : (Σ j : Fin m, Fin (l j).val) ↪ Fin k,
        W * (∑ σ : Equiv.Perm {i : Fin k // i ∉ Set.range o},
          ∫⁻ x : {i : Fin k // i ∉ Set.range o} → X, ∏ i, U (x i, x (σ i))
            ∂Measure.pi (fun _ : {i : Fin k // i ∉ Set.range o} ↦ μ))) / (k.factorial : ℝ≥0∞)) =
      W * coldGraphClosedRingCoefficient μ U (k - ∑ j, (l j).val) := by
  classical
  let S := Σ j : Fin m, Fin (l j).val
  let s := ∑ j, (l j).val
  let r := k - s
  let G := ∑ σ : Equiv.Perm (Fin r),
    ∫⁻ x : Fin r → X, ∏ i, U (x i, x (σ i)) ∂Measure.pi (fun _ : Fin r ↦ μ)
  have hCard : Fintype.card (S ↪ Fin k) = k.descFactorial s :=
    coldGraphStringSlotAssignments_card (k := k) (fun j ↦ (l j).val)
  have hFactorial : r.factorial * k.descFactorial s = k.factorial := Nat.factorial_mul_descFactorial hl
  have hFact : (r.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hOpenNat : k.descFactorial s ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hFactorial
    exact Nat.factorial_ne_zero k hFactorial.symm
  have hOpen : (k.descFactorial s : ℝ≥0∞) ≠ 0 := by exact_mod_cast hOpenNat
  have hFactENN : (r.factorial : ℝ≥0∞) * (k.descFactorial s : ℝ≥0∞) = (k.factorial : ℝ≥0∞) := by
    exact_mod_cast hFactorial
  have hSum := coldGraph_sum_closedLabels_eq_numbered (k := k) μ U l
  calc
    _ = (∑ _o : S ↪ Fin k, W * G) / (k.factorial : ℝ≥0∞) := by
      apply congrArg (· / (k.factorial : ℝ≥0∞))
      exact Finset.sum_congr rfl (fun o _ ↦ congrArg (W * ·) (hSum o))
    _ = _ := by
      change (∑ _o : S ↪ Fin k, W * G) / (k.factorial : ℝ≥0∞) =
        W * (G / (r.factorial : ℝ≥0∞))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard, ← hFactENN, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (.inl hFact) (.inl (ENNReal.natCast_ne_top _))]
      calc
        _ = ((k.descFactorial s : ℝ≥0∞) * (k.descFactorial s : ℝ≥0∞)⁻¹) *
              (W * (G * (r.factorial : ℝ≥0∞)⁻¹)) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hOpen (ENNReal.natCast_ne_top _), one_mul]

/-- Infeasible ordered profiles have no labelled slot assignments. -/
theorem coldGraph_isEmpty_stringAssignments (l : Fin m → Fin (k + 1)) (h : k < ∑ j, (l j).val) :
    IsEmpty ((Σ j : Fin m, Fin (l j).val) ↪ Fin k) := by
  refine ⟨fun o ↦ (Nat.not_le_of_lt h) ?_⟩
  have hle := Fintype.card_le_of_injective o o.injective
  rwa [coldGraph_card_stringSlots, Fintype.card_fin] at hle

end
end BoseEinstein.MarkedSegment
