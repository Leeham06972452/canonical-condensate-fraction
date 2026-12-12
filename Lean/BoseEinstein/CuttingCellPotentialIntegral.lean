import BoseEinstein.CuttingCellInteraction

/-!
# Additivity of the potential part of the cell form

Product integration turns the intra-cell interaction terms into the
weighted sum of their local form energies.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

private theorem exists_cuttingCellPotential_bound (L : SideLength) (w : BoundedRepulsion)
    (ι : Type*) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ι → Fin 3 → ℝ, cuttingCellPotential L w X ≤ C := by
  classical
  obtain ⟨C, hC, h⟩ := w.periodize_bounded L
  let M := (1 / 2) * ((Fintype.card ι : ℝ) ^ 2 * C)
  refine ⟨M, mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hC), fun X ↦ ?_⟩
  unfold cuttingCellPotential
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, C := Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ by
      split <;> first | exact h _ | exact hC))
    _ = _ := by simp [nsmul_eq_mul, sq, mul_assoc]

private theorem integral_cellTensorWave_weighted_cellPotential {α : Type*} [Fintype α] [DecidableEq α]
    {κ : α → Type*} [∀ j, Fintype (κ j)]
    (b : Box) (w : BoundedRepulsion) (e : Fin b.particles ≃ Σ j, κ j)
    (F : ∀ j, (κ j → Fin 3 → ℝ) → ℝ) (a : α) :
    (∫ X, cuttingCellPotential b.side w (gatherCell e a X) * cellTensorWave e F X ^ 2) =
      (∫ x, cuttingCellPotential b.side w x * F a x ^ 2) *
        ∏ j ∈ Finset.univ.erase a, ∫ x, F j x ^ 2 := by
  let G (j : α) (x : κ j → Fin 3 → ℝ) :=
    if j = a then cuttingCellPotential b.side w x * F j x ^ 2 else F j x ^ 2
  have hEq (X : LiftedConfiguration b) :
      cuttingCellPotential b.side w (gatherCell e a X) * cellTensorWave e F X ^ 2 =
        ∏ j, G j (gatherCell e j X) := by
    rw [← Finset.prod_erase_mul _ _ (a := a) (Finset.mem_univ a)]
    have hEr : (∏ j ∈ Finset.univ.erase a, G j (gatherCell e j X)) =
        ∏ j ∈ Finset.univ.erase a, F j (gatherCell e j X) ^ 2 :=
      Finset.prod_congr rfl (fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj))
    rw [hEr, show G a (gatherCell e a X) = _ from ite_eq_left rfl]
    unfold cellTensorWave
    rw [← Finset.prod_pow, ← Finset.prod_erase_mul _ _ (a := a) (Finset.mem_univ a)]
    ring
  have hP : (∫ X : LiftedConfiguration b, ∏ j, G j (gatherCell e j X)) = ∏ j, ∫ x, G j x := by
    simp only [volume_pi]
    exact integral_cellGrouped_mul e volume G
  simp_rw [hEq]
  rw [hP, ← Finset.prod_erase_mul _ _ (a := a) (Finset.mem_univ a)]
  have hEr : (∏ j ∈ Finset.univ.erase a, ∫ x, G j x) =
      ∏ j ∈ Finset.univ.erase a, ∫ x, F j x ^ 2 := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [G, ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [hEr, mul_comm]
  congr 1
  simp only [G, ite_true]

set_option maxHeartbeats 650000 in
theorem integral_cellTensorWave_potential_eq {α : Type*} [Fintype α] [DecidableEq α]
    {κ : α → Type*} [∀ j, Fintype (κ j)]
    (b : Box) (w : BoundedRepulsion) (e : Fin b.particles ≃ Σ j, κ j)
    (F : ∀ j, (κ j → Fin 3 → ℝ) → ℝ) (hI : Integrable (fun X ↦ cellTensorWave e F X ^ 2))
    (hCross : ∀ X ∈ Function.support (cellTensorWave e F), ∀ i j, (e i).1 ≠ (e j).1 →
      w.range < torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j)) :
    (∫ X, (Interaction.bounded w).pairEnergy b (projectConfiguration b X) * cellTensorWave e F X ^ 2) =
      ∑ a, (∫ x, cuttingCellPotential b.side w x * F a x ^ 2) *
        ∏ j ∈ Finset.univ.erase a, ∫ x, F j x ^ 2 := by
  classical
  let G (a : α) (X : LiftedConfiguration b) :=
    cuttingCellPotential b.side w (gatherCell e a X) * cellTensorWave e F X ^ 2
  have hG (a : α) : Integrable (G a) := by
    obtain ⟨C, hC, h⟩ := exists_cuttingCellPotential_bound b.side w (κ a)
    have hU := (measurable_cuttingCellPotential b.side w).comp (gatherCell e a).continuous.measurable
    apply (hI.const_mul C).mono' (hU.aestronglyMeasurable.mul hI.aestronglyMeasurable)
    refine Filter.Eventually.of_forall (fun X ↦ ?_)
    change ‖cuttingCellPotential b.side w (gatherCell e a X) * cellTensorWave e F X ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (cuttingCellPotential_nonneg b.side w _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)
  have hEq (X : LiftedConfiguration b) :
      (Interaction.bounded w).pairEnergy b (projectConfiguration b X) * cellTensorWave e F X ^ 2 =
        ∑ a, G a X := by
    by_cases hX : cellTensorWave e F X = 0
    · simp [G, hX]
    · rw [boundedPairEnergy_eq_sum_cuttingCellPotential b w e X (hCross X hX), Finset.sum_mul]
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun a _ ↦ hG a)]
  exact Finset.sum_congr rfl (fun a _ ↦ integral_cellTensorWave_weighted_cellPotential b w e F a)

/-- Combining the kinetic form with the potential form in one separated cell tensor. -/
theorem integral_cellTensorWave_potential_eq_mul_sum {α : Type*} [Fintype α]
    {κ : α → Type*} [∀ j, Fintype (κ j)]
    (b : Box) (w : BoundedRepulsion) (e : Fin b.particles ≃ Σ j, κ j)
    (F : ∀ j, (κ j → Fin 3 → ℝ) → ℝ) (hI : Integrable (fun X ↦ cellTensorWave e F X ^ 2))
    (hCross : ∀ X ∈ Function.support (cellTensorWave e F), ∀ i j, (e i).1 ≠ (e j).1 →
      w.range < torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j))
    (hPos : ∀ j, 0 < ∫ X, F j X ^ 2) :
    (∫ X, (Interaction.bounded w).pairEnergy b (projectConfiguration b X) * cellTensorWave e F X ^ 2) =
      (∏ j, ∫ X, F j X ^ 2) * ∑ a, (∫ x, cuttingCellPotential b.side w x * F a x ^ 2) / (∫ X, F a X ^ 2) := by
  classical
  rw [integral_cellTensorWave_potential_eq b w e F hI hCross, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.prod_erase_mul _ _ (a := a) (Finset.mem_univ a)]
  field_simp [(hPos a).ne']

end
end BoseEinstein
