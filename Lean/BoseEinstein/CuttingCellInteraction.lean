import BoseEinstein.IdealAnnulusTensorTrials
import BoseEinstein.ConfinementGeometry

/-!
# Interaction energy of separated cell tensors

The bounded potential contributes only within cells. A permutation
invariant weight can also be passed through the symmetrization of
orthogonal cell assignments.
-/

namespace BoseEinstein

open MeasureTheory Set

noncomputable section

/-- Pair energy in one cell, evaluated on the surrounding torus. -/
def cuttingCellPotential (L : SideLength) (w : BoundedRepulsion) {ι : Type*} [Fintype ι]
    (X : ι → Fin 3 → ℝ) : ℝ := by
  classical
  exact (1 / 2) * ∑ i : ι, ∑ j : ι,
    if i ≠ j then w.periodize L
      ((fun k ↦ (X i k : AddCircle L.val)) - fun k ↦ (X j k : AddCircle L.val)) else 0

theorem cuttingCellPotential_nonneg (L : SideLength) (w : BoundedRepulsion) {ι : Type*} [Fintype ι]
    (X : ι → Fin 3 → ℝ) : 0 ≤ cuttingCellPotential L w X := by
  classical
  unfold cuttingCellPotential
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ by
    split <;> first | exact w.periodize_nonneg _ _ | exact le_rfl))

theorem measurable_cuttingCellPotential (L : SideLength) (w : BoundedRepulsion)
    {ι : Type*} [Fintype ι] : Measurable (cuttingCellPotential L w : (ι → Fin 3 → ℝ) → ℝ) := by
  classical
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  by_cases hij : i = j
  · simp only [hij, ne_eq, not_true_eq_false, ite_false]
    exact measurable_const
  · simp only [hij, ne_eq, not_false_eq_true, ite_true]
    have h (i : ι) : Measurable (fun X : ι → Fin 3 → ℝ ↦ fun k ↦ (X i k : AddCircle L.val)) :=
      measurable_pi_iff.mpr (fun k ↦ AddCircle.measurable_mk'.comp
        ((measurable_pi_apply k).comp (measurable_pi_apply i)))
    exact (w.measurable_periodize L).comp ((h i).sub (h j))

set_option maxHeartbeats 650000 in
/-- Only the intra-cell interaction terms survive for separated cells. -/
theorem boundedPairEnergy_eq_sum_cuttingCellPotential {α : Type*} [Fintype α]
    {κ : α → Type*} [∀ j, Fintype (κ j)]
    (b : Box) (w : BoundedRepulsion) (e : Fin b.particles ≃ Σ j, κ j)
    (X : LiftedConfiguration b)
    (hCross : ∀ i j, (e i).1 ≠ (e j).1 →
      w.range < torusDistance b.side (projectConfiguration b X i) (projectConfiguration b X j)) :
    (Interaction.bounded w).pairEnergy b (projectConfiguration b X) =
      ∑ a, cuttingCellPotential b.side w (gatherCell e a X) := by
  classical
  let P := projectConfiguration b X
  let F (i j : Fin b.particles) := if i ≠ j then w.periodize b.side (P i - P j) else 0
  let G (a : α) (i : κ a) (d : α) (j : κ d) := F (e.symm ⟨a, i⟩) (e.symm ⟨d, j⟩)
  have h₀ : 2 * (Interaction.bounded w).pairEnergy b P = ∑ i, ∑ j, F i j :=
    twice_boundedPairEnergy b w P
  have h₁ : (∑ i, ∑ j, F i j) = ∑ a : α, ∑ i : κ a, ∑ d : α, ∑ j : κ d, G a i d j := by
    calc
      _ = ∑ i : Fin b.particles, ∑ j : Σ d, κ d, F i (e.symm j) :=
        Finset.sum_congr rfl (fun i _ ↦ (e.symm.sum_comp (F i)).symm)
      _ = ∑ i : Σ a, κ a, ∑ j : Σ d, κ d, F (e.symm i) (e.symm j) :=
        (e.symm.sum_comp (fun i ↦ ∑ j : Σ d, κ d, F i (e.symm j))).symm
      _ = _ := by
        rw [Fintype.sum_sigma' (fun (a : α) (i : κ a) ↦
          ∑ j : Σ d, κ d, F (e.symm ⟨a, i⟩) (e.symm j))]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro i _
        exact Fintype.sum_sigma' (G a i)
  have h₂ (a : α) (i : κ a) :
      (∑ d : α, ∑ j : κ d, G a i d j) = ∑ j : κ a, G a i a j := by
    rw [Finset.sum_eq_single a]
    · intro d _ hd
      apply Finset.sum_eq_zero
      intro j _
      have ha : (e (e.symm ⟨a, i⟩)).1 ≠ (e (e.symm ⟨d, j⟩)).1 := by
        simpa only [Equiv.apply_symm_apply] using hd.symm
      have h := boundedRepulsion_periodize_eq_zero_of_range_lt b.side w
        (P (e.symm ⟨a, i⟩)) (P (e.symm ⟨d, j⟩)) (hCross _ _ ha)
      simp only [G, F, h, ite_self]
    · simp
  have h₃ (a : α) : (∑ i : κ a, ∑ j : κ a, G a i a j) =
      2 * cuttingCellPotential b.side w (gatherCell e a X) := by
    unfold cuttingCellPotential
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hne : e.symm (⟨a, i⟩ : Σ a, κ a) ≠ e.symm ⟨a, j⟩ ↔ i ≠ j := by
      apply not_congr
      rw [e.symm.injective.eq_iff]
      exact ⟨fun h ↦ (Sigma.mk.inj_iff.1 h).2.eq, fun h ↦ congrArg (fun i : κ a ↦ (⟨a, i⟩ : Σ a, κ a)) h⟩
    simp only [G, F, hne, P, gatherCell_apply]
    rfl
  rw [h₁] at h₀
  simp_rw [h₂, h₃, ← Finset.mul_sum] at h₀
  linarith only [h₀]

/-- Symmetrizing disjoint cell waves preserves their squared norm against
any permutation-invariant position weight. -/
theorem integral_symmetrizeCellWave_weighted_sq {ι α : Type*} [Fintype ι] [Fintype α]
    (τ : ι → α) (C : α → Set (Fin 3 → ℝ)) (hC : Pairwise (fun a d ↦ Disjoint (C a) (C d)))
    {F U : (ι → Fin 3 → ℝ) → ℝ} (hF : Function.support F ⊆ univ.pi (fun i ↦ C (τ i)))
    (hU : ∀ (σ : Equiv.Perm ι) X, U (cellRelabel σ X) = U X)
    (hI : Integrable (fun X ↦ U X * F X ^ 2)) :
    (∫ X, U X * (symmetrizeCellWave τ F X) ^ 2) = ∫ X, U X * F X ^ 2 := by
  let G (X : ι → Fin 3 → ℝ) := U X * F X
  have hG : Function.support G ⊆ univ.pi (fun i ↦ C (τ i)) :=
    fun X hX ↦ hF ((mul_ne_zero_iff.mp hX).2)
  have hI' : Integrable (fun X ↦ F X * G X) :=
    hI.congr (Filter.Eventually.of_forall (fun X ↦ by dsimp only [G]; ring))
  have hCom (X : ι → Fin 3 → ℝ) :
      symmetrizeCellWave τ G X = U X * symmetrizeCellWave τ F X := by
    have hV (v : CellAssignment τ) : assignedCellWave G v X = U X * assignedCellWave F v X := by
      change U (cellRelabel v.representative.symm X) * F (cellRelabel v.representative.symm X) =
        U X * F (cellRelabel v.representative.symm X)
      rw [hU]
    simp only [symmetrizeCellWave, hV, ← Finset.mul_sum]
    ring
  calc
    _ = ∫ X, symmetrizeCellWave τ F X * symmetrizeCellWave τ G X := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun X ↦ ?_)
      change U X * symmetrizeCellWave τ F X ^ 2 = symmetrizeCellWave τ F X * symmetrizeCellWave τ G X
      rw [hCom]
      ring
    _ = ∫ X, F X * G X := integral_symmetrizeCellWave_mul τ C hC hF hG hI'
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun X ↦ by dsimp only [G]; ring))

theorem boundedPairEnergy_cellRelabel_invariant (b : Box) (w : BoundedRepulsion)
    (σ : Equiv.Perm (Fin b.particles)) (X : LiftedConfiguration b) :
    (Interaction.bounded w).pairEnergy b (projectConfiguration b (cellRelabel σ X)) =
      (Interaction.bounded w).pairEnergy b (projectConfiguration b X) := by
  have h : projectConfiguration b (cellRelabel σ X) =
      relabelConfiguration b σ (projectConfiguration b X) := by
    funext i k
    simp only [projectConfiguration, cellRelabel_apply, relabelConfiguration_apply]
  rw [h, Interaction.pairEnergy_relabel]

end
end BoseEinstein
