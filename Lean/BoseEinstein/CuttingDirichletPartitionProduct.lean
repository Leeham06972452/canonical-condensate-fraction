import BoseEinstein.CuttingComplexCellProduct
import BoseEinstein.CuttingEigenTrialApproximation
import BoseEinstein.CuttingNumberSectors

/-!
# Products of Dirichlet partition functions in a larger torus
-/

namespace BoseEinstein

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

open Classical in
set_option maxHeartbeats 1200000 in
private theorem cuttingDirichletFinite_partition_product_le {A : Type*} [Fintype A]
    (b : Box) (v : Interaction) (T : Temperature) (B : A → Box) (width : A → ℝ) (offset : A → Fin 3 → ℝ)
    (hw : ∀ j, 0 < width j)
    (e : Fin b.particles ≃ Σ j, Fin (B j).particles)
    (hChart : ∀ j x, x ∈ cuttingPlacedCube (offset j) (B j).side.val → ∀ k, 0 < x k ∧ x k < b.side.val)
    (hSize : ∀ j, (B j).side.val ≤ b.side.val / 2 ∧ (B j).side.val + confinementRange v < b.side.val)
    (hCross : ∀ j k, j ≠ k → ∀ x ∈ cuttingPlacedCube (offset j) (B j).side.val,
      ∀ y ∈ cuttingPlacedCube (offset k) (B k).side.val, confinementRange v <
        torusDistance b.side (fun i ↦ (x i : AddCircle b.side.val)) (fun i ↦ (y i : AddCircle b.side.val)))
    (s : ∀ j, Finset (CuttingDirichletIndex (B j) v (width j))) :
    (∏ j, ∑ i ∈ s j, boltzmannWeight (cuttingDirichletEnergy (B j) v (width j)) T i) ≤
      interactionPartitionFunction b v T := by
  classical
  let C (j : A) := cuttingPlacedCube (offset j) (B j).side.val
  let E (j : A) := cuttingDirichletEnergy (B j) v (width j)
  let P (ε : ℝ) := ∏ j, ∑ i ∈ s j, boltzmannWeight (fun k ↦ E j k + ε) T i
  have hDis : Pairwise (fun j k ↦ Disjoint (C j) (C k)) := by
    intro j k hjk
    apply Set.disjoint_left.2
    intro X hX hY
    have h := hCross j k hjk X hX X hY
    have h0 : torusDistance b.side (fun i ↦ (X i : AddCircle b.side.val)) (fun i ↦ (X i : AddCircle b.side.val)) = 0 := by
      simp [torusDistance]
    rw [h0] at h
    exact (not_lt_of_ge (confinementRange_pos v).le) h
  have hBound (ε : ℝ) (hε : 0 < ε) : P ε ≤ interactionPartitionFunction b v T := by
    have hS (j : A) := exists_smooth_orthonormal_cuttingDirichletTrials
      (B j) v (width j) ((↑) : ↥(s j) → CuttingDirichletIndex (B j) v (width j)) Subtype.val_injective hε
    choose f hSymm hSup hOrtho hEnergy using hS
    let F (j : A) (a : s j) := cuttingPlacedDirichletWave (B j) (f j a) (offset j)
    have hF (j : A) (a : s j) :=
      contDiff_cuttingPlacedDirichletWave (B j) (hw j) (f j a) (hSup j a) (offset j)
    have hS' (j : A) (a : s j) : Function.support (F j a) ⊆ univ.pi (fun _ ↦ C j) :=
      subset_closure.trans (tsupport_cuttingPlacedDirichletWave (B j) (hw j) (f j a) (hSup j a) (offset j))
    have hO (j : A) (a d : s j) : (∫ X, conj (F j a X) * F j d X) = if a = d then 1 else 0 := by
      rw [integral_cuttingPlacedDirichletWave_inner (B j) (hw j) (f j a) (f j d)
        (hSup j a) (hSup j d) (offset j)]
      exact orthonormal_iff_ite.1 (hOrtho j) a d
    have hHard (a : {a : ℝ // 0 < a}) (hv : v = .hardSphere a) (j : A) (q : s j)
        (X : LiftedConfiguration (B j)) (hX : X ∈ tsupport (F j q)) (i k : Fin (B j).particles) (hik : i ≠ k) :
        a.val < torusDistance b.side (fun p ↦ (X i p : AddCircle b.side.val)) (fun p ↦ (X k p : AddCircle b.side.val)) := by
      subst v
      exact cuttingPlacedDirichletWave_hardSphere_allowed (B j) b.side a (hw j) (hSize j).1
        (f j q) (hSup j q) (offset j) hX i k hik
    have hTrace := interactionPartitionFunction_ge_of_complex_cellFamilies b v T e C
      (fun j ↦ isClosed_cuttingPlacedCube (offset j) _) hDis hChart hCross F hF
      (fun j a ↦ cuttingPlacedDirichletWave_permute (B j) (f j a) (hSymm j a) (offset j)) hS' hHard
      (fun j a d ↦ by
        by_cases h : a = d
        · simpa only [ite_eq_left h] using hO j a d
        · simpa only [ite_eq_right h] using hO j a d)
    refine le_trans ?_ hTrace
    unfold P
    apply Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ Real.exp_nonneg _))
    intro j _
    rw [← Finset.sum_attach]
    change (∑ i : s j, boltzmannWeight (fun k ↦ E j k + ε) T i.val) ≤ _
    apply Finset.sum_le_sum
    intro i _
    have hK : (∑ p : Direction (B j), ∫ X, ‖fderiv ℝ (F j i) X (cellDirection p)‖ ^ 2) =
        ∑ p : Direction (B j), ‖(f j i).jet.2 p‖ ^ 2 :=
      Finset.sum_congr rfl (fun p _ ↦
        integral_cuttingPlacedDirichletWave_derivative (B j) (hw j) (f j i) (hSup j i) (offset j) p)
    have hE : cuttingEuclideanCellEnergy b.side v (F j i) ≤ quadraticEnergy (B j) v (f j i).jet := by
      cases v with
      | bounded w =>
        simp only [cuttingEuclideanCellEnergy, quadraticEnergy]
        rw [hK]
        exact add_le_add le_rfl (integral_cuttingPlacedDirichletWave_pairEnergy_le (B j) b.side w (hw j)
          (hSize j).2 (f j i) (hSup j i) (offset j))
      | hardSphere a =>
        simp only [cuttingEuclideanCellEnergy, quadraticEnergy, Interaction.pairEnergy, zero_mul, integral_zero, add_zero]
        rw [hK]
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (hE.trans (hEnergy j i).le)) T.property.le
  have hP : Continuous P := by
    apply continuous_finsetProd
    intro j _
    apply continuous_finsetSum
    intro i _
    exact Real.continuous_exp.comp ((continuous_const.add continuous_id).neg.div_const _)
  have hLimit := (hP.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := le_of_tendsto hLimit (Eventually.of_forall (fun n : ℕ ↦ hBound (1 / (n + 1 : ℝ)) (by positivity)))
  simpa only [P, add_zero] using h

/-- A finite collection of disjoint, separated translated source cubes
contributes the product of its exact Dirichlet partition functions. -/
theorem cuttingDirichlet_partition_product_le {A : Type*} [Fintype A]
    (b : Box) (v : Interaction) (T : Temperature) (B : A → Box) (width : A → ℝ) (offset : A → Fin 3 → ℝ)
    (hw : ∀ j, 0 < width j)
    (e : Fin b.particles ≃ Σ j, Fin (B j).particles)
    (hChart : ∀ j x, x ∈ cuttingPlacedCube (offset j) (B j).side.val → ∀ k, 0 < x k ∧ x k < b.side.val)
    (hSize : ∀ j, (B j).side.val ≤ b.side.val / 2 ∧ (B j).side.val + confinementRange v < b.side.val)
    (hCross : ∀ j k, j ≠ k → ∀ x ∈ cuttingPlacedCube (offset j) (B j).side.val,
      ∀ y ∈ cuttingPlacedCube (offset k) (B k).side.val, confinementRange v <
        torusDistance b.side (fun i ↦ (x i : AddCircle b.side.val)) (fun i ↦ (y i : AddCircle b.side.val))) :
    (∏ j, cuttingDirichletPartitionFunction (B j) v (width j) T) ≤ interactionPartitionFunction b v T := by
  classical
  let I (j : A) := CuttingDirichletIndex (B j) v (width j)
  let S := ∀ j, Finset (I j)
  let W (j : A) := boltzmannWeight (cuttingDirichletEnergy (B j) v (width j)) T
  have hAxis (j : A) : Tendsto (fun s : S ↦ s j) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    let s₀ : S := Function.update (fun _ ↦ ∅) j s
    filter_upwards [eventually_ge_atTop s₀] with x hx
    have hj : s₀ j ≤ x j := hx j
    simpa only [s₀, Function.update_self] using hj
  have hLimit (j : A) : Tendsto (fun s : S ↦ ∑ i ∈ s j, W j i) atTop
      (𝓝 (cuttingDirichletPartitionFunction (B j) v (width j) T)) := by
    have h := (cuttingDirichletPartitionFunction_le (B j) v (width j) T).1.hasSum
    exact h.comp (hAxis j)
  have h := tendsto_finsetProd Finset.univ (fun j _ ↦ hLimit j)
  exact le_of_tendsto h (Eventually.of_forall fun s ↦
    cuttingDirichletFinite_partition_product_le b v T B width offset hw e hChart hSize hCross s)

end
end BoseEinstein
