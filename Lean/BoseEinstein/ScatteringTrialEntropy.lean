import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic

/-!
# Entropy bound for a finite scattering trial

The spectral bound for the tilted state follows from its quadratic-form
ordering by the reference state. A rank-one test in the reference
eigenbasis reduces the logarithm bound to a scalar inequality.
-/

namespace BoseEinstein

open scoped BigOperators InnerProductSpace

noncomputable section

/-- The two orders of composition have linearly equivalent eigenspaces
at every nonzero eigenvalue. In the entropy comparison the maps are the
filtered reference square root and its adjoint. -/
def scatteringTrial_gramEigenspaceEquiv {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (A : M →ₗ[K] N) (B : N →ₗ[K] M) {μ : K} (hμ : μ ≠ 0) :
    Module.End.eigenspace (B.comp A) μ ≃ₗ[K] Module.End.eigenspace (A.comp B) μ := by
  let E := Module.End.eigenspace (B.comp A) μ
  let F := Module.End.eigenspace (A.comp B) μ
  have hE (x : E) : B (A (x : M)) = μ • (x : M) := Module.End.mem_eigenspace_iff.mp x.property
  have hF (y : F) : A (B (y : N)) = μ • (y : N) := Module.End.mem_eigenspace_iff.mp y.property
  let forward (x : E) : F := ⟨A x, Module.End.mem_eigenspace_iff.mpr (by
    change A (B (A (x : M))) = μ • A (x : M)
    rw [hE, map_smul])⟩
  let backward (y : F) : E := ⟨μ⁻¹ • B y, Module.End.mem_eigenspace_iff.mpr (by
    change B (A (μ⁻¹ • B (y : N))) = μ • (μ⁻¹ • B (y : N))
    simp only [map_smul, hF, smul_smul, inv_mul_cancel₀ hμ, mul_inv_cancel₀ hμ, one_smul])⟩
  refine
    { toFun := forward
      invFun := backward
      map_add' := ?_
      map_smul' := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro x y
    apply Subtype.ext
    exact map_add A (x : M) (y : M)
  · intro c x
    apply Subtype.ext
    exact map_smul A c (x : M)
  · intro x
    apply Subtype.ext
    change μ⁻¹ • B (A (x : M)) = (x : M)
    rw [hE, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  · intro y
    apply Subtype.ext
    change A (μ⁻¹ • B (y : N)) = (y : N)
    rw [map_smul, hF, smul_smul, inv_mul_cancel₀ hμ, one_smul]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem log_le_weighted_log_of_rankOne_le {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    {r : ℝ} (hr : 0 < r) (ψ : ι → ℂ) (hNorm : ∑ i, ‖ψ i‖ ^ 2 = 1)
    (hOrder : ∀ x : ι → ℂ,
      r * ‖∑ i, ⟪ψ i, x i⟫_ℂ‖ ^ 2 ≤ ∑ i, q i * ‖x i‖ ^ 2) :
    Real.log r ≤ ∑ i, ‖ψ i‖ ^ 2 * Real.log (q i) := by
  let w (i : ι) := ‖ψ i‖ ^ 2
  let x (i : ι) := ((q i : ℂ)⁻¹) • ψ i
  let R : ℝ := ∑ i, w i / q i
  have hInner : (∑ i, ⟪ψ i, x i⟫_ℂ) = (R : ℂ) := by
    dsimp only [R]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [x, w]
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, div_eq_mul_inv, mul_comm, Complex.ofReal_pow]
    rfl
  have hNormWeighted : (∑ i, q i * ‖x i‖ ^ 2) = R := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [x, w]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hq i)]
    field_simp [(hq i).ne']
  have h := hOrder x
  rw [hInner, hNormWeighted, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have hRatio : r * R ≤ 1 := by
    by_cases hR : 0 < R
    · apply (mul_le_mul_iff_right₀ hR).mp
      rw [mul_one]
      nlinarith only [h]
    · exact (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hR)).trans zero_le_one
  have hLog : (∑ i, w i * (Real.log r - Real.log (q i))) ≤
      ∑ i, w i * (r / q i - 1) := by
    apply Finset.sum_le_sum
    intro i _
    rw [← Real.log_div hr.ne' (hq i).ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr (hq i))) (sq_nonneg _)
  change (∑ i, w i) = 1 at hNorm
  simp_rw [mul_sub] at hLog
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hNorm, one_mul, Finset.sum_sub_distrib] at hLog
  simp only [mul_one, hNorm] at hLog
  have hRecip : (∑ i, w i * (r / q i)) = r * R := by
    unfold R
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hRecip] at hLog
  linarith only [hLog, hRatio]

/-- If a finite positive operator with eigenvalues `r` and normalized
eigenvectors `ψ` is bounded by the diagonal operator of `q`, then its
logarithmic spectral sum is bounded by the diagonal trace against `log q`.
The bounds apply to the unnormalized weights or after a common scaling. -/
theorem scatteringTrial_spectral_log_le_diagonal_log {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) (ψ : κ → ι → ℂ) (hNorm : ∀ j, ∑ i, ‖ψ j i‖ ^ 2 = 1)
    (hOrder : ∀ x : ι → ℂ,
      (∑ j, r j * ‖∑ i, ⟪ψ j i, x i⟫_ℂ‖ ^ 2) ≤ ∑ i, q i * ‖x i‖ ^ 2) :
    (∑ j, r j * Real.log (r j)) ≤
      ∑ i, (∑ j, r j * ‖ψ j i‖ ^ 2) * Real.log (q i) := by
  have hLocal (j : κ) : r j * Real.log (r j) ≤
      r j * ∑ i, ‖ψ j i‖ ^ 2 * Real.log (q i) := by
    by_cases hj : 0 < r j
    · apply mul_le_mul_of_nonneg_left _ (hr j)
      apply log_le_weighted_log_of_rankOne_le hq hj (ψ j) (hNorm j)
      intro x
      exact (Finset.single_le_sum (f := fun k ↦ r k * ‖∑ i, ⟪ψ k i, x i⟫_ℂ‖ ^ 2)
        (fun k _ ↦ mul_nonneg (hr k) (sq_nonneg _)) (Finset.mem_univ j)).trans (hOrder x)
    · have hj₀ := le_antisymm (le_of_not_gt hj) (hr j)
      simp [hj₀]
  refine (Finset.sum_le_sum (fun j _ ↦ hLocal j)).trans_eq ?_
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]

/-- The bound for the normalized logarithmic spectral sum with a Gibbs
reference of logarithmic partition function `P` and energy `ε`. -/
theorem scatteringTrial_entropy_le_reference_energy {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    {r : κ → ℝ} (hr : ∀ j, 0 ≤ r j) (ψ : κ → ι → ℂ) (hNorm : ∀ j, ∑ i, ‖ψ j i‖ ^ 2 = 1)
    (hOrder : ∀ x : ι → ℂ,
      (∑ j, r j * ‖∑ i, ⟪ψ j i, x i⟫_ℂ‖ ^ 2) ≤ ∑ i, q i * ‖x i‖ ^ 2)
    {β Z : ℝ} (hβ : 0 < β) (hZ : 0 < Z) (hMass : ∑ j, r j = Z)
    (ε : ι → ℝ) (P : ℝ) (hLog : ∀ i, Real.log (q i) = -β * ε i - P) :
    (∑ j, r j / Z * Real.log (r j / Z)) / β ≤
      -(P + Real.log Z) / β - ∑ i, (∑ j, r j / Z * ‖ψ j i‖ ^ 2) * ε i := by
  let d (i : ι) := ∑ j, r j / Z * ‖ψ j i‖ ^ 2
  have hMass' : (∑ i, d i) = 1 := by
    dsimp only [d]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hNorm, mul_one]
    rw [← Finset.sum_div, hMass, div_self hZ.ne']
  have hOrder' (x : ι → ℂ) :
      (∑ j, r j / Z * ‖∑ i, ⟪ψ j i, x i⟫_ℂ‖ ^ 2) ≤ ∑ i, q i / Z * ‖x i‖ ^ 2 := by
    simpa only [div_mul_eq_mul_div, Finset.sum_div] using div_le_div_of_nonneg_right (hOrder x) hZ.le
  have hEnt := scatteringTrial_spectral_log_le_diagonal_log
    (fun i ↦ div_pos (hq i) hZ) (fun j ↦ div_nonneg (hr j) hZ.le) ψ hNorm hOrder'
  change (∑ j, r j / Z * Real.log (r j / Z)) ≤ ∑ i, d i * Real.log (q i / Z) at hEnt
  have hLog' (i : ι) : Real.log (q i / Z) = -β * ε i - (P + Real.log Z) := by
    rw [Real.log_div (hq i).ne' hZ.ne', hLog]
    ring
  simp_rw [hLog', mul_sub] at hEnt
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hMass', one_mul] at hEnt
  have hEnergy : (∑ i, d i * (-β * ε i)) = -β * (∑ i, d i * ε i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hEnergy] at hEnt
  change (∑ j, r j / Z * Real.log (r j / Z)) / β ≤ -(P + Real.log Z) / β - ∑ i, d i * ε i
  apply (div_le_iff₀ hβ).mpr
  rw [sub_mul, div_mul_cancel₀ _ hβ.ne']
  linarith only [hEnt]

end
end BoseEinstein
