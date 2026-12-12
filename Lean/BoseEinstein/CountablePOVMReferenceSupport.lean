import BoseEinstein.CountableQuantumPOVM

/-!
# A strictly positive spectral reference sees every nonzero outcome
-/

namespace BoseEinstein

open scoped BigOperators InnerProductSpace

noncomputable section

open private finitePOVMObservable_apply from BoseEinstein.LocalQuantumMeasurementEntropyPOVM
open private summable_spectralPOVMWeight from BoseEinstein.CountableQuantumPOVM

/-- A positive complete reference spectrum has positive mass on every POVM
cell with positive incident mass. This uses completeness of the ideal basis
and allows any spectral representation of the incident state. -/
theorem spectralPOVMWeight_pos_of_pos {H X I J : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype X]
    (A : X → H →L[ℂ] H)
    (hOne : ∑ x, (A x).toLinearMap = LinearMap.id)
    (hPos : ∀ x v, 0 ≤ (⟪v, A x v⟫_ℂ).re)
    (hSymm : ∀ x, (A x).toLinearMap.IsSymmetric)
    (e : I → H) (f : HilbertBasis J ℂ H) (r : I → ℝ) (s : J → ℝ)
    (hs : ∀ j, 0 < s j) (hS : Summable s) (x : X)
    (hx : 0 < spectralPOVMWeight (A x) e r) :
    0 < spectralPOVMWeight (A x) f s := by
  classical
  by_contra! h
  have hf (j : J) : (⟪f j, A x (f j)⟫_ℂ).re = 0 := by
    apply le_antisymm _ (hPos x (f j))
    apply nonpos_of_mul_nonpos_left _ (hs j)
    rw [mul_comm]
    exact (le_hasSum (summable_spectralPOVMWeight (A x) f s (fun j ↦ (hs j).le)
      hS f.orthonormal.norm_eq_one).hasSum j
      (fun k _ ↦ mul_nonneg (hs k).le (hPos x (f k)))).trans h
  let z (y : X) : ℝ := if y = x then 1 else 0
  have hz (v : H) : finitePOVMObservable (fun y ↦ (A y).toLinearMap) z v = A x v := by
    rw [finitePOVMObservable_apply]
    simp [z]
  have hf' (j : J) : A x (f j) = 0 := by
    have hBound := norm_sq_finitePOVMObservable_le (fun y ↦ (A y).toLinearMap) hOne hPos
      (fun y v w ↦ hSymm y v w) z (f j)
    rw [hz] at hBound
    have hRHS : (∑ y, z y ^ 2 * (⟪f j, A y (f j)⟫_ℂ).re) = 0 := by
      calc
        _ = ∑ y, if y = x then (⟪f j, A y (f j)⟫_ℂ).re else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : y = x <;> simp [z, hy]
        _ = 0 := by simp [hf j]
    change ‖A x (f j)‖ ^ 2 ≤ (∑ y, z y ^ 2 * (⟪f j, A y (f j)⟫_ℂ).re) at hBound
    rw [hRHS] at hBound
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hBound (sq_nonneg _)))
  have hAv (v : H) : A x v = 0 := by
    have hMap := (A x).hasSum (f.hasSum_repr v)
    simp only [map_smul, hf', smul_zero] at hMap
    exact hMap.unique (hasSum_zero : HasSum (fun _ : J ↦ (0 : H)) 0)
  simp [spectralPOVMWeight, hAv] at hx

end
end BoseEinstein
