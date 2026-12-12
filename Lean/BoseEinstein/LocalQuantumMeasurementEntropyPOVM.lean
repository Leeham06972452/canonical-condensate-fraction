import BoseEinstein.LocalQuantumMeasurementEntropy

/-!
# Finite positive-operator-valued measurements

The lift of a real function of the outcome is its POVM observable, evaluated
between the two spectral bases. Positivity and the resolution of the
identity control the squared norm of this lift.
-/

namespace BoseEinstein

open scoped BigOperators InnerProductSpace

variable {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem sum_inner_re_right (v : H) (f : X → H) :
    (∑ x, (⟪v, f x⟫_ℂ).re) = (⟪v, ∑ x, f x⟫_ℂ).re := by
  rw [inner_sum]
  exact (map_sum Complex.reCLM (fun x ↦ ⟪v, f x⟫_ℂ) Finset.univ).symm

/-- The observable obtained by weighting the effects of a finite POVM. -/
noncomputable def finitePOVMObservable (A : X → H →ₗ[ℂ] H) (z : X → ℝ) : H →ₗ[ℂ] H :=
  ∑ x, (z x : ℂ) • A x

private theorem finitePOVMObservable_apply (A : X → H →ₗ[ℂ] H) (z : X → ℝ) (v : H) :
    finitePOVMObservable A z v = ∑ x, (z x : ℂ) • A x v := by
  simp only [finitePOVMObservable, LinearMap.sum_apply, LinearMap.smul_apply]

private theorem finitePOVMObservable_symmetric (A : X → H →ₗ[ℂ] H)
    (hSymm : ∀ x v w, ⟪A x v, w⟫_ℂ = ⟪v, A x w⟫_ℂ) (z : X → ℝ) (v w : H) :
    ⟪finitePOVMObservable A z v, w⟫_ℂ = ⟪v, finitePOVMObservable A z w⟫_ℂ := by
  simp only [finitePOVMObservable_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, hSymm]

private theorem finitePOVMObservable_inner_re (A : X → H →ₗ[ℂ] H) (z : X → ℝ) (v w : H) :
    (⟪v, finitePOVMObservable A z w⟫_ℂ).re = ∑ x, z x * (⟪v, A x w⟫_ℂ).re := by
  rw [finitePOVMObservable_apply, ← sum_inner_re_right]
  simp only [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The squared norm of the lifted observable is bounded by the POVM
average of the squared outcome function. -/
theorem norm_sq_finitePOVMObservable_le (A : X → H →ₗ[ℂ] H)
    (hOne : ∑ x, A x = LinearMap.id)
    (hPos : ∀ x v, 0 ≤ (⟪v, A x v⟫_ℂ).re)
    (hSymm : ∀ x v w, ⟪A x v, w⟫_ℂ = ⟪v, A x w⟫_ℂ) (z : X → ℝ) (v : H) :
    ‖finitePOVMObservable A z v‖ ^ 2 ≤ ∑ x, z x ^ 2 * (⟪v, A x v⟫_ℂ).re := by
  let w := finitePOVMObservable A z v
  have hsumA (u : H) : ∑ x, A x u = u := by
    rw [← LinearMap.sum_apply, hOne, LinearMap.id_apply]
  have hcross (x : X) : (⟪v, A x w⟫_ℂ).re = (⟪w, A x v⟫_ℂ).re := by
    rw [← hSymm]
    exact inner_re_symm (𝕜 := ℂ) _ _
  have hExpansion (x : X) :
      (⟪(z x : ℂ) • v - w, A x ((z x : ℂ) • v - w)⟫_ℂ).re =
        z x ^ 2 * (⟪v, A x v⟫_ℂ).re - 2 * (z x * (⟪w, A x v⟫_ℂ).re) +
          (⟪w, A x w⟫_ℂ).re := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hcross]
    ring
  have hsum := Finset.sum_nonneg (s := Finset.univ)
    (fun x _ ↦ hPos x ((z x : ℂ) • v - w))
  simp_rw [hExpansion] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← finitePOVMObservable_inner_re A z w v, sum_inner_re_right, hsumA] at hsum
  change 0 ≤ (∑ x, z x ^ 2 * (⟪v, A x v⟫_ℂ).re) - 2 * (⟪w, w⟫_ℂ).re +
    (⟪w, w⟫_ℂ).re at hsum
  change ‖w‖ ^ 2 ≤ _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (⟪w, w⟫_ℂ).re ≤ _
  linarith only [hsum]

/-- The probability weight of an effect in a state given by a spectral basis
and its eigenvalues. -/
noncomputable def finitePOVMWeight {I : Type*} [Fintype I] (A : H →ₗ[ℂ] H)
    (e : OrthonormalBasis I ℂ H) (r : I → ℝ) : ℝ :=
  ∑ i, r i * (⟪e i, A (e i)⟫_ℂ).re

private theorem finitePOVMWeight_mul_sum {I : Type*} [Fintype I]
    (A : X → H →ₗ[ℂ] H) (e : OrthonormalBasis I ℂ H) (r : I → ℝ) (z : X → ℝ) :
    (∑ x, finitePOVMWeight (A x) e r * z x) =
      ∑ i, r i * (⟪e i, finitePOVMObservable A z (e i)⟫_ℂ).re := by
  simp only [finitePOVMWeight, Finset.sum_mul, finitePOVMObservable_inner_re, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem finitePOVMWeight_total {I : Type*} [Fintype I]
    (A : X → H →ₗ[ℂ] H) (hOne : ∑ x, A x = LinearMap.id)
    (e : OrthonormalBasis I ℂ H) (r : I → ℝ) :
    (∑ x, finitePOVMWeight (A x) e r) = ∑ i, r i := by
  simp only [finitePOVMWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hNorm : (⟪e i, e i⟫_ℂ).re = ‖e i‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [← Finset.mul_sum, sum_inner_re_right, ← LinearMap.sum_apply, hOne,
    LinearMap.id_apply, hNorm, e.orthonormal.norm_eq_one i, one_pow, mul_one]

private theorem finitePOVMWeighted_norm_sq_le {I : Type*} [Fintype I]
    (A : X → H →ₗ[ℂ] H) (hOne : ∑ x, A x = LinearMap.id)
    (hPos : ∀ x v, 0 ≤ (⟪v, A x v⟫_ℂ).re)
    (hSymm : ∀ x v w, ⟪A x v, w⟫_ℂ = ⟪v, A x w⟫_ℂ)
    (e : OrthonormalBasis I ℂ H) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i) (z : X → ℝ) :
    (∑ i, r i * ‖finitePOVMObservable A z (e i)‖ ^ 2) ≤
      ∑ x, finitePOVMWeight (A x) e r * z x ^ 2 := by
  rw [finitePOVMWeight_mul_sum A e r (fun x ↦ z x ^ 2)]
  simp_rw [finitePOVMObservable_inner_re]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (norm_sq_finitePOVMObservable_le A hOne hPos hSymm z (e i)) (hr i)

private theorem finitePOVMWeight_pos_of_pos {I J : Type*} [Fintype I] [Fintype J]
    (A : X → H →ₗ[ℂ] H) (hOne : ∑ x, A x = LinearMap.id)
    (hPos : ∀ x v, 0 ≤ (⟪v, A x v⟫_ℂ).re)
    (hSymm : ∀ x v w, ⟪A x v, w⟫_ℂ = ⟪v, A x w⟫_ℂ)
    (e : OrthonormalBasis I ℂ H) (f : OrthonormalBasis J ℂ H) (r : I → ℝ) (s : J → ℝ)
    (hs : ∀ j, 0 < s j) (x : X) (hx : 0 < finitePOVMWeight (A x) e r) :
    0 < finitePOVMWeight (A x) f s := by
  classical
  by_contra! h
  have hf (j : J) : (⟪f j, A x (f j)⟫_ℂ).re = 0 := by
    apply le_antisymm _ (hPos x (f j))
    apply nonpos_of_mul_nonpos_left _ (hs j)
    rw [mul_comm]
    exact (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hs k).le (hPos x (f k)))
      (Finset.mem_univ j)).trans h
  let z (y : X) : ℝ := if y = x then 1 else 0
  have hz (v : H) : finitePOVMObservable A z v = A x v := by
    rw [finitePOVMObservable_apply]
    simp [z]
  have hf' (j : J) : A x (f j) = 0 := by
    have hBound := norm_sq_finitePOVMObservable_le A hOne hPos hSymm z (f j)
    rw [hz] at hBound
    have hRHS : (∑ y, z y ^ 2 * (⟪f j, A y (f j)⟫_ℂ).re) = 0 := by
      calc
        _ = ∑ y, if y = x then (⟪f j, A y (f j)⟫_ℂ).re else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : y = x <;> simp [z, hy]
        _ = 0 := by simp [hf j]
    rw [hRHS] at hBound
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hBound (sq_nonneg _)))
  have hAv (v : H) : A x v = 0 := by
    rw [← f.sum_repr' v, map_sum]
    simp [hf']
  simp [finitePOVMWeight, hAv] at hx

/-- A finite POVM decreases relative entropy against a strictly positive reference state.
The right side writes quantum relative entropy in their two spectral bases. -/
theorem finitePOVM_relativeEntropy_le {I J : Type*} [Fintype I] [Fintype J]
    (A : X → H →ₗ[ℂ] H) (hOne : ∑ x, A x = LinearMap.id)
    (hPos : ∀ x v, 0 ≤ (⟪v, A x v⟫_ℂ).re)
    (hSymm : ∀ x v w, ⟪A x v, w⟫_ℂ = ⟪v, A x w⟫_ℂ)
    (e : OrthonormalBasis I ℂ H) (f : OrthonormalBasis J ℂ H) (r : I → ℝ) (s : J → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 < s j) :
    let p x := finitePOVMWeight (A x) e r
    let q x := finitePOVMWeight (A x) f s
    (∑ x, p x * (Real.log (p x) - Real.log (q x))) ≤
      ∑ ij : I × J, r ij.1 * Complex.normSq ⟪f ij.2, e ij.1⟫_ℂ *
        (Real.log (r ij.1) - Real.log (s ij.2)) := by
  intro p q
  let u (ij : I × J) := ⟪f ij.2, e ij.1⟫_ℂ
  let L (z : X → ℝ) (ij : I × J) := ⟪f ij.2, finitePOVMObservable A z (e ij.1)⟫_ℂ
  refine finite_measurement_relativeEntropy_le_of_lift p q (fun ij ↦ r ij.1) (fun ij ↦ s ij.2) u L
    (fun x ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i) (hPos x (e i)))
    (finitePOVMWeight_pos_of_pos A hOne hPos hSymm e f r s hs)
    (fun ij ↦ hr ij.1) (fun ij ↦ hs ij.2) ?_ ?_ ?_
  · rw [finitePOVMWeight_total A hOne e r, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [u, ← Finset.mul_sum, Complex.normSq_eq_norm_sq, f.sum_sq_norm_inner_right,
      e.orthonormal.norm_eq_one i, one_pow, mul_one]
  · intro z
    rw [finitePOVMWeight_mul_sum A e r z, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    change r i * (⟪e i, finitePOVMObservable A z (e i)⟫_ℂ).re =
      ∑ j, r i * (star (u (i, j)) * L z (i, j)).re
    rw [← Finset.mul_sum]
    congr 1
    dsimp only [u, L]
    simp only [← Complex.re_sum, ← starRingEnd_apply, inner_conj_symm, f.sum_inner_mul_inner]
  · intro z t ht
    have hrNorm := finitePOVMWeighted_norm_sq_le A hOne hPos hSymm e r hr z
    have hsNorm := finitePOVMWeighted_norm_sq_le A hOne hPos hSymm f s (fun j ↦ (hs j).le) z
    simp only [add_mul, Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · calc
        (∑ ij : I × J, s ij.2 * Complex.normSq (L z ij)) =
            ∑ j, s j * ‖finitePOVMObservable A z (f j)‖ ^ 2 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          change (∑ i, s j * Complex.normSq (L z (i, j))) = _
          rw [← Finset.mul_sum]
          simp only [L, Complex.normSq_eq_norm_sq, ← finitePOVMObservable_symmetric A hSymm,
            e.sum_sq_norm_inner_left]
        _ ≤ _ := hsNorm
    · calc
        (∑ ij : I × J, t * r ij.1 * Complex.normSq (L z ij)) =
            t * ∑ i, r i * ‖finitePOVMObservable A z (e i)‖ ^ 2 := by
          simp only [Fintype.sum_prod_type, Finset.mul_sum, L, Complex.normSq_eq_norm_sq, mul_assoc]
          simp only [← Finset.mul_sum, f.sum_sq_norm_inner_right]
        _ ≤ t * ∑ x, p x * z x ^ 2 := mul_le_mul_of_nonneg_left hrNorm ht
        _ = _ := by simp only [Finset.mul_sum, mul_assoc]

end BoseEinstein
