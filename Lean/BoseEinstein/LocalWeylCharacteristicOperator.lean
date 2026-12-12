import BoseEinstein.LocalWeylCharacteristic
import BoseEinstein.LocalWeylCore

/-!
# Husimi and Weyl matrix coefficients

The finite-mode coherent Fourier kernel agrees with the Weyl matrix
coefficient multiplied by the Gaussian smoothing factor.
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem inner_finiteModes (u v : EuclideanSpace ℂ ι) :
    ⟪u, v⟫_ℂ = ∑ i, conj (u i) * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem inner_finiteModes_self (u : EuclideanSpace ℂ ι) :
    ⟪u, u⟫_ℂ = ∑ i, ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_finiteModes]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The finite-mode Husimi Fourier integrand in two Hilbert-space vectors. -/
def husimiFourierIntegrand (exponential : EuclideanSpace ℂ ι → H)
    (α : EuclideanSpace ℂ ι) (u v : H) (z : ι → ℂ) : ℂ :=
  (∏ i, Complex.exp (-(‖z i‖ ^ 2 : ℝ)) / Real.pi) *
    (⟪u, exponential (WithLp.toLp 2 z)⟫_ℂ * ⟪exponential (WithLp.toLp 2 z), v⟫_ℂ) *
    Complex.exp (⟪WithLp.toLp 2 z, α⟫_ℂ - ⟪α, WithLp.toLp 2 z⟫_ℂ)

/-- The Fourier transform of the finite-mode Husimi kernel between
exponential vectors is the corresponding matrix coefficient of Weyl
displacement times the Gaussian measurement factor. -/
theorem integral_husimi_exponential_weyl [CompleteSpace H]
    (exponential : EuclideanSpace ℂ ι → H)
    (gram : ∀ x y, ⟪exponential x, exponential y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
    (dense : Dense (Submodule.span ℂ (Set.range exponential) : Set H))
    (α u v : EuclideanSpace ℂ ι) :
    (∫ z, husimiFourierIntegrand exponential α (exponential u) (exponential v) z) =
      Complex.exp (-⟪α, α⟫_ℂ / 2) *
        ⟪exponential u, weylDisplacement exponential gram dense α (exponential v)⟫_ℂ := by
  have h (z : ι → ℂ) :
      (∏ i, Complex.exp (-(‖z i‖ ^ 2 : ℝ)) / Real.pi) *
        (⟪exponential u, exponential (WithLp.toLp 2 z)⟫_ℂ *
          ⟪exponential (WithLp.toLp 2 z), exponential v⟫_ℂ) *
        Complex.exp (⟪WithLp.toLp 2 z, α⟫_ℂ - ⟪α, WithLp.toLp 2 z⟫_ℂ) =
      ∏ i, Complex.exp (-(‖z i‖ ^ 2 : ℝ) + conj (u i) * z i + conj (z i) * v i) *
        Complex.exp (conj (z i) * α i - conj (α i) * z i) / Real.pi := by
    simp only [gram, inner_finiteModes, ← Finset.sum_sub_distrib, Complex.exp_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    change
      (Complex.exp (-(‖z i‖ ^ 2 : ℝ)) / Real.pi) *
        (Complex.exp (conj (u i) * z i) * Complex.exp (conj (z i) * v i)) *
        Complex.exp (conj (z i) * α i - conj (α i) * z i) = _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    simp only [← Complex.exp_add, add_assoc]
  unfold husimiFourierIntegrand
  rw [integral_congr_ae (Filter.Eventually.of_forall h),
    integral_husimi_coherent_fourier_kernel_finite, inner_weylDisplacement_exponential]
  rw [inner_finiteModes_self]
  simp only [inner_finiteModes, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.sum_div, neg_div, add_assoc]

/-- The coherent Fourier kernel is absolutely integrable between any
two exponential vectors. -/
theorem integrable_husimiFourierIntegrand_exponential [CompleteSpace H]
    (exponential : EuclideanSpace ℂ ι → H)
    (gram : ∀ x y, ⟪exponential x, exponential y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
    (dense : Dense (Submodule.span ℂ (Set.range exponential) : Set H))
    (α u v : EuclideanSpace ℂ ι) :
    Integrable (husimiFourierIntegrand exponential α (exponential u) (exponential v)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_husimi_exponential_weyl exponential gram dense α u v,
    inner_weylDisplacement_exponential]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- The finite-mode measurement identity holds for finite superpositions of
exponential vectors in both matrix arguments. -/
theorem integral_husimi_sum_exponential_weyl [CompleteSpace H]
    (exponential : EuclideanSpace ℂ ι → H)
    (gram : ∀ x y, ⟪exponential x, exponential y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
    (dense : Dense (Submodule.span ℂ (Set.range exponential) : Set H))
    (α : EuclideanSpace ℂ ι) {J K : Type*} [Fintype J] [Fintype K]
    (u : J → EuclideanSpace ℂ ι) (v : K → EuclideanSpace ℂ ι) (a : J → ℂ) (b : K → ℂ) :
    (∫ z, husimiFourierIntegrand exponential α
      (∑ j, a j • exponential (u j)) (∑ k, b k • exponential (v k)) z) =
      Complex.exp (-⟪α, α⟫_ℂ / 2) *
        ⟪∑ j, a j • exponential (u j),
          weylDisplacement exponential gram dense α (∑ k, b k • exponential (v k))⟫_ℂ := by
  let f (j : J) (k : K) :=
    husimiFourierIntegrand exponential α (exponential (u j)) (exponential (v k))
  have hf (j : J) (k : K) : Integrable (fun z ↦ (conj (a j) * b k) * f j k z) :=
    (integrable_husimiFourierIntegrand_exponential exponential gram dense α (u j) (v k)).const_mul _
  have h (z : ι → ℂ) :
      husimiFourierIntegrand exponential α
          (∑ j, a j • exponential (u j)) (∑ k, b k • exponential (v k)) z =
        ∑ j, ∑ k, (conj (a j) * b k) * f j k z := by
    simp only [husimiFourierIntegrand, f, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h),
    integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun k _ ↦ hf j k))]
  simp_rw [integral_finsetSum _ (fun k _ ↦ hf _ k), integral_const_mul, f,
    integral_husimi_exponential_weyl exponential gram dense α]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end

end BoseEinstein
