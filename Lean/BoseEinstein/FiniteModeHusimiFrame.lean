import BoseEinstein.LocalStateIdentificationHusimi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The finite-mode Husimi frame in number coordinates
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

/-- Number coefficient of a coherent vector with the Gaussian outcome
density included in its squared norm. -/
def husimiNumberCoefficient (n : ℕ) (z : ℂ) : ℂ :=
  (Real.sqrt (Real.exp (-‖z‖ ^ 2) / Real.pi) : ℂ) * z ^ n /
    (Real.sqrt (n.factorial : ℝ) : ℂ)

theorem continuous_husimiNumberCoefficient (n : ℕ) : Continuous (husimiNumberCoefficient n) := by
  unfold husimiNumberCoefficient
  fun_prop

theorem husimiNumberCoefficient_rotate (n : ℕ) {a : ℂ} (ha : ‖a‖ = 1) (z : ℂ) :
    husimiNumberCoefficient n (a * z) = a ^ n * husimiNumberCoefficient n z := by
  rw [husimiNumberCoefficient, husimiNumberCoefficient, norm_mul, ha, one_mul, mul_pow]
  ring

private theorem husimiNumber_coefficient_kernel (n m : ℕ) (z : ℂ) :
    husimiNumberCoefficient n z * conj (husimiNumberCoefficient m z) =
      (z ^ n * conj z ^ m * (Real.exp (-‖z‖ ^ 2) : ℂ)) /
        ((Real.pi : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (m.factorial : ℝ) : ℂ)) := by
  let g := Real.exp (-‖z‖ ^ 2) / Real.pi
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hg₂ : (Real.sqrt g : ℂ) * (Real.sqrt g : ℂ) = (g : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hg]
  simp only [husimiNumberCoefficient, map_div₀, map_mul, map_pow, Complex.conj_ofReal]
  change ((Real.sqrt g : ℂ) * z ^ n) / _ * (((Real.sqrt g : ℂ) * conj z ^ m) / _) = _
  rw [div_mul_div_comm, mul_mul_mul_comm, hg₂]
  dsimp only [g]
  push_cast
  ring

/-- Orthogonality of the Gaussian weighted one-mode number coefficients. -/
theorem integral_husimiNumberCoefficient_mul_conj (n m : ℕ) :
    (∫ z, husimiNumberCoefficient n z * conj (husimiNumberCoefficient m z)) = if n = m then 1 else 0 := by
  simp_rw [husimiNumber_coefficient_kernel]
  rw [integral_div, integral_husimi_monomial]
  by_cases h : n = m
  · subst m
    have hs : (Real.sqrt (n.factorial : ℝ) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) = (n.factorial : ℂ) := by
      rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_assoc, hs, Complex.ofReal_natCast, div_self]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  · rw [ite_eq_right h, ite_eq_right h, zero_div]

variable {J : Type*} [Fintype J]

/-- The product of the one-mode coherent number coefficients. -/
def finiteHusimiCoefficient (n : J → ℕ) (z : J → ℂ) : ℂ :=
  ∏ j, husimiNumberCoefficient (n j) (z j)

theorem continuous_finiteHusimiCoefficient (n : J → ℕ) : Continuous (finiteHusimiCoefficient n) :=
  continuous_finsetProd _ (fun j _ ↦ (continuous_husimiNumberCoefficient (n j)).comp (continuous_apply j))

theorem finiteHusimiCoefficient_rotate (n : J → ℕ) (a : J → ℂ) (ha : ∀ j, ‖a j‖ = 1) (z : J → ℂ) :
    finiteHusimiCoefficient n (fun j ↦ a j * z j) = (∏ j, a j ^ n j) * finiteHusimiCoefficient n z := by
  simp only [finiteHusimiCoefficient, husimiNumberCoefficient_rotate _ (ha _), Finset.prod_mul_distrib]

private theorem integral_finiteHusimiCoefficient_mul_conj (n m : J → ℕ) :
    (∫ z, finiteHusimiCoefficient n z * conj (finiteHusimiCoefficient m z)) = if n = m then 1 else 0 := by
  simp only [finiteHusimiCoefficient, map_prod, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun j z ↦ husimiNumberCoefficient (n j) z *
    conj (husimiNumberCoefficient (m j) z))]
  simp only [integral_husimiNumberCoefficient_mul_conj]
  by_cases h : n = m
  · subst m
    simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private theorem integrable_finiteHusimiCoefficient_kernel (n m : J → ℕ) :
    Integrable (fun z ↦ finiteHusimiCoefficient n z * conj (finiteHusimiCoefficient m z)) := by
  have hd (a : J → ℕ) : Integrable (fun z ↦ ‖finiteHusimiCoefficient a z‖ ^ 2) := by
    have h := Integrable.of_integral_ne_zero (f := fun z ↦ finiteHusimiCoefficient a z *
      conj (finiteHusimiCoefficient a z)) (by rw [integral_finiteHusimiCoefficient_mul_conj, ite_eq_left rfl]; norm_num)
    simpa only [norm_mul, Complex.norm_conj, pow_two] using h.norm
  apply (((hd n).add (hd m)).div_const 2).mono'
    ((continuous_finiteHusimiCoefficient n).mul
      (Complex.continuous_conj.comp (continuous_finiteHusimiCoefficient m))).aestronglyMeasurable
  refine Eventually.of_forall fun z ↦ ?_
  change ‖finiteHusimiCoefficient n z * conj (finiteHusimiCoefficient m z)‖ ≤ _
  rw [norm_mul, Complex.norm_conj]
  change ‖finiteHusimiCoefficient n z‖ * ‖finiteHusimiCoefficient m z‖ ≤
    (‖finiteHusimiCoefficient n z‖ ^ 2 + ‖finiteHusimiCoefficient m z‖ ^ 2) / 2
  nlinarith only [sq_nonneg (‖finiteHusimiCoefficient n z‖ - ‖finiteHusimiCoefficient m z‖)]

/-- Finite coherent overlap in number coordinates. -/
def finiteHusimiAmplitude {A : Type*} [Fintype A] (n : A → J → ℕ) (c : A → ℂ) (z : J → ℂ) : ℂ :=
  ∑ a, conj (finiteHusimiCoefficient (n a) z) * c a

theorem continuous_finiteHusimiAmplitude {A : Type*} [Fintype A] (n : A → J → ℕ) (c : A → ℂ) :
    Continuous (finiteHusimiAmplitude n c) :=
  continuous_finsetSum _ (fun a _ ↦ (Complex.continuous_conj.comp
    (continuous_finiteHusimiCoefficient (n a))).mul continuous_const)

/-- The finite-mode coherent resolution of the identity for finitely
supported number amplitudes. -/
theorem lintegral_finiteHusimiAmplitude_norm_sq {A : Type*} [Fintype A]
    (n : A → J → ℕ) (hn : Function.Injective n) (c : A → ℂ) :
    (∫⁻ z, ENNReal.ofReal (‖finiteHusimiAmplitude n c z‖ ^ 2)) = ENNReal.ofReal (∑ a, ‖c a‖ ^ 2) := by
  classical
  let F := finiteHusimiAmplitude n c
  let K (a d : A) (z : J → ℂ) := (c a * conj (c d)) *
    (finiteHusimiCoefficient (n d) z * conj (finiteHusimiCoefficient (n a) z))
  have hK (a d : A) : Integrable (K a d) :=
    (integrable_finiteHusimiCoefficient_kernel (n d) (n a)).const_mul _
  have hEq (z : J → ℂ) : ((‖F z‖ ^ 2 : ℝ) : ℂ) = ∑ a, ∑ d, K a d z := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [F, finiteHusimiAmplitude, map_sum, map_mul, starRingEnd_self_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro d _
    unfold K
    ring
  have hIntComplex : Integrable (fun z ↦ ((‖F z‖ ^ 2 : ℝ) : ℂ)) :=
    (integrable_finsetSum Finset.univ (fun a _ ↦ integrable_finsetSum Finset.univ (fun d _ ↦ hK a d))).congr
      (Eventually.of_forall (fun z ↦ (hEq z).symm))
  have hInt : Integrable (fun z ↦ ‖F z‖ ^ 2) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using hIntComplex.norm
  have hIntegral : (∫ z, ‖F z‖ ^ 2) = ∑ a, ‖c a‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, integral_congr_ae (Eventually.of_forall hEq),
      integral_finsetSum _ (fun a _ ↦ integrable_finsetSum _ (fun d _ ↦ hK a d)), Complex.ofReal_sum]
    simp_rw [integral_finsetSum _ (fun d _ ↦ hK _ d), K, integral_const_mul,
      integral_finiteHusimiCoefficient_mul_conj]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_eq_single a]
    · rw [ite_eq_left rfl, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro d hd
      rw [ite_eq_right (fun he ↦ hd (hn he)), mul_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun _ ↦ sq_nonneg _)), hIntegral]

end
end BoseEinstein
