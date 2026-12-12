import BoseEinstein.FiniteModeHusimiFrame

/-!
# Coordinate second moments of the finite coherent frame
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

noncomputable section

private theorem husimiNumberCoefficient_succ (n : ℕ) (z : ℂ) :
    (Real.sqrt ((n : ℝ) + 1) : ℂ) * husimiNumberCoefficient (n + 1) z = z * husimiNumberCoefficient n z := by
  have hn : 0 < (n.factorial : ℝ) := by positivity
  have hp : 0 < (n : ℝ) + 1 := by positivity
  rw [husimiNumberCoefficient, husimiNumberCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Real.sqrt_mul hp.le, Complex.ofReal_mul, pow_succ]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne']
  ring

variable {J : Type*} [Fintype J]

private def raiseHusimiCoordinate (j : J) (n : J → ℕ) : J → ℕ := by
  classical
  exact Function.update n j (n j + 1)

omit [Fintype J] in
private theorem raiseHusimiCoordinate_injective (j : J) : Function.Injective (raiseHusimiCoordinate j) := by
  classical
  intro n m h
  funext i
  by_cases hi : i = j
  · subst i
    exact Nat.add_right_cancel (by simpa only [raiseHusimiCoordinate, Function.update_self] using congrFun h j)
  · simpa only [raiseHusimiCoordinate, Function.update_of_ne hi] using congrFun h i

private theorem finiteHusimiCoefficient_raise (j : J) (n : J → ℕ) (z : J → ℂ) :
    (Real.sqrt ((n j : ℝ) + 1) : ℂ) * finiteHusimiCoefficient (raiseHusimiCoordinate j n) z =
      z j * finiteHusimiCoefficient n z := by
  classical
  have hFactor (m : J → ℕ) : finiteHusimiCoefficient m z =
      husimiNumberCoefficient (m j) (z j) * ∏ k ∈ Finset.univ.erase j, husimiNumberCoefficient (m k) (z k) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have hProd : (∏ k ∈ Finset.univ.erase j, husimiNumberCoefficient (raiseHusimiCoordinate j n k) (z k)) =
      ∏ k ∈ Finset.univ.erase j, husimiNumberCoefficient (n k) (z k) := by
    refine Finset.prod_congr rfl (fun k hk ↦ ?_)
    rw [raiseHusimiCoordinate, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hFactor (raiseHusimiCoordinate j n), hFactor n, hProd,
    show raiseHusimiCoordinate j n j = n j + 1 from Function.update_self _ _ _,
    ← mul_assoc, ← mul_assoc, husimiNumberCoefficient_succ]

/-- A selected coordinate contributes its retained occupation plus one to
the second moment of the actual finite-mode coherent outcome. -/
theorem lintegral_finiteHusimiAmplitude_coordinate_norm_sq {A : Type*} [Fintype A]
    (n : A → J → ℕ) (hn : Function.Injective n) (c : A → ℂ) (j : J) :
    (∫⁻ z, ENNReal.ofReal (‖z j‖ ^ 2 * ‖finiteHusimiAmplitude n c z‖ ^ 2)) =
      ENNReal.ofReal (∑ a, ((n a j : ℝ) + 1) * ‖c a‖ ^ 2) := by
  let d (a : A) : ℂ := (Real.sqrt ((n a j : ℝ) + 1) : ℂ) * c a
  let m (a : A) := raiseHusimiCoordinate j (n a)
  have hAmp (z : J → ℂ) : conj (z j) * finiteHusimiAmplitude n c z = finiteHusimiAmplitude m d z := by
    simp only [finiteHusimiAmplitude, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    have h := congrArg conj (finiteHusimiCoefficient_raise j (n a) z)
    simp only [map_mul, Complex.conj_ofReal] at h
    change _ = conj (finiteHusimiCoefficient (raiseHusimiCoordinate j (n a)) z) *
      ((Real.sqrt ((n a j : ℝ) + 1) : ℂ) * c a)
    linear_combination -c a * h
  have hSquare (z : J → ℂ) : ‖z j‖ ^ 2 * ‖finiteHusimiAmplitude n c z‖ ^ 2 =
      ‖finiteHusimiAmplitude m d z‖ ^ 2 := by
    rw [← hAmp, norm_mul, Complex.norm_conj, mul_pow]
  simp_rw [hSquare]
  rw [lintegral_finiteHusimiAmplitude_norm_sq m ((raiseHusimiCoordinate_injective j).comp hn) d]
  congr 1
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  change ‖(Real.sqrt ((n a j : ℝ) + 1) : ℂ) * c a‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

end
end BoseEinstein
