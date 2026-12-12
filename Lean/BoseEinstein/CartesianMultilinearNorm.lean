import BoseEinstein.Kinetic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Controlling an iterated derivative by its Cartesian components
-/

namespace BoseEinstein

noncomputable section

theorem norm_multilinear_sq_le_cartesian_sum {m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ Fin 3 → ℝ) ℂ) :
    ‖A‖ ^ 2 ≤ (3 : ℝ) ^ m *
      ∑ j : Fin m → Fin 3, ‖A (fun t ↦ Pi.single (j t) (1 : ℝ))‖ ^ 2 := by
  let e (j : Fin 3) : Fin 3 → ℝ := Pi.single j (1 : ℝ)
  let R (j : Fin m → Fin 3) := ‖A (fun t ↦ e (j t))‖
  have hR (j : Fin m → Fin 3) : 0 ≤ R j := norm_nonneg _
  have hNorm : ‖A‖ ≤ ∑ j, R j := by
    apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun j _ ↦ hR j))
    intro v
    have hv (t : Fin m) : (∑ j : Fin 3, v t j • e j) = v t := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have hExpansion : A v = ∑ j : Fin m → Fin 3, (∏ t, v t (j t)) • A (fun t ↦ e (j t)) := by
      have h := A.toMultilinearMap.map_sum (fun t j ↦ v t j • e j)
      simp_rw [hv, MultilinearMap.map_smul_univ] at h
      exact h
    rw [hExpansion]
    calc
      _ ≤ ∑ j : Fin m → Fin 3, ‖(∏ t, v t (j t)) • A (fun t ↦ e (j t))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m → Fin 3, R j * ∏ t, ‖v t‖ := by
        refine Finset.sum_le_sum (fun j _ ↦ ?_)
        rw [norm_smul, norm_prod, mul_comm _ (R j)]
        exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun t _ ↦ norm_le_pi_norm (v t) (j t))) (hR j)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hSq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m → Fin 3 ↦ (1 : ℝ)) R
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hSq
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans hSq

end
end BoseEinstein
