import BoseEinstein.ScatteringTrialFinitePositionDeterminant
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Trace powers in the logarithm of a finite Fredholm determinant
-/

namespace BoseEinstein

open Matrix
open scoped ENNReal BigOperators ComplexConjugate ComplexOrder Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem scatteringHermitian_pow_trace_re {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (j : ℕ) :
    ((S ^ j).trace).re = ∑ i, hS.eigenvalues i ^ j := by
  let e (i : ι) := (hS.eigenvalues i : ℂ)
  let U := hS.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hpow : S ^ j = C ((diagonal e) ^ j) := by
    rw [map_pow]
    exact congrArg (fun T : Matrix ι ι ℂ ↦ T ^ j) hS.spectral_theorem
  rw [hpow]
  change (trace (C ((diagonal e) ^ j))).re = _
  unfold C
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, diagonal_pow, trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by
    change ((hS.eigenvalues i : ℂ) ^ j).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re])

private theorem scatteringHermitian_one_sub_det {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    (1 - S).det = Complex.ofReal (∏ i : ι, (1 - hS.eigenvalues i)) := by
  let e (i : ι) := (hS.eigenvalues i : ℂ)
  let U := hS.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  have hsub : 1 - S = C (1 - diagonal e) := by
    rw [map_sub, map_one]
    exact congrArg (fun T : Matrix ι ι ℂ ↦ 1 - T) hS.spectral_theorem
  rw [hsub]
  unfold C
  rw [Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_comm (U : Matrix ι ι ℂ).det,
    mul_assoc, ← det_mul, ← Unitary.coe_star (U := U), Unitary.coe_mul_star_self, det_one, mul_one,
    ← diagonal_one, diagonal_sub, det_diagonal]
  exact Finset.prod_congr rfl (fun i _ ↦ by simp [e, Complex.ofReal_sub]) |>.trans
    ((map_prod Complex.ofRealHom (fun i ↦ 1 - hS.eigenvalues i) Finset.univ).symm)

set_option maxHeartbeats 650000 in
/-- The finite secular determinant has its exact convergent loop trace
series when the absolute eigenvalues are all less than one. -/
theorem hasSum_scatteringHermitian_logDet {S : Matrix ι ι ℂ} (hS : S.IsHermitian)
    (h₁ : ∀ i, |hS.eigenvalues i| < 1) :
    HasSum (fun j : ℕ ↦ ((S ^ (j + 1)).trace).re / (j + 1))
      (-Real.log (1 - S).det.re) := by
  have hE (i : ι) : hS.eigenvalues i < 1 := (le_abs_self _).trans_lt (h₁ i)
  have hlog : Real.log (1 - S).det.re = ∑ i, Real.log (1 - hS.eigenvalues i) := by
    rw [scatteringHermitian_one_sub_det hS, Complex.ofReal_re, Real.log_prod]
    exact fun i _ ↦ (sub_pos.mpr (hE i)).ne'
  have hs (i : ι) := Real.hasSum_pow_div_log_of_abs_lt_one (h₁ i)
  rw [hlog, ← Finset.sum_neg_distrib]
  apply (hasSum_sum (s := Finset.univ) (fun i _ ↦ hs i)).congr_fun
  intro n
  rw [scatteringHermitian_pow_trace_re hS, Finset.sum_div]

end
end BoseEinstein

