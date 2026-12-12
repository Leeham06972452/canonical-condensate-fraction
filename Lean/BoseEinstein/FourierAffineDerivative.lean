import BoseEinstein.Kinetic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Repeated derivatives of the Fourier phase
-/

namespace BoseEinstein

open Filter Function
open scoped ContDiff

noncomputable section

/-- Repeated real derivatives of the exponential of a complex affine
phase multiply the wave by the phase in each derivative direction. -/
theorem iteratedFDeriv_complex_affine_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] ℂ) (c : ℂ) (m : ℕ) (x : E) (v : Fin m → E) :
    iteratedFDeriv ℝ m (fun y ↦ Complex.exp (A y + c)) x v =
      Complex.exp (A x + c) * ∏ i, A (v i) := by
  let w (y : E) := Complex.exp (A y + c)
  have hw : ContDiff ℝ ∞ w := (A.contDiff.add contDiff_const).cexp
  change iteratedFDeriv ℝ m w x v = w x * ∏ i, A (v i)
  induction m generalizing x with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    have hD : ContDiff ℝ 1 (iteratedFDeriv ℝ m w) := hw.iteratedFDeriv_right (by simp)
    rw [((hD.differentiable one_ne_zero).differentiableAt).iteratedFDeriv_succ_apply_left']
    simp_rw [ih _ (Fin.tail v)]
    have h := (((A.hasFDerivAt (x := x)).add_const c).cexp).mul_const (∏ i : Fin m, A (Fin.tail v i))
    change fderiv ℝ (fun y ↦ Complex.exp (A y + c) * ∏ i : Fin m, A (Fin.tail v i)) x (v 0) = _
    rw [h.fderiv, Fin.prod_univ_succ]
    simp only [smul_apply, smul_eq_mul, w, Fin.tail_def]
    ring

end
end BoseEinstein
