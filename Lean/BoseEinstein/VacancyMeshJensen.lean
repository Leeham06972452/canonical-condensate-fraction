import BoseEinstein.IdealAnnulusBesselTrace
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# A heat trace lower bound on dyadic time meshes

Compressing one heat step to the configurations outside a hole gives a
self-adjoint operator. Cauchy–Schwarz bounds its dyadic-time diagonal
from below by the corresponding power of its one-step diagonal.
-/

namespace BoseEinstein

open scoped InnerProductSpace ENNReal
noncomputable section

private theorem sq_re_inner_le_re_inner_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) (hu : ‖u‖ = 1)
    (hPos : 0 ≤ (⟪u, A u⟫_ℂ).re) :
    (⟪u, A u⟫_ℂ).re ^ 2 ≤ (⟪u, (A ^ 2) u⟫_ℂ).re := by
  have h₀ : (⟪u, A u⟫_ℂ).re ≤ ‖A u‖ := by
    have h := re_inner_le_norm (𝕜 := ℂ) u (A u)
    change (⟪u, A u⟫_ℂ).re ≤ ‖u‖ * ‖A u‖ at h
    simpa only [hu, one_mul] using h
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  have h₁ : ⟪u, (A ^ 2) u⟫_ℂ = ⟪A u, A u⟫_ℂ := by
    rw [pow_two]
    exact (hs u (A u)).symm
  have h₂ : (⟪A u, A u⟫_ℂ).re = ‖A u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (A u)
  rw [h₁, h₂]
  exact pow_le_pow_left₀ hPos h₀ 2

/-- The diagonal of a dyadic power of a positive operator on a unit
vector is bounded below by the corresponding power of its diagonal. -/
theorem re_inner_dyadic_pow_ge {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) (hu : ‖u‖ = 1)
    (hPos : 0 ≤ (⟪u, A u⟫_ℂ).re) (n : ℕ) :
    (⟪u, A u⟫_ℂ).re ^ (2 ^ n) ≤ (⟪u, (A ^ (2 ^ n : ℕ)) u⟫_ℂ).re := by
  induction n with
  | zero => simp only [pow_zero, pow_one, le_refl]
  | succ n ih =>
    simp only [pow_succ (2 : ℕ) n, pow_mul]
    have hNonneg := pow_nonneg hPos (2 ^ n)
    exact (pow_le_pow_left₀ hNonneg ih 2).trans
      (sq_re_inner_le_re_inner_sq (A ^ (2 ^ n : ℕ)) (hA.pow _) u hu (hNonneg.trans ih))

/-- A one-step exponential lower bound for the diagonal of a unit vector
raises to the corresponding lower bound on the dyadic mesh. -/
theorem exp_pos_mul_le_re_inner_dyadic_pow {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) (hu : ‖u‖ = 1)
    (n : ℕ) (e : ℝ) (h : Real.exp e ≤ (⟪u, A u⟫_ℂ).re) :
    Real.exp ((2 ^ n : ℕ) * e) ≤ (⟪u, (A ^ (2 ^ n : ℕ)) u⟫_ℂ).re := by
  rw [Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_nonneg _) h _).trans
    (re_inner_dyadic_pow_ge A hA u hu ((Real.exp_nonneg _).trans h) n)

/-- The dyadic lower bound also applies to unnormalized cutoff vectors
with their squared norms as weights. -/
theorem norm_sq_exp_le_re_inner_dyadic_pow {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (x : H) (n : ℕ) (e : ℝ)
    (h : ‖x‖ ^ 2 * Real.exp e ≤ (⟪x, A x⟫_ℂ).re) :
    ‖x‖ ^ 2 * Real.exp ((2 ^ n : ℕ) * e) ≤ (⟪x, (A ^ (2 ^ n : ℕ)) x⟫_ℂ).re := by
  by_cases hx : x = 0
  · simp only [hx, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul, map_zero,
      inner_zero_left, Complex.zero_re, le_refl]
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let c := ‖x‖⁻¹
  let u := (c : ℂ) • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx'),
      inv_mul_cancel₀ hx'.ne']
  have hS (B : H →L[ℂ] H) : (⟪u, B u⟫_ℂ).re = (⟪x, B x⟫_ℂ).re / ‖x‖ ^ 2 := by
    simp only [u, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    dsimp only [c]
    field_simp
  have h₀ : Real.exp e ≤ (⟪u, A u⟫_ℂ).re := by
    rw [hS, le_div_iff₀ (by positivity : 0 < ‖x‖ ^ 2), mul_comm]
    exact h
  have h₁ := exp_pos_mul_le_re_inner_dyadic_pow A hA u hu n e h₀
  rw [hS, le_div_iff₀ (by positivity : 0 < ‖x‖ ^ 2), mul_comm] at h₁
  exact h₁

/-- The Hilbert–Schmidt trace of a self-adjoint operator dominates the
sum of squared output norms on every contracted orthonormal family. -/
theorem sum_norm_sq_operator_cutoffs_le_trace {Ω ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (M : H →L[ℂ] H) (hM : ‖M‖ ≤ 1)
    (B : HilbertBasis ι ℂ H) (hSum : Summable (fun i ↦ ‖A (B i)‖ ^ 2))
    (ψ : Ω → H) (hψ : Orthonormal ℂ ψ) (s : Finset Ω) :
    (∑ j ∈ s, ‖A (M (ψ j))‖ ^ 2) ≤ ∑' i, ‖A (B i)‖ ^ 2 := by
  let p (j : Ω) (i : ι) := ‖B.repr (A (M (ψ j))) i‖ ^ 2
  have hWeights (j : Ω) : HasSum (p j) (‖A (M (ψ j))‖ ^ 2) := by
    simpa only [p, Real.rpow_two, ENNReal.toReal_ofNat, B.repr.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr (A (M (ψ j))))
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  refine hasSum_le (fun i ↦ ?_) (hasSum_sum (s := s) (fun j _ ↦ hWeights j)) hSum.hasSum
  have hEq (j : Ω) : p j i = ‖⟪M (ψ j), A (B i)⟫_ℂ‖ ^ 2 := by
    dsimp only [p]
    have hTransport : ⟪A (B i), M (ψ j)⟫_ℂ = ⟪B i, A (M (ψ j))⟫_ℂ := hs _ _
    rw [HilbertBasis.repr_apply_apply, ← hTransport, norm_inner_symm]
  simp only [hEq]
  exact sum_inner_sq_le_of_contracting_orthonormal M hM ψ hψ s (A (B i))

end
end BoseEinstein
