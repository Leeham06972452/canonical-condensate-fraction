import BoseEinstein.ScatteringTrialPhysicalFredholmSourceSeries

/-!
# Geometric majorants for finite loop and open-chain coefficients
-/

namespace BoseEinstein

open Matrix WithLp
open scoped Matrix BigOperators ComplexOrder InnerProductSpace
open private scatteringHermitian_pow_trace_re from BoseEinstein.ScatteringTrialFiniteFredholmSeries
open private scatteringMatrixQuadratic_unitary scatteringMatrixQuadratic_diagonal
  from BoseEinstein.ScatteringTrialFiniteFredholmResolventSeries
open private scatteringMatrixLin_one from BoseEinstein.ScatteringTrialFiniteGaussianLaplace
open private realDiagonal_conjTranspose scatteringFugacityRoot_mul_self
  from BoseEinstein.ScatteringTrialFiniteFredholmNormalization

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scatteringTracePow_nonneg_le {S : Matrix ι ι ℂ} (hS : S.PosSemidef)
    {c : ℝ} (hC : ∀ i, hS.isHermitian.eigenvalues i ≤ c) (n : ℕ) :
    0 ≤ ((S ^ (n + 1)).trace).re ∧ ((S ^ (n + 1)).trace).re ≤ c ^ n * S.trace.re := by
  let e := hS.isHermitian.eigenvalues
  have h (i : ι) : 0 ≤ e i := hS.eigenvalues_nonneg i
  rw [scatteringHermitian_pow_trace_re hS.isHermitian, show S.trace.re = ∑ i, e i by
    rw [hS.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]; simp [e], Finset.mul_sum]
  refine ⟨Finset.sum_nonneg (fun i _ ↦ pow_nonneg (h i) _), Finset.sum_le_sum (fun i _ ↦ ?_)⟩
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h i) (hC i) n) (h i)

theorem trace_scatteringWeightedFugacity_le {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    {K : Matrix ι ι ℂ} (hK : K.PosSemidef) :
    (scatteringWeightedFugacity q K).trace.re ≤ ∑ i, q i := by
  let R := scatteringFugacityRoot q
  let Q : Matrix ι ι ℂ := diagonal (fun i ↦ (q i : ℂ))
  let S := scatteringWeightedFugacity q K
  have hR : Rᴴ = R := realDiagonal_conjTranspose _
  have hQ : R * R = Q := scatteringFugacityRoot_mul_self hq
  have hRK : (R * K * R).PosSemidef := by
    have h := hK.conjTranspose_mul_mul_same R
    rwa [hR] at h
  have he : Q - S = R * K * R := by
    rw [← hQ, show S = R * (1 - K) * R from rfl]
    noncomm_ring
  have hQP : (Q - S).PosSemidef := he ▸ hRK
  have hTrace : 0 ≤ (Q - S).trace.re := by
    have h := hQP.isHermitian.trace_eq_sum_eigenvalues
    rw [h, Complex.re_sum]
    exact Finset.sum_nonneg (fun i _ ↦ hQP.eigenvalues_nonneg i)
  rw [Matrix.trace_sub, Complex.sub_re] at hTrace
  change S.trace.re ≤ _
  refine (sub_nonneg.mp hTrace).trans_eq ?_
  rw [show Q = diagonal (fun i ↦ (q i : ℂ)) from rfl, trace_diagonal, Complex.re_sum]
  simp

private theorem scatteringMatrixQuadratic_hermitian_pow {S : Matrix ι ι ℂ}
    (hS : S.IsHermitian) (x : EuclideanSpace ℂ ι) (n : ℕ) :
    scatteringMatrixQuadratic (S ^ n) x =
      ∑ i, hS.eigenvalues i ^ n * ‖ofLp ((hS.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ.toEuclideanLin x) i‖ ^ 2 := by
  let C := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hS.eigenvectorUnitary
  let e := hS.eigenvalues
  have hPow : S ^ n = C (diagonal (fun i ↦ Complex.ofReal (e i ^ n))) := by
    have h := congrArg (fun M : Matrix ι ι ℂ ↦ M ^ n) hS.spectral_theorem
    have hd : (diagonal (fun i ↦ (e i : ℂ))) ^ n = diagonal (fun i ↦ Complex.ofReal (e i ^ n)) := by
      rw [diagonal_pow]
      apply congrArg diagonal
      funext i
      change ((e i : ℂ) ^ n) = (e i ^ n : ℝ)
      exact (Complex.ofReal_pow _ _).symm
    exact h.trans ((map_pow C _ _).symm.trans (congrArg C hd))
  rw [hPow, scatteringMatrixQuadratic_unitary, scatteringMatrixQuadratic_diagonal]

theorem scatteringSourcePow_nonneg_le {S : Matrix ι ι ℂ} (hS : S.PosSemidef)
    {c : ℝ} (hC : ∀ i, hS.isHermitian.eigenvalues i ≤ c) (d : EuclideanSpace ℂ ι) (n : ℕ) :
    0 ≤ scatteringMatrixQuadratic (S ^ n) d ∧
      scatteringMatrixQuadratic (S ^ n) d ≤ c ^ n * ‖d‖ ^ 2 := by
  let e := hS.isHermitian.eigenvalues
  let x := (hS.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ.toEuclideanLin d
  have hNorm : ∑ i, ‖ofLp x i‖ ^ 2 = ‖d‖ ^ 2 := by
    have h := scatteringMatrixQuadratic_hermitian_pow hS.isHermitian d 0
    have hd : (⟪d, d⟫_ℂ).re = ‖d‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) d
    rw [pow_zero, scatteringMatrixQuadratic, scatteringMatrixLin_one, hd] at h
    simpa only [x, pow_zero, one_mul] using h.symm
  rw [scatteringMatrixQuadratic_hermitian_pow hS.isHermitian d n]
  change 0 ≤ ∑ i, e i ^ n * ‖ofLp x i‖ ^ 2 ∧ _ ≤ _
  rw [← hNorm, Finset.mul_sum]
  refine ⟨Finset.sum_nonneg (fun i _ ↦ mul_nonneg (pow_nonneg (hS.eigenvalues_nonneg i) _) (sq_nonneg _)),
    Finset.sum_le_sum (fun i _ ↦ ?_)⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hS.eigenvalues_nonneg i) (hC i) n) (sq_nonneg _)

end
end BoseEinstein

