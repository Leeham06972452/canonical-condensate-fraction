import BoseEinstein.BufferedSpectralSum
import BoseEinstein.LocalExchangeOutputMarginal

/-! # Affine interpolation of the diagonal rectangular Gibbs trace -/

namespace BoseEinstein

open scoped ComplexConjugate InnerProductSpace

open private basis_hasSum_norm_sq from BoseEinstein.LocalExchangeOutputMarginal

noncomputable section

section

variable {I J H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The diagonal mixed spectral trace contains only nonnegative real
coefficients. -/
def coldDiagonalTraceTerm (u : HilbertBasis I ℂ H) (v : HilbertBasis J ℂ K) (x : I → ℝ) (y : J → ℝ)
    (D : K →L[ℂ] H) (s : ℝ) (p : I × J) : ℝ :=
  (x p.1 ^ s * y p.2 ^ (1 - s)) * ‖⟪u p.1, D (v p.2)⟫_ℂ‖ ^ 2

omit [CompleteSpace H] [CompleteSpace K] in
theorem bufferedSpectralEntry_self_eq_ofReal (u : HilbertBasis I ℂ H) (v : HilbertBasis J ℂ K)
    (x : I → ℝ) (y : J → ℝ) (D : K →L[ℂ] H) (s : ℝ) (p : I × J) :
    bufferedSpectralEntry u v x y D D s p = (coldDiagonalTraceTerm u v x y D s p : ℂ) := by
  rw [bufferedSpectralEntry, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    coldDiagonalTraceTerm, Complex.ofReal_mul]
  push_cast
  rfl

private theorem summable_coldDiagonalTraceTerm (u : HilbertBasis I ℂ H) (v : HilbertBasis J ℂ K)
    (x : I → ℝ) (y : J → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hxs : Summable x) (hys : Summable y) (hX : 0 < ∑' i, x i) (hY : 0 < ∑' j, y j)
    (D : K →L[ℂ] H) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Summable (coldDiagonalTraceTerm u v x y D s) := by
  have h := (summable_norm_and_norm_tsum_bufferedSpectralTrace_le u v u.orthonormal v.orthonormal
    x y hx hy hxs hys hX hY D D (A := ‖D‖ + 1) (B := ‖D‖ + 1) (by positivity) (by positivity)
      (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one) hs hs').1
  simp only [bufferedSpectralEntry_self_eq_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.congr fun p ↦ abs_of_nonneg ?_
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hx p.1) _) (Real.rpow_nonneg (hy p.2) _)) (sq_nonneg _)

/-- Weighted AM--GM and Parseval at the two edges of the strip give the
normal and anti-normal terms separately. The second term uses the true
adjoint of the chosen sector map, so it is the compressed creation term
for a hard-core sector. -/
theorem tsum_coldDiagonalTraceTerm_le_affine (u : HilbertBasis I ℂ H) (v : HilbertBasis J ℂ K)
    (x : I → ℝ) (y : J → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hxs : Summable x) (hys : Summable y) (hX : 0 < ∑' i, x i) (hY : 0 < ∑' j, y j)
    (D : K →L[ℂ] H) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∑' p, coldDiagonalTraceTerm u v x y D s p) ≤
      (1 - s) * (∑' j, y j * ‖D (v j)‖ ^ 2) + s * (∑' i, x i * ‖D.adjoint (u i)‖ ^ 2) := by
  let F := coldDiagonalTraceTerm u v x y D
  have hF (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : Summable (F r) :=
    summable_coldDiagonalTraceTerm u v x y hx hy hxs hys hX hY D hr hr'
  have hEither (p : I × J) : F s p ≤ (1 - s) * F 0 p + s * F 1 p := by
    have h := mul_le_mul_of_nonneg_right (Real.geom_mean_le_arith_mean2_weighted hs (sub_nonneg.mpr hs')
      (hx p.1) (hy p.2) (by ring)) (sq_nonneg (‖⟪u p.1, D (v p.2)⟫_ℂ‖))
    dsimp only [F, coldDiagonalTraceTerm]
    simp only [Real.rpow_zero, sub_zero, sub_self, Real.rpow_one, one_mul, mul_one]
    linarith only [h]
  have hNormal (j : J) : HasSum (fun i ↦ F 0 (i, j)) (y j * ‖D (v j)‖ ^ 2) := by
    simpa only [F, coldDiagonalTraceTerm, Real.rpow_zero, sub_zero, Real.rpow_one, one_mul] using
      (basis_hasSum_norm_sq u (D (v j))).mul_left (y j)
  have hAnti (i : I) : HasSum (fun j ↦ F 1 (i, j)) (x i * ‖D.adjoint (u i)‖ ^ 2) := by
    have h (j : J) : ‖⟪u i, D (v j)⟫_ℂ‖ = ‖⟪v j, D.adjoint (u i)⟫_ℂ‖ := by
      rw [norm_inner_symm (u i), ContinuousLinearMap.adjoint_inner_right]
    simp only [F, coldDiagonalTraceTerm, sub_self, Real.rpow_zero, Real.rpow_one, mul_one, h]
    exact (basis_hasSum_norm_sq v (D.adjoint (u i))).mul_left (x i)
  have hSum₀ : (∑' p, F 0 p) = ∑' j, y j * ‖D (v j)‖ ^ 2 := by
    let e := Equiv.prodComm J I
    have he : Summable (F 0 ∘ e) := e.summable_iff.mpr (hF 0 le_rfl zero_le_one)
    calc
      _ = ∑' p : J × I, F 0 (e p) := (e.tsum_eq (F 0)).symm
      _ = ∑' j : J, ∑' i : I, F 0 (i, j) := he.tsum_prod' fun j ↦ (hNormal j).summable
      _ = _ := tsum_congr fun j ↦ (hNormal j).tsum_eq
  have hSum₁ : (∑' p, F 1 p) = ∑' i, x i * ‖D.adjoint (u i)‖ ^ 2 := by
    rw [(hF 1 zero_le_one le_rfl).tsum_prod' (fun i ↦ (hAnti i).summable)]
    exact tsum_congr fun i ↦ (hAnti i).tsum_eq
  calc
    _ ≤ ∑' p : I × J, ((1 - s) * F 0 p + s * F 1 p) :=
      (hF s hs hs').tsum_le_tsum hEither (((hF 0 le_rfl zero_le_one).mul_left _).add ((hF 1 zero_le_one le_rfl).mul_left _))
    _ = _ := by
      rw [((hF 0 le_rfl zero_le_one).mul_left _).tsum_add ((hF 1 zero_le_one le_rfl).mul_left _),
        tsum_mul_left, tsum_mul_left, hSum₀, hSum₁]

end

end
end BoseEinstein
