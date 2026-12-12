import BoseEinstein.CanonicalMarkedColdSpectralInterpolation

/-! # Interpolation with separately normalized Gibbs endpoint states -/

namespace BoseEinstein

noncomputable section

/-- Normalize the two spectral states before interpolating. The mixed trace
then carries the geometric interpolation of the two partition functions. -/
theorem tsum_coldDiagonalTraceTerm_le_partition_interpolation
    {I J H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (u : HilbertBasis I ℂ H) (v : HilbertBasis J ℂ K)
    (x : I → ℝ) (y : J → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hxs : Summable x) (hys : Summable y) (hX : 0 < ∑' i, x i) (hY : 0 < ∑' j, y j)
    (D : K →L[ℂ] H) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let X := ∑' i, x i
    let Y := ∑' j, y j
    (∑' p, coldDiagonalTraceTerm u v x y D s p) / Y ≤ (X / Y) ^ s *
      ((1 - s) * ((∑' j, y j * ‖D (v j)‖ ^ 2) / Y) +
        s * ((∑' i, x i * ‖D.adjoint (u i)‖ ^ 2) / X)) := by
  intro X Y
  have hX' : 0 < X := hX
  have hY' : 0 < Y := hY
  let lambda := X / Y
  have hLambda : 0 < lambda := div_pos hX' hY'
  let x' (i : I) := x i / lambda
  have hx' (i : I) : 0 ≤ x' i := div_nonneg (hx i) hLambda.le
  have hX'' : 0 < ∑' i, x' i := by
    simpa only [x', tsum_div_const] using div_pos hX' hLambda
  have hBound := tsum_coldDiagonalTraceTerm_le_affine u v x' y hx' hy
    (hxs.div_const lambda) hys hX'' hY D hs hs'
  have hScale (p : I × J) :
      coldDiagonalTraceTerm u v x' y D s p = coldDiagonalTraceTerm u v x y D s p / lambda ^ s := by
    simp only [coldDiagonalTraceTerm, x', Real.div_rpow (hx p.1) hLambda.le]
    ring
  have hAnti : (∑' i, x' i * ‖D.adjoint (u i)‖ ^ 2) =
      (∑' i, x i * ‖D.adjoint (u i)‖ ^ 2) / lambda := by
    simp_rw [x', div_mul_eq_mul_div, tsum_div_const]
  simp_rw [hScale, tsum_div_const, hAnti] at hBound
  have hp := Real.rpow_pos_of_pos hLambda s
  have hScaled := div_le_div_of_nonneg_right
    ((div_le_iff₀ hp).mp hBound) hY'.le
  refine hScaled.trans_eq ?_
  change _ = lambda ^ s * _
  have hProduct : lambda * Y = X := div_mul_cancel₀ X hY'.ne'
  rw [← hProduct]
  field_simp

end
end BoseEinstein
