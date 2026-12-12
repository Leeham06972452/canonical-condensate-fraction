import BoseEinstein.IdealAnnulusBesselTrace
import Mathlib.Analysis.MeanInequalities

/-!
# Hölder bound for a buffered spectral trace

The two heat factors carry complementary fractions of the period.
Normalized Boltzmann weights and the row and column Bessel bounds
give the trace bound, including for rectangular operators between
different particle sectors.
-/

namespace BoseEinstein

open scoped ComplexConjugate InnerProductSpace

noncomputable section

private theorem sum_mixedWeights_le_one {I J : Type*} (S : Finset I) (R : Finset J)
    (x : I → ℝ) (y : J → ℝ) (w : I → J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hw : ∀ i j, 0 ≤ w i j)
    (hX : ∑ i ∈ S, x i ≤ 1) (hY : ∑ j ∈ R, y j ≤ 1)
    (hrow : ∀ i ∈ S, ∑ j ∈ R, w i j ≤ 1) (hcol : ∀ j ∈ R, ∑ i ∈ S, w i j ≤ 1)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    (∑ i ∈ S, ∑ j ∈ R, (x i ^ s * y j ^ (1 - s)) * w i j) ≤ 1 := by
  have hc : 0 ≤ 1 - s := sub_nonneg.mpr hs₁
  have hXY (i : I) (j : J) : x i ^ s * y j ^ (1 - s) ≤ s * x i + (1 - s) * y j :=
    Real.geom_mean_le_arith_mean2_weighted hs₀ hc (hx i) (hy j) (by ring)
  have hLeft :
      (∑ i ∈ S, ∑ j ∈ R, (s * x i) * w i j) ≤ s := by
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ S, (s * x i) * 1 := Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (hrow i hi) (mul_nonneg hs₀ (hx i))
      _ = s * (∑ i ∈ S, x i) := by simp only [mul_one, Finset.mul_sum]
      _ ≤ s := mul_le_of_le_one_right hs₀ hX
  have hRight :
      (∑ i ∈ S, ∑ j ∈ R, ((1 - s) * y j) * w i j) ≤ 1 - s := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ R, ((1 - s) * y j) * 1 := Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hcol j hj) (mul_nonneg hc (hy j))
      _ = (1 - s) * (∑ j ∈ R, y j) := by simp only [mul_one, Finset.mul_sum]
      _ ≤ _ := mul_le_of_le_one_right hc hY
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ R, (s * x i + (1 - s) * y j) * w i j := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hXY i j) (hw i j)
    _ = (∑ i ∈ S, ∑ j ∈ R, (s * x i) * w i j) +
        ∑ i ∈ S, ∑ j ∈ R, ((1 - s) * y j) * w i j := by
      simp only [add_mul, Finset.sum_add_distrib]
    _ ≤ _ := (add_le_add hLeft hRight).trans_eq (by ring)

private theorem column_innerSq_bound {I H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (u : I → H) (hu : Orthonormal ℂ u) (S : Finset I)
    (D : K →L[ℂ] H) (hD : ‖D‖ ≤ 1) {v : K} (hv : ‖v‖ = 1) :
    (∑ i ∈ S, ‖⟪u i, D v⟫_ℂ‖ ^ 2) ≤ 1 := by
  have hNorm : ‖D v‖ ≤ 1 := (D.le_opNorm v).trans (by simpa only [hv, mul_one] using hD)
  exact (hu.sum_inner_products_le (D v)).trans
    (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hNorm 2)

private theorem row_innerSq_bound {J H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (v : J → K) (hv : Orthonormal ℂ v) (R : Finset J)
    (D : K →L[ℂ] H) (hD : ‖D‖ ≤ 1) {u : H} (hu : ‖u‖ = 1) :
    (∑ j ∈ R, ‖⟪u, D (v j)⟫_ℂ‖ ^ 2) ≤ 1 := by
  have h := sum_inner_sq_le_of_contracting_orthonormal D hD v hv R u
  simpa only [norm_inner_symm u, hu, one_pow] using h

set_option maxHeartbeats 550000 in
/-- The absolute sum over a finite spectral rectangle of two contractions
is bounded by one under normalized Boltzmann weights. -/
theorem sum_norm_mixedSpectralWeight_le {I J H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Finset I) (R : Finset J) (u : I → H) (v : J → K)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (x : I → ℝ) (y : J → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hX : ∑ i ∈ S, x i ≤ 1) (hY : ∑ j ∈ R, y j ≤ 1)
    (D E : K →L[ℂ] H) (hD : ‖D‖ ≤ 1) (hE : ‖E‖ ≤ 1) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    (∑ i ∈ S, ∑ j ∈ R, ‖((x i ^ s * y j ^ (1 - s) : ℝ) : ℂ) * ⟪u i, D (v j)⟫_ℂ *
        conj ⟪u i, E (v j)⟫_ℂ‖) ≤ 1 := by
  let d (i : I) (j : J) := ⟪u i, D (v j)⟫_ℂ
  let e (i : I) (j : J) := ⟪u i, E (v j)⟫_ℂ
  let w (i : I) (j : J) := (‖d i j‖ ^ 2 + ‖e i j‖ ^ 2) / 2
  let g (i : I) (j : J) : ℂ := ((x i ^ s * y j ^ (1 - s) : ℝ) : ℂ) * d i j * conj (e i j)
  have hw (i : I) (j : J) : 0 ≤ w i j := by dsimp only [w]; positivity
  have hrow (i : I) (_hi : i ∈ S) : (∑ j ∈ R, w i j) ≤ 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have h₁ : (∑ j ∈ R, ‖d i j‖ ^ 2) ≤ 1 := row_innerSq_bound v hv R D hD (hu.norm_eq_one i)
    have h₂ : (∑ j ∈ R, ‖e i j‖ ^ 2) ≤ 1 := row_innerSq_bound v hv R E hE (hu.norm_eq_one i)
    linarith
  have hcol (j : J) (_hj : j ∈ R) : (∑ i ∈ S, w i j) ≤ 1 := by
    dsimp only [w]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have h₁ : (∑ i ∈ S, ‖d i j‖ ^ 2) ≤ 1 := column_innerSq_bound u hu S D hD (hv.norm_eq_one j)
    have h₂ : (∑ i ∈ S, ‖e i j‖ ^ 2) ≤ 1 := column_innerSq_bound u hu S E hE (hv.norm_eq_one j)
    linarith
  change (∑ i ∈ S, ∑ j ∈ R, ‖g i j‖) ≤ 1
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ R, (x i ^ s * y j ^ (1 - s)) * w i j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hs : 0 ≤ x i ^ s * y j ^ (1 - s) :=
        mul_nonneg (Real.rpow_nonneg (hx i) _) (Real.rpow_nonneg (hy j) _)
      simp only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, Complex.norm_conj]
      rw [mul_assoc (x i ^ s * y j ^ (1 - s))]
      exact mul_le_mul_of_nonneg_left (by dsimp only [w]; nlinarith [sq_nonneg (‖d i j‖ - ‖e i j‖)]) hs
    _ ≤ _ := sum_mixedWeights_le_one S R x y w hx hy hw hX hY hrow hcol hs₀ hs₁

/-- With complementary inverse-temperature fractions, the finite mixed
spectral sum of two contractions has norm at most one. -/
theorem norm_mixedSpectralWeight_sum_le {I J H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Finset I) (R : Finset J) (u : I → H) (v : J → K)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (x : I → ℝ) (y : J → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (hX : ∑ i ∈ S, x i ≤ 1) (hY : ∑ j ∈ R, y j ≤ 1)
    (D E : K →L[ℂ] H) (hD : ‖D‖ ≤ 1) (hE : ‖E‖ ≤ 1) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    ‖∑ i ∈ S, ∑ j ∈ R, ((x i ^ s * y j ^ (1 - s) : ℝ) : ℂ) * ⟪u i, D (v j)⟫_ℂ *
        conj ⟪u i, E (v j)⟫_ℂ‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _).trans ?_)
  exact sum_norm_mixedSpectralWeight_le S R u v hu hv x y hx hy hX hY D E hD hE hs₀ hs₁

end
end BoseEinstein
