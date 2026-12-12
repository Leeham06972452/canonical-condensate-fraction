import BoseEinstein.DeletionTransportArmGaussian
import BoseEinstein.CanonicalDeletionEndpointAffinity

/-! # Gaussian variation across a terminal cube -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The direct Gaussian changes by at most `exp (R * ℓ / (2 * t))` between
two displacements of length at most `R` at distance at most `ℓ`. -/
theorem deletionArmDirectGaussian_le_exp_mul {t R ℓ : ℝ} (ht : 0 < t)
    (z w : EuclideanSpace ℝ (Fin 3)) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R)
    (hzw : ‖z - w‖ ≤ ℓ) :
    deletionArmDirectGaussian t z ≤ ENNReal.ofReal (Real.exp (R * ℓ / (2 * t))) *
      deletionArmDirectGaussian t w := by
  have hℓ : 0 ≤ ℓ := (norm_nonneg _).trans hzw
  have hCloseness : ‖w - z‖ ≤ ℓ := by simpa only [norm_sub_rev] using hzw
  have hNorm : ‖w‖ - ‖z‖ ≤ ℓ := (norm_sub_norm_le _ _).trans hCloseness
  have hDiff : ‖w‖ ^ 2 - ‖z‖ ^ 2 ≤ 2 * R * ℓ := by
    calc
      _ = (‖w‖ - ‖z‖) * (‖w‖ + ‖z‖) := by ring
      _ ≤ ℓ * (‖w‖ + ‖z‖) := mul_le_mul_of_nonneg_right hNorm (by positivity)
      _ ≤ 2 * R * ℓ := by
        nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hw hz) hℓ]
  have hZ : (∑ j, z j ^ 2) = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hW : (∑ j, w j ^ 2) = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hExp : -(‖z‖ ^ 2) / (4 * t) ≤ R * ℓ / (2 * t) + -(‖w‖ ^ 2) / (4 * t) := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * t)).mpr
    have hEq : (R * ℓ / (2 * t) + -(‖w‖ ^ 2) / (4 * t)) * (4 * t) =
        2 * R * ℓ - ‖w‖ ^ 2 := by field_simp; ring
    rw [hEq]
    linarith only [hDiff]
  rw [deletionArmDirectGaussian_eq ht, deletionArmDirectGaussian_eq ht, hZ, hW,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)

/-- At time at least `t₀ * r²`, displacements within `4r` whose difference
has norm at most `t₀² * r` change the direct Gaussian by at most `exp (2 * t₀)`. -/
theorem deletionArmDirectGaussian_terminal_le {t t₀ r : ℝ} (ht₀ : 0 < t₀)
    (hr : 0 < r) (ht : t₀ * r ^ 2 ≤ t)
    (z w : EuclideanSpace ℝ (Fin 3)) (hz : ‖z‖ ≤ 4 * r) (hw : ‖w‖ ≤ 4 * r)
    (hzw : ‖z - w‖ ≤ t₀ ^ 2 * r) :
    deletionArmDirectGaussian t z ≤ ENNReal.ofReal (Real.exp (2 * t₀)) *
      deletionArmDirectGaussian t w := by
  have ht' : 0 < t := (by positivity : 0 < t₀ * r ^ 2).trans_le ht
  apply (deletionArmDirectGaussian_le_exp_mul ht' z w hz hw hzw).trans
  refine mul_le_mul' ?_ le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply (div_le_iff₀ (by positivity : 0 < 2 * t)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 4 * t₀ by positivity)]

/-- A terminal density summand with two Gaussian factors is at most the cube average
times the direct Gaussian variation, the kernel comparison ratio, and the inverse
allowed fraction of the cube. -/
theorem deletionPairedTerminalDensity_le_mean_of_gaussian {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (hf₀ : ∀ x, 0 ≤ f x) {G : Set X} (hG : MeasurableSet G)
    {δ : ℝ} (hδ : δ < 1) (hVol : 1 - δ ≤ (μ G).toReal)
    {t₀ r a b : ℝ} (ht₀ : 0 < t₀) (hr : 0 < r) (ha : 0 < a) (hb : 0 ≤ b)
    (t : Fin 2 → ℝ) (ht : ∀ i, t₀ * r ^ 2 ≤ t i)
    (z : Fin 2 → X → EuclideanSpace ℝ (Fin 3)) (x : X)
    (hx : ∀ i, ‖z i x‖ ≤ 4 * r) (hy : ∀ i y, y ∈ G → ‖z i y‖ ≤ 4 * r)
    (hNear : ∀ i y, y ∈ G → ‖z i x - z i y‖ ≤ t₀ ^ 2 * r)
    (hUpper : f x ≤ b * ∏ i, (deletionArmDirectGaussian (t i) (z i x)).toReal)
    (hLower : ∀ y ∈ G, a * ∏ i, (deletionArmDirectGaussian (t i) (z i y)).toReal ≤ f y) :
    f x ≤ (b * Real.exp (4 * t₀) / a) / (1 - δ) * ∫ y, f y ∂μ := by
  let P (y : X) := ∏ i, (deletionArmDirectGaussian (t i) (z i y)).toReal
  let C := b * Real.exp (4 * t₀) / a
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hKernel (i : Fin 2) (y : X) (h : y ∈ G) :
      (deletionArmDirectGaussian (t i) (z i x)).toReal ≤
        Real.exp (2 * t₀) * (deletionArmDirectGaussian (t i) (z i y)).toReal := by
    have hPos : 0 < t i := (by positivity : 0 < t₀ * r ^ 2).trans_le (ht i)
    have hFinite : deletionArmDirectGaussian (t i) (z i y) ≠ ⊤ := by
      rw [deletionArmDirectGaussian_eq hPos]
      exact ENNReal.ofReal_ne_top
    have hCompare := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFinite)
      (deletionArmDirectGaussian_terminal_le ht₀ hr (ht i) (z i x) (z i y) (hx i) (hy i y h) (hNear i y h))
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hCompare
  have hRatio (y : X) (h : y ∈ G) : f x ≤ C * f y := by
    have hProd : P x ≤ Real.exp (4 * t₀) * P y := by
      calc
        P x ≤ ∏ i : Fin 2, Real.exp (2 * t₀) * (deletionArmDirectGaussian (t i) (z i y)).toReal :=
          Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i _ ↦ hKernel i y h)
        _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            pow_two, ← Real.exp_add]
          congr 2
          ring
    calc
      f x ≤ b * P x := hUpper
      _ ≤ b * (Real.exp (4 * t₀) * P y) := mul_le_mul_of_nonneg_left hProd hb
      _ = C * (a * P y) := by dsimp [C]; field_simp
      _ ≤ C * f y := mul_le_mul_of_nonneg_left (hLower y h) hC
  have hI : Integrable (G.indicator (fun _ ↦ f x)) μ := (integrable_const _).indicator hG
  have hInt : f x * (1 - δ) ≤ C * ∫ y, f y ∂μ := by
    calc
      _ ≤ f x * (μ G).toReal := mul_le_mul_of_nonneg_left hVol (hf₀ x)
      _ = ∫ y, G.indicator (fun _ ↦ f x) y ∂μ := by
        rw [integral_indicator hG, setIntegral_const, measureReal_def, smul_eq_mul, mul_comm]
      _ ≤ ∫ y, C * f y ∂μ := by
        apply integral_mono hI (hf.const_mul C)
        intro y
        by_cases h : y ∈ G
        · simpa only [indicator_of_mem h] using hRatio y h
        · simpa only [indicator_of_notMem h] using mul_nonneg hC (hf₀ y)
      _ = _ := integral_const_mul C f
  calc
    f x ≤ (C * ∫ y, f y ∂μ) / (1 - δ) := (le_div_iff₀ (sub_pos.mpr hδ)).mpr hInt
    _ = _ := by dsimp [C]; ring

end
end BoseEinstein
