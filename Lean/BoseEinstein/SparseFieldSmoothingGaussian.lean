import BoseEinstein.TorusHeatConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniform Gaussian envelope at the smoothing scale

A centered lift separates the displacement decay from the winding decay.
The winding sum stays bounded when the heat time is at most the square of
the torus side length.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere
open scoped ENNReal NNReal

set_option maxHeartbeats 500000 in
private theorem sparseField_gaussianSeries_summable :
    Summable (fun n : ℤ ↦ Real.exp (-(n : ℝ) ^ 2 / 32)) := by
  have hNeg : -(1 / 32 : ℝ) < 0 := by norm_num
  have hNat : Summable (fun n : ℕ ↦ Real.exp (-(1 / 32) * (n : ℝ) ^ 2)) := by
    apply Real.summable_exp_nat_mul_of_ge hNeg
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg n)
  have hInt : Summable (fun n : ℤ ↦ Real.exp (-(1 / 32) * (n : ℝ) ^ 2)) :=
    summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa only [Int.cast_natCast] using hNat,
      by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hNat⟩
  convert hInt using 1
  ext n
  congr 1
  ring

private theorem sparseField_winding_square_le {w L : ℝ} (hL : 0 < L)
    (hw : |w| ≤ L / 2) (n : ℤ) :
    w ^ 2 / 2 + ((n : ℝ) * L) ^ 2 / 8 ≤ (w + (n : ℝ) * L) ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simp only [Int.cast_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
    linarith only [sq_nonneg w]
  have hInt : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hBase : L ≤ |(n : ℝ) * L| := by
    rw [abs_mul, abs_of_pos hL]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hInt hL.le
  have hTriangle : |(n : ℝ) * L| ≤ |w + (n : ℝ) * L| + |w| := by
    simpa only [add_sub_cancel_left] using abs_sub (w + (n : ℝ) * L) w
  have hNear : |w| ≤ |w + (n : ℝ) * L| := by linarith only [hTriangle, hBase, hw]
  have hFar : |(n : ℝ) * L| ≤ 2 * |w + (n : ℝ) * L| := by linarith only [hTriangle, hNear]
  have hNearSq := pow_le_pow_left₀ (abs_nonneg _) hNear 2
  have hFarSq := pow_le_pow_left₀ (abs_nonneg _) hFar 2
  simp only [mul_pow, sq_abs] at hNearSq hFarSq
  linarith only [hNearSq, hFarSq]

set_option maxHeartbeats 500000 in
private theorem sparseField_wrappedGaussianPDF_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : SideLength) {t : ℝ}, 0 < t → t ≤ L.val ^ 2 →
      ∀ z : AddCircle L.val, wrappedGaussianPDF L (2 * t).toNNReal z ≤
        ENNReal.ofReal (C / Real.sqrt t * Real.exp (-‖z‖ ^ 2 / (8 * t))) := by
  let D (n : ℤ) := Real.exp (-(n : ℝ) ^ 2 / 32)
  let B : ℝ := ∑' n, D n
  let C := B / Real.sqrt (4 * Real.pi)
  have hD (n : ℤ) : 0 ≤ D n := Real.exp_nonneg _
  have hB : 0 ≤ B := tsum_nonneg hD
  refine ⟨C, div_nonneg hB (Real.sqrt_nonneg _), ?_⟩
  intro L t ht hSide z
  let w := ((AddCircle.equivIoc L.val (-L.val / 2)) z).val
  have hw : |w| ≤ L.val / 2 := by
    have h := ((AddCircle.equivIoc L.val (-L.val / 2)) z).property
    change -L.val / 2 < w ∧ w ≤ -L.val / 2 + L.val at h
    exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hProj : (w : AddCircle L.val) = z :=
    (AddCircle.equivIoc L.val (-L.val / 2)).symm_apply_apply z
  have hNorm : ‖z‖ = |w| := by
    rw [← hProj, AddCircle.norm_coe_eq_abs_iff L.val L.property.ne', abs_of_pos L.property]
    exact hw
  let A := (Real.sqrt (4 * Real.pi * t))⁻¹
  let G := A * Real.exp (-w ^ 2 / (8 * t))
  have hA : 0 ≤ A := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hG : 0 ≤ G := mul_nonneg hA (Real.exp_nonneg _)
  have hWrap := wrappedGaussianPDF_coe L (2 * t).toNNReal w
  rw [hProj] at hWrap
  rw [hWrap]
  calc
    _ ≤ ∑' n : ℤ, ENNReal.ofReal (G * D n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hW := sparseField_winding_square_le L.property hw n
      have hTime := mul_le_mul_of_nonneg_left hSide (sq_nonneg (n : ℝ))
      have hExp : -(w + (n : ℝ) * L.val) ^ 2 / (4 * t) ≤
          -w ^ 2 / (8 * t) + (-(n : ℝ) ^ 2 / 32) := by
        apply (div_le_iff₀ (by positivity : 0 < 4 * t)).mpr
        have hAlg : (-w ^ 2 / (8 * t) + (-(n : ℝ) ^ 2 / 32)) * (4 * t) =
            -w ^ 2 / 2 - (n : ℝ) ^ 2 * t / 8 := by
          field_simp [ht.ne']
          ring
        rw [hAlg]
        nlinarith only [hW, hTime]
      change ENNReal.ofReal (gaussianPDFReal 0 (2 * t).toNNReal (w + (n : ℝ) * L.val)) ≤ _
      rw [gaussianPDFReal_eq_euclideanHeatDensity ht.le]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ A * Real.exp (-w ^ 2 / (8 * t) + (-(n : ℝ) ^ 2 / 32)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hA
        _ = G * D n := by rw [Real.exp_add, ← mul_assoc]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hG (hD n))
        (sparseField_gaussianSeries_summable.mul_left G), tsum_mul_left]
      change ENNReal.ofReal (G * B) = _
      rw [hNorm, sq_abs]
      congr 1
      have hA' : A = (Real.sqrt (4 * Real.pi) * Real.sqrt t)⁻¹ := by
        dsimp only [A]
        rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi)]
      rw [show G = A * Real.exp (-w ^ 2 / (8 * t)) from rfl, hA']
      simp only [C, div_eq_mul_inv, mul_inv_rev]
      ring

/-- The physical torus heat kernel has a uniform Gaussian envelope with
prefactor (t^{-3/2}) throughout the range of smoothing times. -/
theorem exists_sparseField_freeTorusHeatKernel_gaussian_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : SideLength) {t : ℝ}, 0 < t → t ≤ L.val ^ 2 →
      ∀ x y : Torus L, freeTorusHeatKernel L t x y ≤
        ENNReal.ofReal (C / (Real.sqrt t) ^ 3 *
          Real.exp (-(torusDistance L x y) ^ 2 / (8 * t))) := by
  obtain ⟨A, hA, hCircle⟩ := sparseField_wrappedGaussianPDF_bound
  refine ⟨A ^ 3, pow_nonneg hA _, ?_⟩
  intro L t ht hSide x y
  let d (j : Fin 3) := dist (x j) (y j)
  have hExpr :
      (∑ j : Fin 3, -d j ^ 2 / (8 * t)) = -(torusDistance L x y) ^ 2 / (8 * t) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, torusDistance,
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
  calc
    _ ≤ ∏ j : Fin 3, ENNReal.ofReal (A / Real.sqrt t * Real.exp (-d j ^ 2 / (8 * t))) := by
      apply Finset.prod_le_prod
      intro j _
      have hd : d j = ‖y j - x j‖ := (dist_comm _ _).trans (dist_eq_norm _ _)
      rw [hd]
      exact hCircle L ht hSide _
    _ = _ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦
        mul_nonneg (div_nonneg hA (Real.sqrt_nonneg _)) (Real.exp_nonneg _)),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, hExpr, div_pow]

end BoseEinstein
