import BoseEinstein.TorusWindings
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Bounded Gaussian density on the circle

Wrapping a positive-variance Gaussian around the box gives a measurable
density. A Gaussian sequence independent of the chosen point dominates
all winding contributions and gives a finite bound.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

def wrappedGaussianPDF (L : SideLength) (v : ℝ≥0) (y : AddCircle L.val) : ℝ≥0∞ :=
  ∑' n : ℤ, gaussianPDF 0 v (liftedCoordinate L y + (n : ℝ) * L.val)

theorem measurable_wrappedGaussianPDF (L : SideLength) (v : ℝ≥0) :
    Measurable (wrappedGaussianPDF L v) := by
  exact Measurable.tsum (fun _ ↦ (measurable_gaussianPDF 0 v).comp
    ((measurable_liftedCoordinate L).add measurable_const))

theorem map_gaussianReal_torusCoordinate (L : SideLength) {v : ℝ≥0} (hv : 0 < v) :
    (gaussianReal 0 v).map (fun x : ℝ ↦ (x : AddCircle L.val)) =
      (volume : Measure (AddCircle L.val)).withDensity (wrappedGaussianPDF L v) := by
  rw [gaussianReal_of_var_ne_zero 0 hv.ne']
  exact map_torusCoordinate_withDensity L (measurable_gaussianPDF 0 v)

theorem wrappedGaussianPDF_bounded (L : SideLength) {v : ℝ≥0} (hv : 0 < v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, wrappedGaussianPDF L v y ≤ ENNReal.ofReal C := by
  have hvR : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  let A : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  let B : ℝ := L.val ^ 2 / (2 * (v : ℝ))
  let K : ℝ := L.val ^ 2 / (4 * (v : ℝ))
  let G (n : ℤ) := A * Real.exp B * Real.exp (-K * (n : ℝ) ^ 2)
  have hA : 0 ≤ A := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hK : 0 < K := div_pos (pow_pos L.property _) (mul_pos (by norm_num) hvR)
  have hG (n : ℤ) : 0 ≤ G n := mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le
  have hN : Summable (fun n : ℕ ↦ Real.exp (-K * (n : ℝ) ^ 2)) := by
    apply Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hK)
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg n)
  have hZ : Summable (fun n : ℤ ↦ Real.exp (-K * (n : ℝ) ^ 2)) :=
    summable_int_iff_summable_nat_and_neg.2 ⟨by simpa only [Int.cast_natCast] using hN,
      by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hN⟩
  have hSum : Summable G := hZ.mul_left _
  refine ⟨∑' n : ℤ, G n, tsum_nonneg hG, fun y ↦ ?_⟩
  rw [wrappedGaussianPDF, ENNReal.ofReal_tsum_of_nonneg hG hSum]
  apply ENNReal.tsum_le_tsum
  intro n
  apply ENNReal.ofReal_le_ofReal
  let x := liftedCoordinate L y
  let a := (n : ℝ) * L.val
  have hx : x ∈ Set.Ico 0 L.val := liftedCoordinate_mem_Ico L y
  have hx2 : x ^ 2 ≤ L.val ^ 2 := pow_le_pow_left₀ hx.1 hx.2.le _
  have hsq : -(x + a) ^ 2 ≤ L.val ^ 2 - a ^ 2 / 2 := by
    nlinarith only [hx2, sq_nonneg (a + 2 * x)]
  have hexp : -(x + a) ^ 2 / (2 * (v : ℝ)) ≤ B + -K * (n : ℝ) ^ 2 := by
    calc
      _ ≤ (L.val ^ 2 - a ^ 2 / 2) / (2 * (v : ℝ)) := div_le_div_of_nonneg_right hsq (by positivity)
      _ = _ := by dsimp only [B, K, a]; field_simp; ring
  change gaussianPDFReal 0 v (x + a) ≤ G n
  rw [gaussianPDFReal, sub_zero]
  change A * Real.exp (-(x + a) ^ 2 / (2 * (v : ℝ))) ≤ G n
  calc
    _ ≤ A * Real.exp (B + -K * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hA
    _ = G n := by rw [Real.exp_add, ← mul_assoc]

/-- The wrapped Gaussian measure is bounded by a finite multiple of the
one-coordinate volume. -/
theorem map_gaussianReal_torusCoordinate_le (L : SideLength) {v : ℝ≥0} (hv : 0 < v) :
    ∃ C : ℝ, 0 ≤ C ∧
      (gaussianReal 0 v).map (fun x : ℝ ↦ (x : AddCircle L.val)) ≤
        ENNReal.ofReal C • (volume : Measure (AddCircle L.val)) := by
  obtain ⟨C, hC, h⟩ := wrappedGaussianPDF_bounded L hv
  refine ⟨C, hC, ?_⟩
  rw [map_gaussianReal_torusCoordinate L hv, ← withDensity_const]
  exact withDensity_mono (Filter.Eventually.of_forall h)

end
end BoseEinstein
