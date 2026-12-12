import BoseEinstein.DeletionTransportArmGaussian

/-!
# The winding correction to the direct Gaussian

For lifts within a quarter of the box length, each nonzero winding loses
at least half the square of its displacement. A geometric sum bounds the
combined contribution of positive and negative windings in each direction.
-/

namespace BoseEinstein

open ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

/-- A one-coordinate bound for the winding contributions relative to the direct Gaussian. -/
def deletionTerminalWindingRemainder (L : SideLength) (t : ℝ) : ℝ :=
  let q := Real.exp (-(L.val ^ 2 / (8 * t)))
  2 * q / (1 - q)

private theorem deletionTerminalWindingRatio_lt_one (L : SideLength) {t : ℝ} (ht : 0 < t) :
    Real.exp (-(L.val ^ 2 / (8 * t))) < 1 :=
  Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (pow_pos L.property _) (by positivity)))

theorem deletionTerminalWindingRemainder_nonneg (L : SideLength) {t : ℝ} (ht : 0 < t) :
    0 ≤ deletionTerminalWindingRemainder L t :=
  div_nonneg (by positivity) (sub_pos.mpr (deletionTerminalWindingRatio_lt_one L ht)).le

/-- A quarter-box lift leaves at least half the squared winding displacement in the exponent. -/
theorem deletionTerminalWinding_square_le (L : SideLength) {z : ℝ} (hz : |z| ≤ L.val / 4)
    (n : ℤ) : z ^ 2 + ((n : ℝ) * L.val) ^ 2 / 2 ≤ (z + (n : ℝ) * L.val) ^ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  let a := (n : ℝ) * L.val
  change z ^ 2 + a ^ 2 / 2 ≤ (z + a) ^ 2
  have hN : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hL : L.val ≤ |a| := by
    rw [show a = (n : ℝ) * L.val from rfl, abs_mul, abs_of_pos L.property]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN L.property.le
  have hZ : |z| ≤ |a| / 4 := hz.trans (div_le_div_of_nonneg_right hL (by norm_num))
  have hScaled := mul_le_mul_of_nonneg_right hZ (abs_nonneg a)
  rw [div_mul_eq_mul_div, ← pow_two, sq_abs] at hScaled
  have hCross := neg_abs_le (z * a)
  rw [abs_mul] at hCross
  nlinarith only [hScaled, hCross]

private theorem tsum_ofReal_pow_natAbs {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) :
    (∑' n : ℤ, ENNReal.ofReal (q ^ n.natAbs)) = ENNReal.ofReal (1 + 2 * q / (1 - q)) := by
  have hNat := summable_geometric_of_lt_one hq₀ hq
  have hInt : Summable (fun n : ℤ ↦ q ^ n.natAbs) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa only [Int.natAbs_natCast] using hNat,
        by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hNat⟩
  have hShift : Summable (fun n : ℕ ↦ q ^ (n + 1)) := by
    simpa only [pow_succ'] using hNat.mul_left q
  have hReal : (∑' n : ℤ, q ^ n.natAbs) = 1 + 2 * q / (1 - q) := by
    calc
      _ = ∑' n : ℕ, (q ^ (n : ℤ).natAbs + q ^ (-((n : ℤ) + 1)).natAbs) :=
        (tsum_nat_add_neg_add_one hInt).symm
      _ = (∑' n : ℕ, q ^ n) + ∑' n : ℕ, q ^ (n + 1) := by
        simpa only [← Int.natCast_succ, Int.natAbs_neg, Int.natAbs_natCast] using hNat.tsum_add hShift
      _ = _ := by
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq]
        field_simp [(sub_pos.mpr hq).ne']
        ring
  calc
    _ = ENNReal.ofReal (∑' n : ℤ, q ^ n.natAbs) :=
      (ENNReal.ofReal_tsum_of_nonneg (f := fun n : ℤ ↦ q ^ n.natAbs)
        (fun n ↦ pow_nonneg hq₀ n.natAbs) hInt).symm
    _ = _ := congrArg ENNReal.ofReal hReal

private theorem deletionTerminal_wrappedGaussianPDF_le (L : SideLength) {t : ℝ} (ht : 0 < t)
    (z : ℝ) (hz : |z| ≤ L.val / 4) :
    wrappedGaussianPDF L (2 * t).toNNReal (z : AddCircle L.val) ≤
      gaussianPDF 0 (2 * t).toNNReal z * ENNReal.ofReal (1 + deletionTerminalWindingRemainder L t) := by
  let q := Real.exp (-(L.val ^ 2 / (8 * t)))
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hq : q < 1 := deletionTerminalWindingRatio_lt_one L ht
  rw [wrappedGaussianPDF_coe]
  calc
    _ ≤ ∑' n : ℤ, gaussianPDF 0 (2 * t).toNNReal z * ENNReal.ofReal (q ^ n.natAbs) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have hN : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hh : ((n.natAbs : ℤ) : ℝ) ≤ ((n ^ 2 : ℤ) : ℝ) :=
          Int.cast_le.mpr (Int.natAbs_le_self_sq n)
        simpa only [Int.cast_natCast, Int.cast_pow] using hh
      have hLoss : z ^ 2 + (n.natAbs : ℝ) * L.val ^ 2 / 2 ≤ (z + (n : ℝ) * L.val) ^ 2 := by
        apply le_trans _ (deletionTerminalWinding_square_le L hz n)
        rw [mul_pow]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hN (sq_nonneg L.val)) (by norm_num : (0 : ℝ) ≤ 2))
      have hExponent : -(z + (n : ℝ) * L.val) ^ 2 / (4 * t) ≤
          -z ^ 2 / (4 * t) + (n.natAbs : ℝ) * -(L.val ^ 2 / (8 * t)) := by
        calc
          _ ≤ -(z ^ 2 + (n.natAbs : ℝ) * L.val ^ 2 / 2) / (4 * t) :=
            div_le_div_of_nonneg_right (neg_le_neg hLoss) (by positivity)
          _ = _ := by field_simp [ht.ne']; ring
      change ENNReal.ofReal (gaussianPDFReal 0 (2 * t).toNNReal (z + (n : ℝ) * L.val)) ≤
        ENNReal.ofReal (gaussianPDFReal 0 (2 * t).toNNReal z) * ENNReal.ofReal (q ^ n.natAbs)
      rw [gaussianPDFReal_eq_euclideanHeatDensity ht.le, gaussianPDFReal_eq_euclideanHeatDensity ht.le,
        ← ENNReal.ofReal_mul (euclideanHeatDensity_nonneg t z)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ *
            Real.exp (-z ^ 2 / (4 * t) + (n.natAbs : ℝ) * -(L.val ^ 2 / (8 * t))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (by positivity)
        _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, ← mul_assoc]; rfl
    _ = _ := by rw [ENNReal.tsum_mul_left, tsum_ofReal_pow_natAbs hq₀ hq]; rfl

/-- Uniform relative winding bound for the three-dimensional free torus heat kernel. -/
theorem freeTorusHeatKernel_le_deletionArmDirectGaussian_mul_winding (L : SideLength) {t : ℝ}
    (ht : 0 < t) (a x : Torus L) (z : Fin 3 → ℝ)
    (hz : ∀ j, (z j : AddCircle L.val) = x j - a j) (hQuarter : ∀ j, |z j| ≤ L.val / 4) :
    freeTorusHeatKernel L t a x ≤
      deletionArmDirectGaussian t z * ENNReal.ofReal ((1 + deletionTerminalWindingRemainder L t) ^ 3) := by
  let B := ENNReal.ofReal (1 + deletionTerminalWindingRemainder L t)
  calc
    _ ≤ ∏ j : Fin 3, gaussianPDF 0 (2 * t).toNNReal (z j) * B := by
      apply Finset.prod_le_prod
      intro j _
      rw [← hz j]
      exact deletionTerminal_wrappedGaussianPDF_le L ht (z j) (hQuarter j)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow (add_nonneg zero_le_one (deletionTerminalWindingRemainder_nonneg L ht))]
      rfl

end
end BoseEinstein
