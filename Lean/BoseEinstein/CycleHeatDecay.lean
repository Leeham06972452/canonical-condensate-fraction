import BoseEinstein.TorusHeatConvolution
import BoseEinstein.Renewal

/-!
# Exponential spatial decay of geometrically weighted cycle kernels

The Gaussian exponent pays for the displacement of each image and
retains a geometric bound in the cycle length. The sum over images
is uniform over boxes whose sides are at least one.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

private theorem exponential_image_summable {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ ↦ Real.exp (-(c / 2) * |(n : ℝ)|)) := by
  have h : Summable (fun n : ℕ ↦ Real.exp (-(c / 2) * (n : ℝ))) :=
    Real.summable_exp_nat_mul_of_ge (by linarith) (fun _ ↦ le_rfl)
  have hAbs (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨
    by simpa only [Int.cast_natCast, hAbs] using h,
    by simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, hAbs] using h⟩

private theorem wrap_weight_exp_le {β a c : ℝ} (hβ : 0 < β) (ha : 0 < a) (hc : 0 < c)
    (hc₂ : c ^ 2 ≤ a / (2 * β)) :
    ∃ C > (0 : ℝ), ∀ (L : SideLength), 1 ≤ L.val → ∀ k : ℕ, 0 < k →
      ∀ z : AddCircle L.val,
        ENNReal.ofReal (Real.exp (-a * (k : ℝ))) * wrappedGaussianPDF L (2 * ((k : ℝ) * β)).toNNReal z ≤
          ENNReal.ofReal (C * Real.exp (-(a * (k : ℝ) / 2)) * Real.exp (-(c / 2 * ‖z‖))) := by
  let D (n : ℤ) := Real.exp (-(c / 2) * |(n : ℝ)|)
  let P := (Real.sqrt (4 * Real.pi * β))⁻¹
  let B := ∑' n, D n
  have hP : 0 < P := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hD (n : ℤ) : 0 ≤ D n := Real.exp_nonneg _
  have hSum : Summable D := exponential_image_summable hc
  have hB : 0 < B := (Real.exp_pos _).trans_le (hSum.le_tsum 0 (fun j _ ↦ hD j))
  refine ⟨P * Real.exp (c / 2) * B, mul_pos (mul_pos hP (Real.exp_pos _)) hB, ?_⟩
  intro L hL k hk z
  let x := liftedCoordinate L z
  let t := (k : ℝ) * β
  let z₀ := Real.exp (-a * (k : ℝ))
  let A := P * Real.exp (c / 2) * Real.exp (-(a * (k : ℝ) / 2)) * Real.exp (-(c / 2 * ‖z‖))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hκ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ht : 0 < t := mul_pos hκ hβ
  have hβt : β ≤ t := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' hβ.le
  have hx := liftedCoordinate_mem_Ico L z
  have hπ : (x : AddCircle L.val) = z := (AddCircle.equivIco L.val 0).symm_apply_apply z
  have hWrap := wrappedGaussianPDF_coe L (2 * t).toNNReal x
  rw [hπ] at hWrap
  change ENNReal.ofReal z₀ * wrappedGaussianPDF L (2 * t).toNNReal z ≤ _
  rw [hWrap, ← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' n : ℤ, ENNReal.ofReal (A * D n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      let w := x + (n : ℝ) * L.val
      have hProj : (w : AddCircle L.val) = z := by
        dsimp only [w]
        rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul,
          AddCircle.coe_period, zsmul_zero, add_zero, hπ]
      have hNorm : ‖z‖ ≤ |w| := by
        rw [← hProj, ← Real.norm_eq_abs]
        exact QuotientAddGroup.norm_mk_le_norm
      have hInt : |(n : ℝ)| ≤ |w| + 1 := by
        have h₀ := abs_sub w x
        rw [show w - x = (n : ℝ) * L.val from by dsimp only [w]; ring,
          abs_mul, abs_of_nonneg L.property.le, abs_of_nonneg hx.1] at h₀
        calc
          _ ≤ |w| / L.val + 1 := by
            rw [← sub_le_iff_le_add]
            apply (le_div_iff₀ L.property).mpr
            nlinarith [hx.2]
          _ ≤ _ := add_le_add (div_le_self (abs_nonneg _) hL) le_rfl
      have hC : c ^ 2 ≤ 2 * a * (1 / (4 * β)) := by
        convert hc₂ using 1
        ring
      have hexp := cycle_gaussian_le_exp (t := (k : ℝ)) (b := 1 / (4 * β)) (r := |w|) hκ ha hC
      have hs : (k : ℝ) * a + (1 / (4 * β)) * |w| ^ 2 / (k : ℝ) =
          a * (k : ℝ) + w ^ 2 / (4 * t) := by
        rw [sq_abs]
        dsimp only [t]
        field_simp
      rw [hs, mul_comm (k : ℝ) a] at hexp
      have hExp : Real.exp (-(c * |w|)) ≤
          Real.exp (c / 2) * Real.exp (-(c / 2 * ‖z‖)) * D n := by
        dsimp only [D]
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add hNorm hInt) (show 0 ≤ c / 2 by positivity)]
      have hPref : (Real.sqrt (4 * Real.pi * t))⁻¹ ≤ P :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left hβt (by positivity)))
      change ENNReal.ofReal z₀ * ENNReal.ofReal (gaussianPDFReal 0 (2 * t).toNNReal w) ≤ _
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), gaussianPDFReal_eq_euclideanHeatDensity ht.le]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(a * (k : ℝ) + w ^ 2 / (4 * t))) := by
          unfold euclideanHeatDensity
          rw [show -(a * (k : ℝ) + w ^ 2 / (4 * t)) = -a * (k : ℝ) + -w ^ 2 / (4 * t) by ring,
            Real.exp_add]
          ring
        _ ≤ P * (Real.exp (-(a * (k : ℝ) / 2)) * Real.exp (-(c * |w|))) :=
          mul_le_mul hPref hexp (Real.exp_nonneg _) hP.le
        _ ≤ P * (Real.exp (-(a * (k : ℝ) / 2)) *
              (Real.exp (c / 2) * Real.exp (-(c / 2 * ‖z‖)) * D n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _)) hP.le
        _ = _ := by dsimp only [A]; ring
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hA (hD n)) (hSum.mul_left A),
        tsum_mul_left]
      congr 1
      dsimp only [A, B]
      ring

private theorem torusDistance_le_sum_coordinateDist (L : SideLength) (x y : Torus L) :
    torusDistance L x y ≤ ∑ j : Fin 3, dist (y j) (x j) := by
  simp only [torusDistance, dist_comm (x _) (y _), Fin.sum_univ_three]
  let d₀ := dist (y 0) (x 0)
  let d₁ := dist (y 1) (x 1)
  let d₂ := dist (y 2) (x 2)
  change Real.sqrt (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) ≤ d₀ + d₁ + d₂
  have h₀ : 0 ≤ d₀ := dist_nonneg
  have h₁ : 0 ≤ d₁ := dist_nonneg
  have h₂ : 0 ≤ d₂ := dist_nonneg
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg h₀ h₁, mul_nonneg h₀ h₂, mul_nonneg h₁ h₂]

/-- A geometric cycle weight leaves a summable bound in the length and an exponential bound in distance. -/
theorem exists_cycleHeat_exponential_envelope {β z : ℝ} (hβ : 0 < β) (hz : 0 < z) (hz₁ : z < 1) :
    ∃ C c q : ℝ, 0 < C ∧ 0 < c ∧ 0 < q ∧ q < 1 ∧
      ∀ (L : SideLength), 1 ≤ L.val → ∀ k : ℕ, 0 < k → ∀ x y : Torus L,
        ENNReal.ofReal (z ^ k) * freeTorusHeatKernel L ((k : ℝ) * β) x y ≤
          ENNReal.ofReal (C * q ^ k * Real.exp (-c * torusDistance L x y)) := by
  let a := -Real.log z / 3
  let c := Real.sqrt (a / (2 * β))
  let q := Real.exp (-(3 * a / 2))
  have ha : 0 < a := div_pos (neg_pos.mpr (Real.log_neg hz hz₁)) (by norm_num)
  have hc : 0 < c := Real.sqrt_pos.mpr (by dsimp only [a]; positivity)
  have hc₂ : c ^ 2 ≤ a / (2 * β) := by
    dsimp only [c]
    rw [Real.sq_sqrt (by positivity)]
  obtain ⟨C, hC, h⟩ := wrap_weight_exp_le hβ ha hc hc₂
  refine ⟨C ^ 3, c / 2, q, by positivity, by positivity, Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity : 0 < 3 * a / 2)), ?_⟩
  intro L hL k hk x y
  let d (j : Fin 3) := ‖y j - x j‖
  let Q := C * Real.exp (-(a * (k : ℝ) / 2))
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hW : (ENNReal.ofReal (Real.exp (-a * (k : ℝ)))) ^ 3 = ENNReal.ofReal (z ^ k) := by
    have hEq : Real.exp (-a * (k : ℝ)) ^ (3 : ℕ) = z ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_log hz, ← Real.exp_nat_mul]
      congr 1
      unfold a
      ring
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), hEq]
  have hQpow : Q ^ 3 = C ^ 3 * q ^ k := by
    unfold Q q
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 2
    ring
  calc
    _ = ∏ j : Fin 3, ENNReal.ofReal (Real.exp (-a * (k : ℝ))) *
        wrappedGaussianPDF L (2 * ((k : ℝ) * β)).toNNReal (y j - x j) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hW]
      rfl
    _ ≤ ∏ j : Fin 3, ENNReal.ofReal (Q * Real.exp (-(c / 2 * d j))) :=
      Finset.prod_le_prod (fun j _ ↦ h L hL k hk (y j - x j))
    _ = ENNReal.ofReal (C ^ 3 * q ^ k * Real.exp (-(c / 2) * ∑ j : Fin 3, d j)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ mul_nonneg hQ (Real.exp_nonneg _)),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hQpow, ← Real.exp_sum, Finset.mul_sum]
      congr 2
      exact congrArg Real.exp (Finset.sum_congr rfl (fun _ _ ↦ (neg_mul _ _).symm))
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hd : torusDistance L x y ≤ ∑ j : Fin 3, d j := by
        simpa only [d, dist_eq_norm] using torusDistance_le_sum_coordinateDist L x y
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr (by positivity))))
        (mul_nonneg (pow_nonneg hC.le _) (pow_nonneg (Real.exp_nonneg _) _))

end
end BoseEinstein
