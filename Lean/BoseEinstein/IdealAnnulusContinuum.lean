import BoseEinstein.IdealAnnulusDensity
import BoseEinstein.ProductDensities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The continuum ideal density

Expanding the Bose factor into a positive Gaussian series gives the
three-dimensional ideal density. The same integrable Bose function
controls the omitted momenta when the annulus expands.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

noncomputable section

/-- The integral of a three-dimensional Gaussian on the momentum coordinates. -/
theorem lintegral_momentumGaussian {a : ℝ} (ha : 0 < a) :
    (∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal (Real.exp (-a * momentumEuclideanNorm x ^ 2))) =
      ENNReal.ofReal ((Real.sqrt (Real.pi / a)) ^ 3) := by
  have h1 : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-a * x ^ 2))) =
      ENNReal.ofReal (Real.sqrt (Real.pi / a)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq ha)
      (Filter.Eventually.of_forall (fun _ ↦ Real.exp_nonneg _)), integral_gaussian]
  have hpoint (x : Fin 3 → ℝ) :
      ENNReal.ofReal (Real.exp (-a * momentumEuclideanNorm x ^ 2)) =
        ∏ j : Fin 3, ENNReal.ofReal (Real.exp (-a * x j ^ 2)) := by
    rw [momentumEuclideanNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),
      Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
  simp_rw [hpoint]
  rw [volume_pi, lintegral_fintype_prod_ennreal (fun _ ↦ (volume : Measure ℝ))
    (fun _ x ↦ ENNReal.ofReal (Real.exp (-a * x ^ 2))) (fun _ ↦ by fun_prop), h1]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (Real.sqrt_nonneg _)]

/-- Gaussian functions are integrable in the momentum coordinates. -/
theorem integrable_momentumGaussian {a : ℝ} (ha : 0 < a) :
    Integrable (fun x ↦ Real.exp (-a * momentumEuclideanNorm x ^ 2)) volume := by
  have hc : Continuous (fun x ↦ Real.exp (-a * momentumEuclideanNorm x ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_momentumEuclideanNorm.pow 2))
  exact (lintegral_ofReal_ne_top_iff_integrable hc.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).1
    ((lintegral_momentumGaussian ha).trans_ne ENNReal.ofReal_ne_top)

private theorem hasSum_bose_gaussian {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1) * a)) (boseOccupation a) := by
  let r := Real.exp (-a)
  have hr₀ : 0 ≤ r := Real.exp_nonneg _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos ha)
  have h := (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left r
  have heq : r * (1 - r)⁻¹ = boseOccupation a := by
    simpa only [r, idealGeometricSuccess, sub_sub_cancel, div_eq_mul_inv] using
      idealGeometricSuccess_mean ha.le
  rw [heq] at h
  have hfun : (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1) * a)) = fun n ↦ r * r ^ n := by
    funext n
    dsimp only [r]
    rw [show -((n : ℝ) + 1) * a = -a + (n : ℝ) * (-a) by ring,
      Real.exp_add, Real.exp_nat_mul]
  rw [hfun]
  exact h

/-- The Gaussian heat-kernel integral at the integer multiple `n + 1` of
the inverse temperature, in the rescaled kinetic normalization. -/
theorem gaussian_modeIntegral_factor {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (Real.sqrt (Real.pi / (β * rescaledKineticCoefficient * ((n : ℝ) + 1)))) ^ 3 =
      (2 * Real.pi) ^ 3 * (β ^ (-(3 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hπ : 0 < 2 * Real.pi := by positivity
  have ha : Real.pi / (β * rescaledKineticCoefficient * ((n : ℝ) + 1)) =
      (2 * Real.pi) ^ 2 / (β * ((n : ℝ) + 1)) := by
    unfold rescaledKineticCoefficient
    field_simp [hβ.ne', hn.ne', Real.pi_ne_zero]
    ring
  have hs : (Real.sqrt (β * ((n : ℝ) + 1))) ^ 3 = (β * ((n : ℝ) + 1)) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hβ.le hn.le)]
    norm_num
  rw [ha, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hπ.le, div_pow, hs, div_eq_mul_inv,
    ← Real.rpow_neg (mul_nonneg hβ.le hn.le), Real.mul_rpow hβ.le hn.le]

/-- The massless continuum Bose occupation is integrable and its integral
is the ideal critical density times the inverse lattice-volume factor. -/
theorem integral_continuumIdealBose {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x ↦ boseOccupation (continuumIdealGap β 0 x)) volume ∧
      (∫ x, boseOccupation (continuumIdealGap β 0 x)) =
        (2 * Real.pi) ^ 3 * (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) := by
  let f (x : Fin 3 → ℝ) := boseOccupation (continuumIdealGap β 0 x)
  let a (n : ℕ) := β * rescaledKineticCoefficient * ((n : ℝ) + 1)
  let G (n : ℕ) (x : Fin 3 → ℝ) := ENNReal.ofReal (Real.exp (-a n * momentumEuclideanNorm x ^ 2))
  let v (n : ℕ) := ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  let c := (2 * Real.pi) ^ 3 * β ^ (-(3 / 2 : ℝ))
  have hs : Summable v := by
    simpa only [v, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.2 (by norm_num : -(3 / 2 : ℝ) < -1))
  have hf : Measurable f :=
    ((Real.continuous_exp.comp (continuous_continuumIdealGap β 0)).measurable.sub measurable_const).inv
  have hnonneg (x : Fin 3 → ℝ) : 0 ≤ f x := by
    apply inv_nonneg.mpr
    apply sub_nonneg.mpr
    exact Real.one_le_exp (mul_nonneg hβ.le
      (add_nonneg (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) le_rfl))
  have hG (n : ℕ) : Measurable (G n) := by
    change Measurable (fun x : Fin 3 → ℝ ↦ ENNReal.ofReal (Real.exp (-a n * momentumEuclideanNorm x ^ 2)))
    exact (Real.continuous_exp.comp (continuous_const.mul
      (continuous_momentumEuclideanNorm.pow 2))).measurable.ennreal_ofReal
  have hnot : ∀ᵐ x : Fin 3 → ℝ ∂volume, x ≠ 0 := by
    change ({0}ᶜ : Set (Fin 3 → ℝ)) ∈ ae volume
    exact compl_mem_ae_iff.mpr (measure_singleton (0 : Fin 3 → ℝ))
  have hlin : (∫⁻ x, ENNReal.ofReal (f x)) =
      ENNReal.ofReal ((2 * Real.pi) ^ 3 * (zetaThreeHalves * β ^ (-(3 / 2 : ℝ)))) := by
    calc
      _ = ∫⁻ x, ∑' n, G n x := by
        apply lintegral_congr_ae
        filter_upwards [hnot] with x hx
        have hnx : 0 < momentumEuclideanNorm x :=
          (norm_pos_iff.2 hx).trans_le (coordinate_supNorm_le_momentumEuclideanNorm x)
        have ha₀ : 0 < continuumIdealGap β 0 x := by
          simpa only [continuumIdealGap, add_zero] using
            mul_pos hβ (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hnx))
        have hsum := hasSum_bose_gaussian ha₀
        change ENNReal.ofReal (boseOccupation (continuumIdealGap β 0 x)) = _
        rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.exp_nonneg _) hsum.summable]
        apply tsum_congr
        intro n
        dsimp only [G, a, continuumIdealGap]
        congr 2
        ring
      _ = ∑' n, ∫⁻ x, G n x := lintegral_tsum fun n ↦ (hG n).aemeasurable
      _ = ∑' n, ENNReal.ofReal (c * v n) := by
        apply tsum_congr
        intro n
        have ha : 0 < a n := mul_pos (mul_pos hβ rescaledKineticCoefficient_pos) (by positivity)
        rw [lintegral_momentumGaussian ha, gaussian_modeIntegral_factor hβ n]
        dsimp only [c, v]
        rw [mul_assoc]
      _ = _ := by
        have hc : 0 ≤ c := mul_nonneg (by positivity) (Real.rpow_nonneg hβ.le _)
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ mul_nonneg hc (Real.rpow_nonneg (by positivity) _)) (hs.mul_left c),
          hs.tsum_mul_left c]
        dsimp only [c, v, zetaThreeHalves]
        congr 1
        ring
  have hi : Integrable f volume :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hnonneg)).1 (hlin.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hi, ?_⟩
  have hval := (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnonneg)).trans hlin
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg)
    (mul_nonneg (by positivity) (mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ.le _)))).1 hval

end
end BoseEinstein
