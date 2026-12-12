import BoseEinstein.ScatteringTrialFiniteCoherent
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The full massive Gaussian of coherent mode amplitudes
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

noncomputable section

/-- Variance of a coherent amplitude drawn from the thermal Gaussian. -/
theorem lintegral_scatteringModeCoherentLaw_norm_sq {q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q < 1) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂scatteringModeCoherentLaw q) =
      ENNReal.ofReal (q / (1 - q)) := by
  let v := q / (1 - q)
  have hv : 0 ≤ v := div_nonneg hq (sub_nonneg.mpr hq₁.le)
  have hscale : Measurable (fun z : ℂ ↦ Real.sqrt v • z) := by fun_prop
  have hnorm : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)) := by fun_prop
  rw [scatteringModeCoherentLaw, lintegral_map hnorm hscale]
  have h (z : ℂ) :
      ENNReal.ofReal (‖Real.sqrt v • z‖ ^ 2) = ENNReal.ofReal v * ENNReal.ofReal (‖z‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hv,
      ENNReal.ofReal_mul hv]
  simp_rw [h]
  rw [lintegral_const_mul _ hnorm, lintegral_numberStateHusimiMeasure_norm_sq]
  simp [v]

/-- The massive one-particle heat trace controls the sum of the
variances of the independent Gaussian amplitudes. -/
theorem summable_massiveIdealCoherentVariance (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    Summable (fun k ↦ massiveIdealModeWeight L β m k / (1 - massiveIdealModeWeight L β m k)) := by
  let c := Real.exp (-(β * m))
  have hc : c < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hm))
  have hq (k : Mode) : massiveIdealModeWeight L β m k ≤ c := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))) hβ.le)
  refine ((summable_massiveIdealModeWeight L hβ m).mul_right (1 - c)⁻¹).of_nonneg_of_le
    (fun k ↦ div_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr ((hq k).trans hc.le))) ?_
  intro k
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (sub_pos.mpr hc) (sub_le_sub_left (hq k) 1)

/-- The common probability space coupling all finite thermal Gaussian
mode laws. -/
def scatteringMassiveCoherentModeLaw (L : SideLength) (β m : ℝ) : Measure (Mode → ℂ) :=
  Measure.infinitePi (fun k ↦ scatteringModeCoherentLaw (massiveIdealModeWeight L β m k))

instance (L : SideLength) (β m : ℝ) : IsProbabilityMeasure (scatteringMassiveCoherentModeLaw L β m) := by
  unfold scatteringMassiveCoherentModeLaw
  infer_instance

theorem scatteringMassiveCoherentModeLaw_map_restrict (L : SideLength) (β m : ℝ) (A : Finset Mode) :
    (scatteringMassiveCoherentModeLaw L β m).map A.restrict =
      scatteringFiniteModeCoherentLaw (fun k : A ↦ massiveIdealModeWeight L β m k.val) :=
  Measure.infinitePi_map_restrict _

theorem lintegral_scatteringMassiveCoherentModeLaw_tsum_norm_sq (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    (∫⁻ z, ∑' k, ENNReal.ofReal (‖z k‖ ^ 2) ∂scatteringMassiveCoherentModeLaw L β m) =
      ∑' k, ENNReal.ofReal (massiveIdealModeWeight L β m k / (1 - massiveIdealModeWeight L β m k)) := by
  rw [lintegral_tsum (fun k ↦ ((measurable_pi_apply k).norm.pow_const 2).ennreal_ofReal.aemeasurable)]
  apply tsum_congr
  intro k
  have h_eval := Measure.infinitePi_map_eval
    (fun j ↦ scatteringModeCoherentLaw (massiveIdealModeWeight L β m j)) k
  have hnorm : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)) := by fun_prop
  rw [← lintegral_map hnorm (measurable_pi_apply k), scatteringMassiveCoherentModeLaw, h_eval]
  refine lintegral_scatteringModeCoherentLaw_norm_sq (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr ?_)
  exact neg_neg_of_pos (mul_pos hβ
    (add_pos_of_nonneg_of_pos (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm))

/-- The full product Gaussian produces square-summable mode amplitudes
almost surely for positive inverse temperature and positive gap. -/
theorem ae_memℓp_scatteringMassiveCoherentModeLaw (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    ∀ᵐ z ∂scatteringMassiveCoherentModeLaw L β m, Memℓp z 2 := by
  have hMeas : Measurable (fun z : Mode → ℂ ↦ ∑' k, ENNReal.ofReal (‖z k‖ ^ 2)) :=
    Measurable.tsum (fun k ↦ ((measurable_pi_apply k).norm.pow_const 2).ennreal_ofReal)
  have hI : (∫⁻ z, ∑' k, ENNReal.ofReal (‖z k‖ ^ 2) ∂scatteringMassiveCoherentModeLaw L β m) ≠ ∞ :=
    (lintegral_scatteringMassiveCoherentModeLaw_tsum_norm_sq L hβ hm).trans_ne
      (summable_massiveIdealCoherentVariance L hβ hm).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top hMeas hI] with z hz
  apply memℓp_gen
  have h := ENNReal.summable_toNNReal_of_tsum_ne_top hz.ne
  have he (k : Mode) : ((ENNReal.ofReal (‖z k‖ ^ 2)).toNNReal : ℝ) = ‖z k‖ ^ 2 := by
    exact ENNReal.toReal_ofReal (sq_nonneg _)
  simpa only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two, he]
    using NNReal.summable_coe.mpr h

end
end BoseEinstein

