import BoseEinstein.TorusShellVolume
import BoseEinstein.ProductDensities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A uniform exponential envelope integral

The torus quotient has a centered volume chart. Its radial exponential
is bounded by an integrable product of one-dimensional exponentials.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem integrable_exp_neg_mul_abs {k : ℝ} (hk : 0 < k) :
    Integrable (fun x : ℝ ↦ Real.exp (-k * |x|)) volume := by
  let f (x : ℝ) := Real.exp (-k * |x|)
  have hL : IntegrableOn f (Iic (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Iic hk 0).congr_fun (fun x hx ↦ ?_) measurableSet_Iic
    dsimp only [f]
    rw [abs_of_nonpos (mem_Iic.mp hx)]
    congr 1
    ring
  have hR : IntegrableOn f (Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only [f]
    rw [abs_of_pos (mem_Ioi.mp hx)]
  have hU := hL.union hR
  rwa [Iic_union_Ioi, integrableOn_univ] at hU

private theorem position_expDecay_le_coordinate_prod (c : ℝ) (hc : 0 < c) (p : Position) :
    ENNReal.ofReal (Real.exp (-c * ‖p‖)) ≤ ∏ j : Fin 3, ENNReal.ofReal (Real.exp (-(c / 3) * |p j|)) := by
  have hCoord (j : Fin 3) : |p j| ≤ ‖p‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le p j
  have hSum : (∑ j : Fin 3, |p j|) ≤ 3 * ‖p‖ := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun j _ ↦ hCoord j)
  have hExp : -c * ‖p‖ ≤ -(c / 3) * ∑ j : Fin 3, |p j| := by
    calc
      _ = -(c / 3) * (3 * ‖p‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left hSum (neg_nonpos.mpr (div_nonneg hc.le (by norm_num)))
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum, ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExp)

/-- The volume integral of an exponential distance envelope is bounded
uniformly in the center and the side length. -/
theorem exists_uniform_lintegral_torusExponential_le {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (L : SideLength) (x : Torus L),
      (∫⁻ y : Torus L, ENNReal.ofReal (Real.exp (-c * torusDistance L x y))) ≤ A := by
  let k := c / 3
  let f (x : ℝ) := ENNReal.ofReal (Real.exp (-k * |x|))
  let A := ∏ _j : Fin 3, ∫⁻ x, f x
  have hf : Measurable f := ((continuous_const.mul continuous_abs).rexp).measurable.ennreal_ofReal
  have hFin : (∫⁻ x, f x) ≠ ∞ := by
    have hI : Integrable (fun x : ℝ ↦ Real.exp (-k * |x|)) volume :=
      integrable_exp_neg_mul_abs (div_pos hc (by norm_num))
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_ne_top
  refine ⟨A, ENNReal.prod_ne_top (fun _ _ ↦ hFin), fun L x ↦ ?_⟩
  let G (p : Position) := ∏ j : Fin 3, f (p j)
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hJ (j : Fin 3) : Measurable (fun p : Position ↦ p j) := (measurable_pi_apply j).comp e.measurable
  have hG : Measurable G := Finset.measurable_fun_prod _ (fun j _ ↦ hf.comp (hJ j))
  have hMP := PiLp.volume_preserving_toLp (Fin 3)
  have hDecay : Measurable (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-c * u))) :=
    ((continuous_const.mul continuous_id).rexp).measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ p : Position, ENNReal.ofReal (Real.exp (-c * ‖p‖)) :=
      lintegral_torusDistance_le_position L x hDecay
    _ ≤ ∫⁻ p : Position, G p := lintegral_mono (position_expDecay_le_coordinate_prod c hc)
    _ = ∫⁻ y : Fin 3 → ℝ, ∏ j : Fin 3, f (y j) := (hMP.lintegral_comp hG).symm
    _ = _ := lintegral_fintype_prod_ennreal (fun _ ↦ (volume : Measure ℝ)) (fun _ ↦ f) (fun _ ↦ hf)

end
end BoseEinstein
