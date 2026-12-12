import BoseEinstein.HalfPeriodIncrements
import OAI.Analysis.HardSphere.Bridges.WienerGaussian

/-!
# The free reference law of the difference of two increments

The two paths are independent. A rotation of the product of the two
centered Wiener laws identifies their difference with a single free path
with twice the variance.
-/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener

noncomputable section

private theorem wiener_integral_id_eq_zero :
    (∫ ω : C(Time, ℝ), ω ∂wiener) = 0 := by
  ext u
  let L : C(Time, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ u
  change L (∫ ω : C(Time, ℝ), ω ∂wiener) = 0
  rw [← L.integral_comp_comm (φ := fun f : C(Time, ℝ) ↦ f) (IsGaussian.integrable_id (μ := wiener))]
  have hMap : wiener.map (fun ω : C(Time, ℝ) ↦ ω u) = gaussianReal 0 (u : ℝ).toNNReal := by
    simpa using (wiener_projection_law (fun _ : Unit ↦ (1:ℝ)) (fun _ ↦ u)).map_eq
  change (∫ ω : C(Time, ℝ), ω u ∂wiener) = 0
  rw [← integral_map (φ := fun f : C(Time, ℝ) ↦ f u)
    (f := fun x : ℝ ↦ x) (continuous_eval_const u).measurable.aemeasurable (by fun_prop), hMap]
  exact integral_id_gaussianReal

set_option maxHeartbeats 500000 in
private theorem freeIncrementCoordinateLaw_prod_map_sub {t : ℝ} (ht : 0 ≤ t) :
    ((freeIncrementCoordinateLaw t).prod (freeIncrementCoordinateLaw t)).map
      (fun p : C(Time, ℝ) × C(Time, ℝ) ↦ p.1 - p.2) = freeIncrementCoordinateLaw (2*t) := by
  let E := C(Time, ℝ)
  let S (d : ℝ) (ω : E) := Real.sqrt (2*d) • ω
  let G (p : E × E) := p.1 - p.2
  let R : E × E →L[ℝ] E × E := ContinuousLinearMap.rotation (-(Real.pi / 4))
  have hS (d : ℝ) : Measurable (S d) := by unfold S; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hR : (wiener.prod wiener).map R = wiener.prod wiener :=
    IsGaussian.map_rotation_eq_self wiener_integral_id_eq_zero _
  have h4 : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hc : Real.sqrt (2*(2*t)) * (Real.sqrt 2 / 2) = Real.sqrt (2*t) := by
    calc
      _ = Real.sqrt (2*(2*t)*2) / 2 := by rw [Real.sqrt_mul (by positivity : 0 ≤ 2*(2*t))]; ring
      _ = Real.sqrt (4*(2*t)) / 2 := by congr 2; ring
      _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ)), h4]; ring
  have he : G ∘ Prod.map (S t) (S t) = (S (2*t) ∘ Prod.fst) ∘ R := by
    funext p
    change Real.sqrt (2*t) • p.1 - Real.sqrt (2*t) • p.2 = Real.sqrt (2*(2*t)) • (R p).1
    have hR₁ : (R p).1 = (Real.sqrt 2 / 2) • (p.1 - p.2) := by
      rw [smul_sub]
      simp only [R, ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four, neg_smul, sub_eq_add_neg]
    rw [hR₁, smul_smul, hc, smul_sub]
  change ((wiener.map (S t)).prod (wiener.map (S t))).map G = wiener.map (S (2*t))
  rw [Measure.map_prod_map _ _ (hS t) (hS t), Measure.map_map hG ((hS t).prodMap (hS t)),
    he, ← Measure.map_map ((hS (2*t)).comp measurable_fst) R.continuous.measurable, hR]
  change (wiener.prod wiener).map (S (2*t) ∘ Prod.fst) = wiener.map (S (2*t))
  rw [← Measure.map_map (hS (2*t)) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- The difference of two independent free half-period increments has
the free law at twice the duration. -/
theorem freeHalfIncrementLaw_prod_map_sub {t : ℝ} (ht : 0 ≤ t) :
    ((freeHalfIncrementLaw t).prod (freeHalfIncrementLaw t)).map
      (fun p : HalfIncrementPath × HalfIncrementPath ↦ p.1 - p.2) =
        freeHalfIncrementLaw (2*t) := by
  let E := C(Time, ℝ)
  let G (p : HalfIncrementPath × HalfIncrementPath) := p.1 - p.2
  have hG : Measurable G := by unfold G; fun_prop
  have h := measurePreserving_arrowProdEquivProdArrow E E (Fin 3)
    (fun _ ↦ freeIncrementCoordinateLaw t) (fun _ ↦ freeIncrementCoordinateLaw t)
  change ((Measure.pi (fun _ : Fin 3 ↦ freeIncrementCoordinateLaw t)).prod
    (Measure.pi (fun _ : Fin 3 ↦ freeIncrementCoordinateLaw t))).map G =
      Measure.pi (fun _ : Fin 3 ↦ freeIncrementCoordinateLaw (2*t))
  rw [← h.map_eq, Measure.map_map hG h.measurable]
  change (Measure.pi (fun _ : Fin 3 ↦ (freeIncrementCoordinateLaw t).prod (freeIncrementCoordinateLaw t))).map
    (fun p j ↦ (p j).1 - (p j).2) = _
  rw [Measure.pi_map_pi (fun _ ↦
    (show Measurable (fun p : E × E ↦ p.1 - p.2) from by fun_prop).aemeasurable)]
  exact congrArg (fun μ : Measure E ↦ Measure.pi (fun _ : Fin 3 ↦ μ))
    (freeIncrementCoordinateLaw_prod_map_sub ht)

end
end BoseEinstein
