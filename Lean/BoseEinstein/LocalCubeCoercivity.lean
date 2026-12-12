import BoseEinstein.Model

/-!
# One-partner coercivity from a local fluctuation estimate
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

theorem norm_sq_add_le_two {F : Type*} [NormedAddCommGroup F] (x y : F) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖x‖ - ‖y‖)])

set_option maxHeartbeats 1000000 in
/-- A positive potential mass controls the average wave; the unweighted
and weighted fluctuations control the difference from that average. -/
theorem localCube_coercivity_of_fluctuation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (w : X → ℂ) (V : X → ℝ) (c : ℂ)
    {l u c₀ C₀ C₁ K : ℝ} (hl : 0 < l) (hu : 0 < u) (hul : u ≤ l)
    (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K)
    (hVol : μ.real Set.univ = l ^ 3) (hV₀ : 0 ≤ᵐ[μ] V)
    (hV : Integrable V μ) (hWV : Integrable (fun x ↦ V x * ‖w x‖ ^ 2) μ)
    (hDV : Integrable (fun x ↦ V x * ‖w x - c‖ ^ 2) μ)
    (hW : Integrable (fun x ↦ ‖w x‖ ^ 2) μ) (hD : Integrable (fun x ↦ ‖w x - c‖ ^ 2) μ)
    (hMass : c₀ * u ≤ ∫ x, V x ∂μ)
    (hWeightedFluctuation : (∫ x, V x * ‖w x - c‖ ^ 2 ∂μ) ≤ C₁ * K)
    (hFluctuation : (∫ x, ‖w x - c‖ ^ 2 ∂μ) ≤ C₀ * l ^ 2 * K) :
    (u / l ^ 3) * (∫ x, ‖w x‖ ^ 2 ∂μ) ≤
      (4 / c₀) * (∫ x, V x * ‖w x‖ ^ 2 ∂μ) + (4 * C₁ / c₀ + 2 * C₀) * K := by
  let W := ∫ x, ‖w x‖ ^ 2 ∂μ
  let D := ∫ x, ‖w x - c‖ ^ 2 ∂μ
  let Q := ∫ x, V x * ‖w x‖ ^ 2 ∂μ
  let R := ∫ x, V x * ‖w x - c‖ ^ 2 ∂μ
  have hCpt (x : X) : ‖c‖ ^ 2 ≤ 2 * ‖w x‖ ^ 2 + 2 * ‖w x - c‖ ^ 2 := by
    have h := norm_sq_add_le_two (w x) (c - w x)
    rw [show w x + (c - w x) = c by ring, norm_sub_rev c (w x)] at h
    exact h
  have hCint : (∫ x, V x ∂μ) * ‖c‖ ^ 2 ≤ 2 * Q + 2 * R := by
    have h := integral_mono_ae (hV.mul_const (‖c‖ ^ 2)) ((hWV.const_mul 2).add (hDV.const_mul 2)) (by
      filter_upwards [hV₀] with x hx
      have hh := mul_le_mul_of_nonneg_left (hCpt x) hx
      change V x * ‖c‖ ^ 2 ≤ 2 * (V x * ‖w x‖ ^ 2) + 2 * (V x * ‖w x - c‖ ^ 2)
      linarith only [hh])
    change (∫ x, V x * ‖c‖ ^ 2 ∂μ) ≤ (∫ x, 2 * (V x * ‖w x‖ ^ 2) + 2 * (V x * ‖w x - c‖ ^ 2) ∂μ) at h
    rwa [integral_mul_const, integral_add (hWV.const_mul 2) (hDV.const_mul 2),
      integral_const_mul, integral_const_mul] at h
  have hMean : u * ‖c‖ ^ 2 ≤ (2 / c₀) * (Q + C₁ * K) := by
    have hh := mul_le_mul_of_nonneg_right hMass (sq_nonneg ‖c‖)
    have hUpper : c₀ * u * ‖c‖ ^ 2 ≤ 2 * Q + 2 * (C₁ * K) :=
      hh.trans (hCint.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hWeightedFluctuation (by norm_num))))
    have hLower : (u * ‖c‖ ^ 2) * c₀ ≤ 2 * Q + 2 * (C₁ * K) := by linarith only [hUpper]
    exact ((le_div_iff₀ hc₀).2 hLower).trans_eq (by ring)
  have hWint : W ≤ 2 * D + (2 * ‖c‖ ^ 2) * l ^ 3 := by
    have h := integral_mono_ae hW ((hD.const_mul 2).add (integrable_const (2 * ‖c‖ ^ 2))) (by
      apply Filter.Eventually.of_forall
      intro x
      have hh := norm_sq_add_le_two (w x - c) c
      rwa [sub_add_cancel] at hh)
    change W ≤ (∫ x, 2 * ‖w x - c‖ ^ 2 + 2 * ‖c‖ ^ 2 ∂μ) at h
    rw [integral_add (hD.const_mul 2) (integrable_const (2 * ‖c‖ ^ 2)), integral_const_mul,
      integral_const, hVol, smul_eq_mul, mul_comm (l ^ 3)] at h
    exact h
  have hDl : u / l ^ 3 * D ≤ C₀ * K := by
    calc
      _ ≤ (u / l ^ 3) * (C₀ * l ^ 2 * K) :=
        mul_le_mul_of_nonneg_left hFluctuation (div_nonneg hu.le (pow_nonneg hl.le _))
      _ = (u / l) * (C₀ * K) := by field_simp [hl.ne']
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hC₀ hK) ((div_le_one hl).2 hul)
  change u / l ^ 3 * W ≤ (4 / c₀) * Q + (4 * C₁ / c₀ + 2 * C₀) * K
  refine (mul_le_mul_of_nonneg_left hWint (div_nonneg hu.le (pow_nonneg hl.le _))).trans ?_
  calc
    _ = 2 * (u / l ^ 3 * D) + 2 * (u * ‖c‖ ^ 2) := by field_simp [hl.ne']
    _ ≤ 2 * (C₀ * K) + 2 * ((2 / c₀) * (Q + C₁ * K)) :=
      add_le_add (mul_le_mul_of_nonneg_left hDl (by norm_num)) (mul_le_mul_of_nonneg_left hMean (by norm_num))
    _ = _ := by ring

end
end BoseEinstein
