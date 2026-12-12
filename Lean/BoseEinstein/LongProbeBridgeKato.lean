import BoseEinstein.LongProbeBridgeKatoGaussian
import BoseEinstein.LongProbeBridgeKatoTime

/-!
# The expected action of a short Brownian bridge

The time integral is bounded by the square of the fine length, with a
constant depending on the sparse exponent and the local mass bound.
-/

namespace BoseEinstein

open MeasureTheory Set ProbabilityTheory
open OAI.HardSphere.Wiener (Time)
open OAI.HardSphere.GaussianPacking OAI.HardSphere.Bridge
open scoped ENNReal NNReal

noncomputable section

def bridgeKatoGaussianConstant : ℝ≥0∞ := ENNReal.ofReal (Real.exp 3 * Real.sqrt 2 ^ 3)

private theorem lintegral_bridge_leg_position_le {t r K d : ℝ} (ht : 0 < t)
    (hT : t ≤ 4 * K ^ 2) (hr : 0 < r) (hK : 0 ≤ K) (hd : 0 ≤ d) (x y : Point)
    {f : Point → ℝ≥0∞} (hf : Measurable f) (B M : ℝ≥0∞) (hB : ∀ z, f z ≤ B)
    (hM : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ z in cube c δ, f z ≤ M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d))
    (s : Time) :
    (∫⁻ β, f (leg t x y β s) ∂law) ≤
      (B + bridgeKatoGaussianConstant * M) *
        (katoEndpointProfile (2 * r ^ 2) (d / 2) (t * (s : ℝ)) +
         katoEndpointProfile (2 * r ^ 2) (d / 2) (t * (1 - (s : ℝ)))) := by
  let u : ℝ := min (s : ℝ) (1 - (s : ℝ))
  let a := t * u
  let P := katoEndpointProfile (2 * r ^ 2) (d / 2)
  have hu : 0 ≤ u := le_min s.property.1 (sub_nonneg.mpr s.property.2)
  have hP : P a ≤ P (t * (s : ℝ)) + P (t * (1 - (s : ℝ))) := by
    change P (t * u) ≤ _
    rcases le_total (s : ℝ) (1 - (s : ℝ)) with h | h
    · rw [show u = (s : ℝ) from min_eq_left h]
      exact le_self_add
    · rw [show u = 1 - (s : ℝ) from min_eq_right h]
      exact le_add_self
  refine le_trans (b := (B + bridgeKatoGaussianConstant * M) * P a) ?_
    (mul_le_mul_of_nonneg_left hP zero_le)
  by_cases ha : a ≤ 2 * r ^ 2
  · rw [show P a = 1 from katoEndpointProfile_of_le (mul_nonneg ht.le hu) ha, mul_one]
    exact (lintegral_mono (fun β ↦ hB (leg t x y β s))).trans
      (by rw [lintegral_const, measure_univ, mul_one]; exact le_self_add)
  have ha' := lt_of_not_ge ha
  have hs : 0 < (s : ℝ) := by
    by_contra! h
    have he : u = 0 := le_antisymm ((min_le_left _ _).trans h) hu
    have hpos : 0 < a := (by positivity : 0 < 2 * r ^ 2).trans ha'
    simp [a, he] at hpos
  have hs1 : (s : ℝ) < 1 := by
    by_contra! h
    have he : u = 0 := le_antisymm ((min_le_right _ _).trans (sub_nonpos.mpr h)) hu
    have hpos : 0 < a := (by positivity : 0 < 2 * r ^ 2).trans ha'
    simp [a, he] at hpos
  let v := t * (s : ℝ) * (1 - (s : ℝ))
  let δ := Real.sqrt v
  have hv : 0 < v := by dsimp [v]; positivity
  have hδ : 0 < δ := Real.sqrt_pos.mpr hv
  have haV : a / 2 ≤ v := by
    rcases le_total (s : ℝ) (1 - (s : ℝ)) with h | h
    · dsimp [a, v, u]
      rw [min_eq_left h]
      have hc : 1 / 2 ≤ 1 - (s : ℝ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg ht.le hs.le)]
    · dsimp [a, v, u]
      rw [min_eq_right h]
      have hc : 1 / 2 ≤ (s : ℝ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg ht.le (sub_nonneg.mpr hs1.le))]
  have hδsq : δ ^ 2 = v := Real.sq_sqrt hv.le
  have hrδ : r ≤ δ := by nlinarith [sq_nonneg (r - δ)]
  have hδK : δ ≤ K := by
    have hq : (s : ℝ) * (1 - (s : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((s : ℝ) - 1 / 2)]
    have hvK : v ≤ K ^ 2 := by
      dsimp [v]
      nlinarith [mul_le_mul_of_nonneg_left hq ht.le]
    nlinarith
  have hn : legVariance t s ≠ 0 := (legVariance_pos ht hs hs1).ne'
  have hb : (2 * (legVariance t s : ℝ))⁻¹ = (4 * v)⁻¹ := by
    rw [legVariance_val ht.le]
    congr 1
    dsimp [v]
    ring
  have hDensity : Measurable (fun z : Point ↦ ENNReal.ofReal (density (4 * v)⁻¹ (z - mean x y s))) :=
    ((density_continuous _).comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  rw [← lintegral_map hf (leg_eval_measurable t x y s), position_law, gaussian_pi_eq _ hn,
    hb, lintegral_withDensity_eq_lintegral_mul _ hDensity hf]
  have hscale : (4 * v)⁻¹ * δ ^ 2 ≤ 1 := by
    rw [hδsq, mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  calc
    _ = ∫⁻ z : Point, f z * ENNReal.ofReal (density (4 * v)⁻¹ (z - mean x y s)) :=
      lintegral_congr (fun _ ↦ mul_comm _ _)
    _ ≤ ENNReal.ofReal (Real.exp 3 * Real.sqrt 2 ^ 3 / (2 * δ) ^ 3) *
        (M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d)) :=
      lintegral_gaussian_le_of_cube_mass (by positivity) hδ hscale (mean x y s) hf _
        (fun c ↦ hM c δ hrδ hδK)
    _ = (bridgeKatoGaussianConstant * M) * ENNReal.ofReal ((r / δ) ^ d) := by
      rw [← mul_assoc, mul_comm _ M, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have he : Real.exp 3 * Real.sqrt 2 ^ 3 / (2 * δ) ^ 3 *
          ((2 * δ) ^ 3 * (r / δ) ^ d) = (Real.exp 3 * Real.sqrt 2 ^ 3) * (r / δ) ^ d := by
        field_simp
      rw [he, ENNReal.ofReal_mul (by positivity), bridgeKatoGaussianConstant, ← mul_assoc, mul_comm M]
    _ ≤ (B + bridgeKatoGaussianConstant * M) * P a := by
      rw [show P a = ENNReal.ofReal ((2 * r ^ 2 / a) ^ (d / 2)) from katoEndpointProfile_of_lt ha']
      gcongr
      · exact le_add_self
      · rw [show d = 2 * (d / 2) by ring, Real.rpow_mul (by positivity), Real.rpow_two,
          div_pow, hδsq, show 2 * (d / 2) / 2 = d / 2 by ring]
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        have hapos : 0 < a := (by positivity : 0 < 2 * r ^ 2).trans ha'
        apply (div_le_div_iff₀ hv hapos).2
        nlinarith [mul_le_mul_of_nonneg_left haV (sq_nonneg r)]

theorem lintegral_bridge_leg_action_le {t r K d : ℝ} (ht : 0 < t)
    (hT : t ≤ 4 * K ^ 2) (hr : 0 < r) (hK : 0 ≤ K) (hd : 2 < d) (x y : Point)
    {f : Point → ℝ≥0∞} (hf : Measurable f) (B M : ℝ≥0∞) (hB : ∀ z, f z ≤ B)
    (hM : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ z in cube c δ, f z ≤ M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d)) :
    ENNReal.ofReal t * (∫⁻ β, (∫⁻ s : Time, f (leg t x y β s)) ∂law) ≤
      (B + bridgeKatoGaussianConstant * M) *
        ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹)) := by
  have hf' : Measurable (fun p : Noise × Time ↦ f (leg t x y p.1 p.2)) :=
    hf.comp ((continuous_eval.comp ((leg_continuous t x y).comp continuous_fst |>.prodMk continuous_snd)).measurable)
  rw [lintegral_lintegral_swap hf'.aemeasurable]
  have h := lintegral_bridge_profile_le ht (show 0 < 2 * r ^ 2 by positivity)
    (show 1 < d / 2 by linarith) (B + bridgeKatoGaussianConstant * M) _
      (lintegral_bridge_leg_position_le ht hT hr hK (by linarith) x y hf B M hB hM)
  rwa [show 2 * (2 * r ^ 2 * (1 + (d / 2 - 1)⁻¹)) = 4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹) by ring] at h

end
end BoseEinstein
