import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OAI.Analysis.HardSphere.Bridges.Index

/-!
# Time integration for the bridge occupation estimate

The estimates at the two endpoints use the same truncated power profile.
Its time integral is linear in the cutoff exactly when the exponent exceeds one.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

def katoEndpointProfile (a p s : ℝ) : ℝ≥0∞ :=
  (Icc 0 a).indicator (fun _ ↦ 1) s +
    (Ioi a).indicator (fun u ↦ ENNReal.ofReal ((a / u) ^ p)) s

theorem measurable_katoEndpointProfile (a p : ℝ) : Measurable (katoEndpointProfile a p) :=
  (measurable_const.indicator measurableSet_Icc).add
    (((measurable_const.div measurable_id).pow_const p).ennreal_ofReal.indicator measurableSet_Ioi)

theorem katoEndpointProfile_of_le {a p s : ℝ} (hs : 0 ≤ s) (ha : s ≤ a) :
    katoEndpointProfile a p s = 1 := by
  rw [katoEndpointProfile, indicator_of_mem (show s ∈ Icc 0 a from ⟨hs, ha⟩),
    indicator_of_notMem (show s ∉ Ioi a from not_lt_of_ge ha), add_zero]

theorem katoEndpointProfile_of_lt {a p s : ℝ} (hs : a < s) :
    katoEndpointProfile a p s = ENNReal.ofReal ((a / s) ^ p) := by
  rw [katoEndpointProfile, indicator_of_notMem (fun h : s ∈ Icc 0 a ↦ hs.not_ge h.2),
    indicator_of_mem (show s ∈ Ioi a from hs), zero_add]

private theorem lintegral_katoEndpointProfile {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    ∫⁻ s, katoEndpointProfile a p s = ENNReal.ofReal (a * (1 + (p - 1)⁻¹)) := by
  unfold katoEndpointProfile
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc),
    lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero, one_mul,
    lintegral_indicator measurableSet_Ioi]
  have he : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioi a)),
      ENNReal.ofReal ((a / u) ^ p) = ENNReal.ofReal (a ^ p * u ^ (-p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := ha.trans hu
    rw [Real.div_rpow ha.le hu'.le, Real.rpow_neg hu'.le, div_eq_mul_inv]
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) ha).const_mul (a ^ p))]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -p < -1) ha]
    have htail : a ^ p * (-(a ^ (-p + 1)) / (-p + 1)) = a * (p - 1)⁻¹ := by
      have hsign : -(a ^ (-p + 1)) / (-p + 1) = a ^ (-p + 1) * (p - 1)⁻¹ := by
        field_simp [show -p + 1 ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]
        ring
      rw [hsign, ← mul_assoc, ← Real.rpow_add ha,
        show p + (-p + 1) = 1 by ring, Real.rpow_one]
    rw [htail, ← ENNReal.ofReal_add ha.le (by positivity)]
    congr 1
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have : 0 < u := ha.trans hu
    positivity

private theorem lintegral_katoEndpointProfile_scale {t a p : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hp : 1 < p) (rev : Bool) :
    ENNReal.ofReal t * (∫⁻ s : Time, katoEndpointProfile a p (t * (if rev then 1 - (s : ℝ) else (s : ℝ)))) ≤
      ENNReal.ofReal (a * (1 + (p - 1)⁻¹)) := by
  let S : ℝ → ℝ := fun s ↦ if rev then 1 - s else s
  have hms : Measurable S := by cases rev <;> dsimp [S] <;> fun_prop
  have hS : (volume : Measure ℝ).map S = volume := by
    cases rev
    · exact Measure.map_id
    · have hNeg : MeasurePreserving (fun s : ℝ ↦ -s) volume volume := by
        refine ⟨measurable_id.neg, ?_⟩
        simp
      have hPres : MeasurePreserving (fun s : ℝ ↦ 1 + (-s)) volume volume :=
        (measurePreserving_add_left (volume : Measure ℝ) 1).comp hNeg
      simpa [S, sub_eq_add_neg] using hPres.map_eq
  have hT : Measurable (fun s : ℝ ↦ t * S s) := hms.const_mul t
  have hv : (volume : Measure Time) = (volume : Measure ℝ).comap Subtype.val := rfl
  have hcalc : (∫⁻ s : ℝ, katoEndpointProfile a p (t * S s)) =
      ENNReal.ofReal (t⁻¹) * ∫⁻ s, katoEndpointProfile a p s := by
    rw [← lintegral_map (measurable_katoEndpointProfile a p) hT]
    change (∫⁻ s, katoEndpointProfile a p s ∂(volume : Measure ℝ).map ((t * ·) ∘ S)) = _
    have hMul : Measurable (t * · : ℝ → ℝ) := measurable_id.const_mul t
    rw [← Measure.map_map hMul hms, hS, Real.map_volume_mul_left ht.ne',
      abs_of_pos (inv_pos.mpr ht), lintegral_smul_measure]
    rfl
  change ENNReal.ofReal t * (∫⁻ s : Time, katoEndpointProfile a p (t * S s)) ≤ _
  rw [hv, lintegral_subtype_comap measurableSet_Icc (fun s ↦ katoEndpointProfile a p (t * S s))]
  calc
    _ ≤ ENNReal.ofReal t * (∫⁻ s : ℝ, katoEndpointProfile a p (t * S s)) := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by rw [hcalc, ← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne',
      ENNReal.ofReal_one, one_mul, lintegral_katoEndpointProfile ha hp]

/-- Bound a unit-time profile using one truncated power from each endpoint.
Multiplication by `t` restores physical time. -/
theorem lintegral_bridge_profile_le {t a p : ℝ} (ht : 0 < t) (ha : 0 < a) (hp : 1 < p)
    (C : ℝ≥0∞) (g : Time → ℝ≥0∞)
    (hg : ∀ s, g s ≤ C * (katoEndpointProfile a p (t * (s : ℝ)) +
      katoEndpointProfile a p (t * (1 - (s : ℝ))))) :
    ENNReal.ofReal t * (∫⁻ s, g s) ≤ C * ENNReal.ofReal (2 * (a * (1 + (p - 1)⁻¹))) := by
  let F (rev : Bool) (s : Time) := katoEndpointProfile a p (t * (if rev then 1 - (s : ℝ) else (s : ℝ)))
  have hm (rev : Bool) : Measurable (F rev) :=
    (measurable_katoEndpointProfile a p).comp (by cases rev <;> dsimp [F] <;> fun_prop)
  calc
    _ ≤ ENNReal.ofReal t * ∫⁻ s, C * (F false s + F true s) := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      exact lintegral_mono hg
    _ = C * ((ENNReal.ofReal t * ∫⁻ s, F false s) + (ENNReal.ofReal t * ∫⁻ s, F true s)) := by
      have hadd : Measurable (fun s ↦ F false s + F true s) := (hm false).add (hm true)
      rw [lintegral_const_mul _ hadd, lintegral_add_left (hm false), ← mul_add]
      ac_rfl
    _ ≤ C * (ENNReal.ofReal (a * (1 + (p - 1)⁻¹)) + ENNReal.ofReal (a * (1 + (p - 1)⁻¹))) := by
      gcongr
      · exact lintegral_katoEndpointProfile_scale ht ha hp false
      · exact lintegral_katoEndpointProfile_scale ht ha hp true
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ a * (1 + (p - 1)⁻¹)) (by positivity)]
      congr 2
      ring

end
end BoseEinstein
