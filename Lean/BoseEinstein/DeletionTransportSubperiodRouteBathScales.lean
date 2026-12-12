import BoseEinstein.CanonicalSubperiodTerminalNativeArmScales
import BoseEinstein.DeletionTransportSubperiodObservedBudget

/-! # Uniform numerical room for the actual subperiod terminal bath -/
namespace BoseEinstein

open Filter Set MarkedSegment.WholePeriodBath
open OAI.HardSphere.Wiener (normPowerMean_nonneg)
open scoped ENNReal

noncomputable section

open private deletionTerminalWindingRatio_lt_one from BoseEinstein.DeletionTransportTerminalWinding

private theorem terminalWindingRemainder_le_of_time_le (L : SideLength) {t T : ℝ}
    (ht : 0 < t) (hT : t ≤ T) :
    deletionTerminalWindingRemainder L t ≤ deletionTerminalWindingRemainder L T := by
  let q (t : ℝ) := Real.exp (-(L.val ^ 2 / (8 * t)))
  have hq : q t ≤ q T := Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hT (by norm_num))))
  have hq₀ : 0 ≤ q t := Real.exp_nonneg _
  have hqt : q t < 1 := deletionTerminalWindingRatio_lt_one L ht
  have hqT : q T < 1 := deletionTerminalWindingRatio_lt_one L (ht.trans_le hT)
  change 2 * q t / (1 - q t) ≤ 2 * q T / (1 - q T)
  exact (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hqT) (sub_le_sub_left hq 1)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num)) (sub_nonneg.mpr hqT.le))

private theorem armMeshLoss_le_of_time_le {t T u : ℝ} (hT : t ≤ T) (hu : 0 ≤ u) :
    deletionArmMeshLoss t u ≤ deletionArmMeshLoss T u := by
  have hC (p : ℕ) : 0 ≤ deletionArmBinMomentConstant p := by
    unfold deletionArmBinMomentConstant
    exact mul_nonneg (by positivity) (normPowerMean_nonneg p)
  unfold deletionArmMeshLoss
  apply add_le_add <;> apply ENNReal.ofReal_le_ofReal <;> gcongr <;> first | positivity | apply hC

private theorem observedFrozenBound_le_of_time_radius_le {t T u radius R : ℝ}
    (hT : t ≤ T) (hR : radius ≤ R) (hu : 0 < u) :
    subperiodObservedFrozenBound t u radius ≤ subperiodObservedFrozenBound T u R := by
  have hN : deletionArmBinCount t u (1 / 4) ≤ deletionArmBinCount T u (1 / 4) := by
    exact Nat.ceil_mono (div_le_div_of_nonneg_right hT (by positivity))
  unfold subperiodObservedFrozenBound
  exact add_le_add (mul_le_mul_of_nonneg_left hR (by norm_num))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity))

/-- All subperiod bath requirements hold uniformly over a compact positive
interval of actual arm times and mesh widths, at small regularity and
then large torus side. -/
theorem eventually_subperiodRouteBathBounds_of_intervals {ι : Type*} {f : Filter ι}
    (b : ι → Box) (hL : Tendsto (fun i ↦ (b i).side.val) f atTop)
    {tMin tMax rMin rMax c timeScale : ℝ} {M : ℝ≥0∞}
    (htMin : 0 < tMin) (htMax : tMin ≤ tMax)
    (hrMin : 0 < rMin) (hrMax : rMin ≤ rMax) (visitorCap : ℕ)
    (hM : M < ∞) (hScale : 0 < timeScale) (hTimeCap : timeScale ≤ confinementTimeCap c M) :
    ∃ u₀ > (0 : ℝ), ∀ u, 0 < u → u < u₀ →
      ∀ᶠ i in f, ∀ (v : Interaction) {t radius period : ℝ},
        t ∈ Icc tMin tMax → radius ∈ Icc rMin rMax →
        t ≤ timeScale * radius ^ 2 → 2 * t < period →
        confinementRange v ≤ u ^ (4 / 5 : ℝ) →
        SubperiodRouteBathBounds (b i) v t radius u (u ^ (1 / 16 : ℝ)) visitorCap period timeScale c M := by
  have htMax₀ := htMin.trans_le htMax
  have hrMax₀ := hrMin.trans_le hrMax
  obtain ⟨uB, huB, hBudget⟩ := eventually_subperiodObservedBath_budget
    (fun i ↦ (b i).side) hL htMax₀ (radius := rMax) visitorCap hM hScale hTimeCap
  let uD := diluteThreshold (2 * tMin) tMin rMax
  have huD : 0 < uD := diluteThreshold_pos (by positivity) htMin hrMax₀
  refine ⟨min uB (min uD (rMin ^ (5 / 4 : ℝ))), lt_min huB (lt_min huD (by positivity)), ?_⟩
  intro u hu hu₀
  have hCap := (lt_min_iff.mp hu₀).2
  have hDil := diluteTimeBounds_of_lt_threshold (by positivity : 0 < 2 * tMin) htMin hrMax₀ hu (lt_min_iff.mp hCap).1
  have hRad₀ : u ^ (4 / 5 : ℝ) ≤ rMin := by
    have h := Real.rpow_le_rpow hu.le (lt_min_iff.mp hCap).2.le (by norm_num : 0 ≤ (4 / 5 : ℝ))
    simpa only [← Real.rpow_mul hrMin.le, show (5 / 4 : ℝ) * (4 / 5) = 1 by norm_num, Real.rpow_one] using h
  obtain ⟨_, hBudget⟩ := hBudget u hu (hu₀.trans_le (min_le_left _ _)).le
  filter_upwards [hBudget] with i hi
  intro v t radius period ht hRadius hdur hPeriod hRange
  have ht₀ := htMin.trans_le ht.1
  have hr₀ := hrMin.trans_le hRadius.1
  have hW : deletionTerminalWindingRemainder (b i).side t ≤
      deletionTerminalWindingRemainder (b i).side tMax :=
    terminalWindingRemainder_le_of_time_le (b i).side ht₀ ht.2
  have hK : deletionArmMeshLoss t u ≤ deletionArmMeshLoss tMax u := armMeshLoss_le_of_time_le ht.2 hu.le
  have hB : DeletionArmBathGeometry.bathLoss t (visitorCap : ℝ) u ≤
      DeletionArmBathGeometry.bathLoss tMax (visitorCap : ℝ) u := by
    unfold DeletionArmBathGeometry.bathLoss
    apply ENNReal.ofReal_le_ofReal
    gcongr; exact ht.2
  refine ⟨hScale, hdur, hr₀, hPeriod, hu, hDil.u_le_one, ?_, ?_, ?_, hRange, hRange.trans (hRad₀.trans hRadius.1),
    ?_, ?_, ?_, ?_⟩
  · exact (by simpa using hDil.width : 2 * u ^ (1 / 4 : ℝ) < tMin).trans_le ht.1
  · calc
      _ ≤ 6 * rMax * u ^ (1 / 4 : ℝ) := by gcongr; exact hRadius.2
      _ ≤ tMin * (u ^ (1 / 16 : ℝ) / 20) := hDil.coarse_drift
      _ ≤ _ := by gcongr; exact ht.1
  · calc
      _ ≤ 6 * rMax * u ^ (7 / 4 : ℝ) := by gcongr; exact hRadius.2
      _ ≤ tMin * (u ^ (4 / 5 : ℝ) / 2) := hDil.fine_drift
      _ ≤ _ := by gcongr; exact ht.1
  · exact (add_le_add hRange le_rfl).trans_lt hDil.pin_gap
  · exact (add_le_add (by gcongr; exact hRadius.2)
      (observedFrozenBound_le_of_time_radius_le ht.2 hRadius.2 hu)).trans hi.2.1
  · have := hi.1
    linarith only [this, hRadius.2, hrMax₀]
  · calc
      _ ≤ ENNReal.ofReal ((1 + deletionTerminalWindingRemainder (b i).side tMax) ^ 3) * (2 : ℝ≥0∞)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ bot_le
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀ (add_nonneg zero_le_one (deletionTerminalWindingRemainder_nonneg _ ht₀))
          (add_le_add le_rfl hW) _
      _ ≤ _ := hi.2.2.trans (tsub_le_tsub_left (add_le_add (add_le_add le_rfl hK) hB) _)

end
end BoseEinstein




