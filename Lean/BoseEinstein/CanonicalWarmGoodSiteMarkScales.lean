import BoseEinstein.CanonicalWarmGoodSiteMarkRate

/-! At a fixed warm temperature the site mark bound has a rate linear in the probe radius. -/

namespace BoseEinstein

open Filter
open scoped ENNReal Topology

noncomputable section

/-- Positive linear lower bounds for the two Laplace exponents and the
thinned occupancy permit all of the reserve thresholds at a common
linear rate. The physical Gaussian escape activity satisfies its budget
eventually for every positive proportional buffer. -/
theorem exists_eventually_warmGoodSiteMark_linearRates (T : Temperature) (C M : ℝ≥0∞)
    {c κ unmarked marked total short : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hUnmarked : 0 < unmarked) (hMarked : 0 < marked) (hTotal : 0 < total) (hShort : 0 < short) :
    ∃ q > 0, q ≤ total ∧ q ≤ short ∧ ∀ᶠ r : ℝ in atTop,
      let width := unmarked * r ^ 3
      4 ≤ width ∧ 2 * (warmProbeEscapeActivity T C M c r (κ * r)).toReal ≤ width / 8 * Real.log 2 ∧
      ∀ {α : ℝ}, marked * r ≤ α * width →
        160 ≤ α * width ∧ q * r ≤ width / 8 * Real.log 2 ∧
        q * r ≤ α * width / 320 * Real.log 2 ∧ q * r ≤ α * width / 160 := by
  let q₁ := min (unmarked / 8 * Real.log 2) (marked / 320 * Real.log 2)
  let q₂ := min (marked / 160) (min total short)
  let q := min q₁ q₂
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < q := by
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (lt_min hTotal hShort))
  have hq₁ := min_le_left q₁ q₂
  have hq₂ := min_le_right q₁ q₂
  have hqE : q ≤ unmarked / 8 * Real.log 2 := hq₁.trans (min_le_left _ _)
  have hqD : q ≤ marked / 320 * Real.log 2 := hq₁.trans (min_le_right _ _)
  have hqM : q ≤ marked / 160 := hq₂.trans (min_le_left _ _)
  refine ⟨q, hq, hq₂.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hq₂.trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  have hEps : 0 < unmarked / 16 * Real.log 2 := by positivity
  have hSmall := (tendsto_order.1 (tendsto_warmProbeEscapeActivity_div_cube T C M hc hκ)).2 _ hEps
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4 / unmarked),
    eventually_ge_atTop (160 / marked), hSmall] with r hr hrU hrM hrE
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hr3 : r ≤ r ^ 3 := by
    have hs : 1 ≤ r ^ 2 := one_le_pow₀ hr
    calc
      r = r * 1 := (mul_one _).symm
      _ ≤ r * r ^ 2 := mul_le_mul_of_nonneg_left hs hr₀.le
      _ = r ^ 3 := by ring
  have hWidth : unmarked * r ≤ unmarked * r ^ 3 := mul_le_mul_of_nonneg_left hr3 hUnmarked.le
  have hE := (div_lt_iff₀ (show 0 < r ^ 3 by positivity)).1 hrE
  have hU := (div_le_iff₀ hUnmarked).1 hrU
  have hM := (div_le_iff₀ hMarked).1 hrM
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa only [mul_comm r unmarked] using hU : 4 ≤ unmarked * r).trans hWidth
  · linarith only [hE]
  intro α hAvailable
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (by simpa only [mul_comm r marked] using hM : 160 ≤ marked * r).trans hAvailable
  · have hRate := mul_le_mul_of_nonneg_right hqE hr₀.le
    have hWidthLog := mul_le_mul_of_nonneg_right hWidth hLog.le
    linarith only [hRate, hWidthLog]
  · have hRate := mul_le_mul_of_nonneg_right hqD hr₀.le
    have hAvailLog := mul_le_mul_of_nonneg_right hAvailable hLog.le
    linarith only [hRate, hAvailLog]
  · have hRate := mul_le_mul_of_nonneg_right hqM hr₀.le
    linarith only [hRate, hAvailable]

end
end BoseEinstein
