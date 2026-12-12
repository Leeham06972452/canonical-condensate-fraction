import BoseEinstein.SparseProbeWarmHardSphereQuarterGain

/-! The surviving warm long-root contribution gives a positive density
when the retained supply dominates the explicit contact budget. -/

namespace BoseEinstein

open scoped ENNReal

/-- A retained mean of one sixth of the excess density leaves a uniform
long-root density on the probes after the stated dry and bath losses. -/
theorem sparseProbeWarm_longDensity_ge_of_gain {c H h V δ dry : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hh : 0 ≤ h) (hV : 0 ≤ V) (hδ : 0 ≤ δ) (hDry : 1 / 2 ≤ dry)
    {supply count bath : ℝ≥0∞}
    (hSupply : ENNReal.ofReal ((δ / 6) * h * H ^ 3) ≤ supply)
    (hBath : bath ≤ ENNReal.ofReal ((δ / 24) * h * H ^ 3))
    (hGain : (ENNReal.ofReal (c / H ^ 3) * ENNReal.ofReal (dry * V)) * supply ≤
      count + ENNReal.ofReal (c / H ^ 3) * (bath * ENNReal.ofReal V)) :
    ENNReal.ofReal ((c * δ / 24) * (h * V)) ≤ count := by
  let d := (c * δ / 24) * (h * V)
  have hd : 0 ≤ d := by positivity
  have hcH : 0 ≤ c / H ^ 3 := by positivity
  have hLower : ENNReal.ofReal (2 * d) ≤ (ENNReal.ofReal (c / H ^ 3) * ENNReal.ofReal (dry * V)) * supply := by
    have hId : 2 * d = (c / H ^ 3 * ((1 / 2) * V)) * ((δ / 6) * h * H ^ 3) := by
      dsimp only [d]
      field_simp
      ring
    rw [hId, ENNReal.ofReal_mul (mul_nonneg hcH (mul_nonneg (by norm_num) hV)), ENNReal.ofReal_mul hcH]
    gcongr
  have hUpper : ENNReal.ofReal (c / H ^ 3) * (bath * ENNReal.ofReal V) ≤ ENNReal.ofReal d := by
    have hId : d = (c / H ^ 3) * (((δ / 24) * h * H ^ 3) * V) := by
      dsimp only [d]
      field_simp
    rw [hId, ENNReal.ofReal_mul hcH, ENNReal.ofReal_mul (by positivity : 0 ≤ (δ / 24) * h * H ^ 3)]
    gcongr
  have h := hLower.trans (hGain.trans (add_le_add le_rfl hUpper))
  by_cases hCount : count = ∞
  · simp [hCount]
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hCount, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add hCount ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hd)] at hReal
  rw [← ENNReal.ofReal_toReal hCount]
  apply ENNReal.ofReal_le_ofReal
  change d ≤ count.toReal
  linarith only [hReal]

end BoseEinstein
