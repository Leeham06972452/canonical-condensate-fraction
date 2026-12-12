import BoseEinstein.WarmRoundedQuarterLongLayout
import BoseEinstein.WarmQuarterOrderedNegativePressure

/-! Relate the exact many-period warm cutoff to the native healing
scale, uniformly over the rounded coarse widths. -/

namespace BoseEinstein

open Filter Set MeasureTheory MarkedSegment OAI.HardSphere
open scoped Topology

noncomputable section

/-- The native-period normalization of the exact rounded arm. -/
theorem sparseProbeWarm_nativeArm_bounds (T : Temperature) {u arm : ℝ} (hu : 0 < u)
    (hArm : 0 < arm) (hSmall : u * scaledInverseTemperature 1 T ≤ arm / 2) :
    let k := sparseWholePeriodArmIndex u (scaledInverseTemperature 1 T) arm
    let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    arm / (8 * Real.pi * u) ≤ l ∧ l ≤ arm / (4 * Real.pi * u) := by
  intro k l
  let β := scaledInverseTemperature 1 T
  have hβEq : β = (4 * Real.pi) * T.val⁻¹ := by
    simp only [β, scaledInverseTemperature, densityLength, Real.one_rpow, one_pow, one_mul, div_eq_mul_inv]
  have hβ : 0 < β := by rw [hβEq]; have := T.property; positivity
  have h := sparseWholePeriodArmClock_duration_bounds hu hβ hArm hSmall
  change arm / (2 * u) ≤ (halfPieces k : ℝ) * (β / 2) ∧ (halfPieces k : ℝ) * (β / 2) ≤ arm / u at h
  have hp : 0 < 4 * Real.pi := by positivity
  have hEq : (halfPieces k : ℝ) * (β / 2) = (4 * Real.pi) * l := by rw [hβEq]; dsimp only [l]; ring
  rw [hEq] at h
  constructor
  · apply le_of_mul_le_mul_left _ hp
    calc
      _ = arm / (2 * u) := by field_simp; ring
      _ ≤ _ := h.1
  · apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ arm / u := h.2
      _ = _ := by field_simp

/-- The scaled period used by the rounded clock differs from the native
inverse temperature by the fixed heat normalization. -/
theorem sparseProbeWarm_scaledInverseTemperature_one (T : Temperature) :
    scaledInverseTemperature 1 T = (4 * Real.pi) * T.val⁻¹ := by
  simp only [scaledInverseTemperature, densityLength, Real.one_rpow, one_pow, one_mul, div_eq_mul_inv]

/-- At fixed arm fraction, the winding, replant gain and bath speed use
the same duration on every rounded coarse cube. -/
theorem sparseProbeWarm_nativeArm_coarse_scales {u arm K H l D W : ℝ}
    (hu : 0 < u) (hArm : 0 < arm) (hArmHi : arm ≤ 2) (hK : 0 < K) (hW : 0 < W)
    (huK : u * K ^ 2 = 1) (hHlo : 4 * K ≤ H) (hHhi : H ≤ W * K)
    (hLo : arm / (8 * Real.pi * u) ≤ l) (hHi : l ≤ arm / (4 * Real.pi * u))
    (hSpeed : 64 * Real.pi * W / arm ≤ K) (hD : 0 ≤ D) (hR : D ^ 2 * arm ≤ 64 * Real.pi) :
    (arm / (8 * Real.pi * W ^ 2)) * H ^ 2 ≤ l ∧
      l ≤ (arm / (64 * Real.pi)) * H ^ 2 ∧ l ≤ 4 * K ^ 2 ∧ 8 * H ≤ l ∧ D * Real.sqrt l ≤ H := by
  have hPi : 0 < Real.pi := Real.pi_pos
  have hH : 0 < H := by linarith only [hHlo, hK]
  have hArmK : arm / (8 * Real.pi * u) = (arm / (8 * Real.pi)) * K ^ 2 := by
    calc
      _ = (arm / (8 * Real.pi * u)) * (u * K ^ 2) := by rw [huK, mul_one]
      _ = _ := by field_simp
  have hArmK' : arm / (4 * Real.pi * u) = (arm / (4 * Real.pi)) * K ^ 2 := by
    calc
      _ = (arm / (4 * Real.pi * u)) * (u * K ^ 2) := by rw [huK, mul_one]
      _ = _ := by field_simp
  rw [hArmK] at hLo
  rw [hArmK'] at hHi
  have hUpperH := pow_le_pow_left₀ hH.le hHhi 2
  have hLowerH := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * K) hHlo 2
  constructor
  · refine (mul_le_mul_of_nonneg_left hUpperH (by positivity)).trans ?_
    convert hLo using 1
    field_simp
  constructor
  · refine hHi.trans ?_
    convert mul_le_mul_of_nonneg_left hLowerH (by positivity : 0 ≤ arm / (64 * Real.pi)) using 1
    ring
  constructor
  · refine hHi.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg K))
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hArmHi, Real.pi_gt_three])
  constructor
  · have h := (div_le_iff₀ hArm).mp hSpeed
    have h' := mul_le_mul_of_nonneg_right h hK.le
    apply le_of_mul_le_mul_left _ (show 0 < 8 * Real.pi by positivity)
    calc
      _ ≤ (8 * Real.pi) * (8 * (W * K)) := by gcongr
      _ ≤ arm * K ^ 2 := by nlinarith only [h']
      _ ≤ _ := by
        have q := mul_le_mul_of_nonneg_left hLo (show 0 ≤ 8 * Real.pi by positivity)
        convert q using 1
        field_simp
  · have hl : 0 ≤ l := (show 0 ≤ (arm / (8 * Real.pi)) * K ^ 2 by positivity).trans hLo
    apply (sq_le_sq₀ (mul_nonneg hD (Real.sqrt_nonneg _)) hH.le).mp
    rw [mul_pow, Real.sq_sqrt hl]
    refine (mul_le_mul_of_nonneg_left hHi (sq_nonneg D)).trans ?_
    calc
      _ = (D ^ 2 * arm / (4 * Real.pi)) * K ^ 2 := by ring
      _ ≤ 16 * K ^ 2 := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (by positivity)).mpr (by linarith only [hR])) (sq_nonneg _)
      _ ≤ _ := by nlinarith only [hLowerH]

/-- All microscopic warm conditions follow by taking one sufficiently
small dilution threshold, uniformly in a compact inverse-temperature band. -/
theorem exists_sparseProbeWarm_microscopicThreshold {β₀ βHi arm t s W : ℝ}
    (hβ₀ : 0 < β₀) (hβHi : 0 < βHi) (hArm : 0 < arm) (ht : 0 < t) (hs : 0 < s) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ {u : ℝ}, 0 < u → u ≤ u₀ →
      u ≤ 1 / 2 ∧ u ≤ s ∧ u ^ 2 ≤ t / 2 ∧ u ^ 2 ≤ β₀ / 16 ∧
      4 * Real.pi * u * βHi ≤ arm / 2 ∧
      max 1 (64 * Real.pi * W / arm) ≤ (Real.sqrt u)⁻¹ := by
  let V := max 1 (64 * Real.pi * W / arm)
  have hV : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  let u₀ := min (1 / 2) (min s (min (Real.sqrt (t / 2))
    (min (Real.sqrt (β₀ / 16)) (min (arm / (8 * Real.pi * βHi)) (V ^ 2)⁻¹))))
  have hu₀ : 0 < u₀ := by dsimp only [u₀]; positivity
  refine ⟨u₀, hu₀, ?_⟩
  intro u hu h
  have hA : u ≤ 1 / 2 := h.trans (min_le_left _ _)
  have h := h.trans (min_le_right _ _)
  have hB : u ≤ s := h.trans (min_le_left _ _)
  have h := h.trans (min_le_right _ _)
  have hC : u ^ 2 ≤ t / 2 := (pow_le_pow_left₀ hu.le (h.trans (min_le_left _ _)) 2).trans_eq
    (Real.sq_sqrt (by positivity))
  have h := h.trans (min_le_right _ _)
  have hD : u ^ 2 ≤ β₀ / 16 := (pow_le_pow_left₀ hu.le (h.trans (min_le_left _ _)) 2).trans_eq
    (Real.sq_sqrt (by positivity))
  have h := h.trans (min_le_right _ _)
  have hE := (le_div_iff₀ (show 0 < 8 * Real.pi * βHi by positivity)).mp (h.trans (min_le_left _ _))
  have hF : u ≤ (V ^ 2)⁻¹ := h.trans (min_le_right _ _)
  refine ⟨hA, hB, hC, hD, by nlinarith only [hE], ?_⟩
  have hSqrt : Real.sqrt u ≤ V⁻¹ := by
    simpa only [← inv_pow, Real.sqrt_sq (inv_nonneg.mpr hV.le)] using Real.sqrt_le_sqrt hF
  simpa only [inv_inv] using inv_anti₀ (Real.sqrt_pos_of_pos hu) hSqrt

end
end BoseEinstein
