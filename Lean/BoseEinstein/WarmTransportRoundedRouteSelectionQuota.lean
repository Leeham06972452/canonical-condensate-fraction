import BoseEinstein.WarmTransportRoundedRetainedMean

/-! The existing rounded warm selection budget pays the joint quota loss. -/

namespace BoseEinstein

open Filter Set
open scoped ENNReal Topology

open private roundedWarmSelectionCap roundedWarmSelectionProbability_pos
  from BoseEinstein.WarmTransportRoundedRetainedMean

noncomputable section

private theorem routeQuota_add_one_le_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [ih, hN]

/-- A quota bounded by the number of particles at unit density in the
fine site incurs a vanishing selection base under the same probability
that defines the observed and retained endpoint masses. -/
theorem eventually_roundedWarmRouteSelectionQuota_le {base : ℕ} (hb : 1 < base)
    {limit : ℝ} (hLimit : 0 < limit) {p : ℝ≥0∞} (hp : 0 < p) :
    ∀ᶠ nominal : ℝ in atTop, ∀ r ∈ Ico nominal ((base : ℝ) * nominal), ∀ quota : ℕ,
      quota ≤ ⌈r ^ 3⌉₊ → ENNReal.ofReal (6 * (quota : ℝ) * roundedWarmSelectionProbability base nominal limit) ≤ p := by
  have hbR : 0 < (base : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCap : Tendsto (roundedWarmSelectionCap base) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp (tendsto_id.const_mul_atTop hbR))
  have hGeom : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hSmall : ∀ᶠ nominal : ℝ in atTop,
      ENNReal.ofReal ((1 / 2 : ℝ) ^ roundedWarmSelectionCap base nominal) < p := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hGeom.comp hCap)
    exact (tendsto_order.1 (by simpa only [Function.comp_def, ENNReal.ofReal_zero] using h)).2 p hp
  filter_upwards [eventually_ge_atTop (1 : ℝ), hSmall] with nominal hNom hSmall
  intro r hr quota hQuota
  let cap := roundedWarmSelectionCap base nominal
  let q := roundedWarmSelectionProbability base nominal limit
  have hq : 0 ≤ q := (roundedWarmSelectionProbability_pos base nominal hLimit).le
  have hq' : q ≤ (1 / 3) / (2 * (2 : ℝ) ^ (2 * cap)) := min_le_right _ _
  have hWide : 1 ≤ (base : ℝ) * nominal := (hNom.trans hr.1).trans hr.2.le
  have hPoly : r ^ 3 ≤ ((base : ℝ) * nominal) ^ 10 :=
    (pow_le_pow_left₀ (zero_le_one.trans (hNom.trans hr.1)) hr.2.le 3).trans
      (pow_le_pow_right₀ hWide (by decide))
  have hCard : quota ≤ cap + 1 := hQuota.trans (Nat.ceil_le.mpr (by
    rw [Nat.cast_add, Nat.cast_one]
    exact (hPoly.trans_lt (Nat.lt_floor_add_one _)).le))
  have hCardR : (quota : ℝ) ≤ (cap : ℝ) + 1 := by exact_mod_cast hCard
  have hCompare : 6 * (quota : ℝ) * q ≤ (1 / 2 : ℝ) ^ cap := by
    calc
      _ ≤ 6 * (2 : ℝ) ^ cap * ((1 / 3) / (2 * (2 : ℝ) ^ (2 * cap))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hCardR.trans (routeQuota_add_one_le_pow cap)) (by norm_num))
          hq' hq (by positivity)
      _ = _ := by
        rw [Nat.mul_comm, pow_mul, div_pow, one_pow]
        field_simp
        ring
  exact (ENNReal.ofReal_le_ofReal hCompare).trans hSmall.le

end
end BoseEinstein
