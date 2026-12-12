import BoseEinstein.SparseFieldColdPhysicalAffine

/-! # Choosing a smoothing time at the healing scale -/

namespace BoseEinstein

open Filter
open scoped Topology

/-- With a period no longer than the healing time, a whole number
of periods gives a smoothing time comparable to the healing time. -/
theorem exists_sparseFieldWholePeriodClock (T : Temperature) {K : ℝ} (hK : 0 < K)
    (hShort : T.val⁻¹ ≤ K ^ 2) :
    ∃ k : ℕ, 0 < k ∧ K ^ 2 / 2 ≤ (k : ℝ) * T.val⁻¹ ∧ (k : ℝ) * T.val⁻¹ ≤ K ^ 2 := by
  let β := T.val⁻¹
  have hβ : 0 < β := inv_pos.mpr T.property
  have hX : 0 ≤ K ^ 2 / β := by positivity
  have hX₁ : 1 ≤ K ^ 2 / β := (le_div_iff₀ hβ).2 (by simpa only [one_mul] using hShort)
  let k := ⌊K ^ 2 / β⌋₊
  have hk₁ : 1 ≤ k := Nat.le_floor (by simpa only [Nat.cast_one] using hX₁)
  have hk : 0 < k := hk₁
  have hLo := Nat.floor_le hX
  have hHi := Nat.lt_floor_add_one (K ^ 2 / β)
  change (k : ℝ) ≤ K ^ 2 / β at hLo
  change K ^ 2 / β < (k : ℝ) + 1 at hHi
  have hkReal : 1 ≤ (k : ℝ) := by exact_mod_cast hk₁
  have hUp : K ^ 2 < ((k : ℝ) + 1) * β := (div_lt_iff₀ hβ).1 hHi
  have hUp' : K ^ 2 < 2 * ((k : ℝ) * β) := hUp.trans_le (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hkReal]) hβ.le)
  exact ⟨k, hk, by linarith only [hUp'], (le_div_iff₀ hβ).1 hLo⟩

/-- With a period at least as long as the healing time, a dyadic
subperiod has a half-length comparable to the healing time. -/
theorem exists_sparseFieldDyadicClock (T : Temperature) {K : ℝ} (hK : 0 < K)
    (hLong : K ^ 2 ≤ T.val⁻¹) :
    ∃ p : ℕ, K ^ 2 / 4 ≤ coldDyadicWindow T p / 2 ∧ coldDyadicWindow T p / 2 ≤ K ^ 2 ∧
      coldDyadicWindow T p / 2 < T.val⁻¹ / 2 := by
  let l (p : ℕ) := coldDyadicWindow T p / 2
  have hLim : Tendsto l atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [l, coldDyadicWindow, mul_zero, zero_div] using
      (h.const_mul (T.val⁻¹ / 2)).div_const 2
  have hExist : ∃ p, l p ≤ K ^ 2 := (hLim.eventually_le_const (sq_pos_of_pos hK)).exists
  let p := Nat.find hExist
  have hUp := Nat.find_spec hExist
  have hShort : l p < T.val⁻¹ / 2 := by
    exact div_lt_div_of_pos_right (coldDyadicWindow_lt_period T p) (by norm_num)
  refine ⟨p, ?_, hUp, hShort⟩
  cases hp : p with
  | zero =>
    simp only [coldDyadicWindow, pow_zero, mul_one]
    linarith only [hLong]
  | succ q =>
    have hPrev : K ^ 2 < l q := lt_of_not_ge (Nat.find_min hExist (show q < p by rw [hp]; omega))
    have hScale : l p = l q / 2 := by
      simp only [hp, l, coldDyadicWindow, pow_succ]
      ring
    have hKsq : 0 ≤ K ^ 2 := sq_nonneg K
    change K ^ 2 / 4 ≤ l (q + 1)
    rw [← hp]
    linarith only [hPrev, hScale, hKsq]

end BoseEinstein
