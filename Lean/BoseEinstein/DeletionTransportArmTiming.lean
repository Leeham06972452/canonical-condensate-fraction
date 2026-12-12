import BoseEinstein.OpenArmBridgeContact
import BoseEinstein.PinnedBridgeIncrement

/-! # Arm times and the variance bounds for contact estimates -/

namespace BoseEinstein

open OAI.HardSphere.Bridge OAI.HardSphere.Wiener

noncomputable section

/-- Half the duration of the selected odd number of periods. -/
def deletionMultiPeriodArmTime (β t₀ r : ℝ) : ℝ :=
  ((⌊t₀ * r ^ 2 / β⌋₊ : ℝ) + 1 / 2) * β

/-- Rounding the number of periods preserves the quadratic heat-time scale. -/
theorem deletionMultiPeriodArmTime_bounds {β t₀ r : ℝ} (hβ : 0 < β) (ht₀ : 0 < t₀) (hr : 0 < r)
    (hPeriod : β ≤ t₀ * r ^ 2) :
    (t₀ / 2) * r ^ 2 ≤ deletionMultiPeriodArmTime β t₀ r ∧
      deletionMultiPeriodArmTime β t₀ r ≤ (3 * t₀ / 2) * r ^ 2 := by
  let a := t₀ * r ^ 2 / β
  let n := ⌊a⌋₊
  have hPos : 0 ≤ a := by dsimp [a]; positivity
  have hUpper : (n : ℝ) * β ≤ t₀ * r ^ 2 := (le_div_iff₀ hβ).1 (Nat.floor_le hPos)
  have hLower : t₀ * r ^ 2 < ((n : ℝ) + 1) * β := (div_lt_iff₀ hβ).1 (Nat.lt_floor_add_one a)
  change (t₀ / 2) * r ^ 2 ≤ ((n : ℝ) + 1 / 2) * β ∧
    ((n : ℝ) + 1 / 2) * β ≤ (3 * t₀ / 2) * r ^ 2
  exact ⟨by nlinarith only [hLower, hPeriod], by nlinarith only [hUpper, hPeriod]⟩

/-- Outside both pin buffers the position variance is at least the
buffer length in physical time. -/
theorem deletionArmBuffer_le_legVariance {t δ : ℝ} (ht : 0 ≤ t) (s : Time)
    (hLeft : δ ≤ t * (s : ℝ)) (hRight : δ ≤ t * (1 - (s : ℝ))) :
    δ ≤ (legVariance t s : ℝ) := by
  rw [legVariance_val ht]
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · have h : 1 ≤ 2 * (1 - (s : ℝ)) := by linarith
    nlinarith only [hLeft, mul_le_mul_of_nonneg_left h (mul_nonneg ht s.property.1)]
  · have h : 1 ≤ 2 * (s : ℝ) := by linarith
    nlinarith only [hRight, mul_le_mul_of_nonneg_left h
      (mul_nonneg ht (sub_nonneg.mpr s.property.2))]

/-- The increment variance at a nonzero equal-phase separation in a
half-integer-period arm is at least half a period. -/
theorem deletionMultiPeriodArm_selfVariance_ge {β : ℝ} (hβ : 0 < β) (k n : ℕ)
    (hn : 0 < n) (p : Time) (hGap : ((k : ℝ) + 1 / 2) * β * (p : ℝ) = (n : ℝ) * β) :
    β / 2 ≤ (scaledBridgeDifferenceVariance (((k : ℝ) + 1 / 2) * β) p : ℝ) := by
  let t := ((k : ℝ) + 1 / 2) * β
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hLe : (n : ℝ) ≤ (k : ℝ) + 1 / 2 := by
    apply (mul_le_mul_iff_of_pos_right hβ).mp
    rw [← hGap]
    exact mul_le_of_le_one_right ht p.property.2
  have hnk : n ≤ k := by
    by_contra h
    have hn' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
    linarith only [hLe, hn']
  have hLeft : β / 2 ≤ t * (p : ℝ) := by
    have hOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    change β / 2 ≤ ((k : ℝ) + 1 / 2) * β * (p : ℝ)
    rw [hGap]
    nlinarith only [mul_le_mul_of_nonneg_right hOne hβ.le, hβ]
  have hRight : β / 2 ≤ t * (1 - (p : ℝ)) := by
    rw [mul_sub, mul_one]
    change β / 2 ≤ ((k : ℝ) + 1 / 2) * β - ((k : ℝ) + 1 / 2) * β * (p : ℝ)
    rw [hGap]
    have hCast : (n : ℝ) ≤ k := by exact_mod_cast hnk
    nlinarith only [mul_le_mul_of_nonneg_right hCast hβ.le]
  have h := deletionArmBuffer_le_legVariance ht p hLeft hRight
  rw [legVariance_val ht] at h
  have h₀ : 0 ≤ 2 * (((k : ℝ) + 1 / 2) * β) * ((p : ℝ) * (1 - (p : ℝ))) :=
    mul_nonneg (mul_nonneg (by norm_num) ht) (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2))
  unfold scaledBridgeDifferenceVariance
  rw [Real.coe_toNNReal _ h₀, ← mul_assoc]
  exact h

end
end BoseEinstein
