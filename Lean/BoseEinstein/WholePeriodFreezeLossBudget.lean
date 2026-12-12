import BoseEinstein.WholePeriodRetainedFreezeKernel

/-! # A positive retained fraction at explicit dilute cutoffs -/

namespace BoseEinstein.MarkedSegment.WholePeriodBath

open OAI.HardSphere.Wiener (normPowerMean_nonneg)
open scoped ENNReal

noncomputable section

/-- The coefficient of a common (u^{1/4}) bound for the modulus,
self-contact, and frozen-bath losses. -/
def diluteLossCoefficient (T β : ℝ) (k : ℕ) (C : ℝ) : ℝ :=
  (T + 1) * deletionArmBinMomentConstant 8 * (Real.sqrt 2 / (1 / 160)) ^ 8 +
  (T + 1) * deletionArmBinMomentConstant 32 * (Real.sqrt 2 / (1 / 16)) ^ 32 +
  ((k : ℝ) * (((k : ℝ) + 1 / 2) * β + 1)) *
    (6 * (Real.sqrt (2 * Real.pi * (β / 2)))⁻¹) ^ 3 +
  (C * (T + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3)

private theorem binMomentConstant_nonneg (p : ℕ) : 0 ≤ deletionArmBinMomentConstant p := by
  unfold deletionArmBinMomentConstant
  exact mul_nonneg (by positivity) (normPowerMean_nonneg p)

theorem diluteLossCoefficient_nonneg {T β C : ℝ} (hT : 0 ≤ T) (hβ : 0 < β) (hC : 0 ≤ C) (k : ℕ) :
    0 ≤ diluteLossCoefficient T β k C := by
  have h₈ := binMomentConstant_nonneg 8
  have h₃₂ := binMomentConstant_nonneg 32
  unfold diluteLossCoefficient
  positivity

theorem qualityLoss_add_bathLoss_le {c T β b C u : ℝ} {M : ℝ≥0∞}
    (hT : 0 ≤ T) (hβ : 0 < β) (hC : 0 ≤ C) (hu : 0 < u) (hu₁ : u ≤ 1) (k : ℕ) :
    qualityLoss c M T β b k u + DeletionArmBathGeometry.bathLoss T C u ≤
      M * ENNReal.ofReal (Real.exp (-c / b)) +
        ENNReal.ofReal (diluteLossCoefficient T β k C * u ^ (1 / 4 : ℝ)) := by
  let A := (T + 1) * deletionArmBinMomentConstant 8 * (Real.sqrt 2 / (1 / 160)) ^ 8
  let B := (T + 1) * deletionArmBinMomentConstant 32 * (Real.sqrt 2 / (1 / 16)) ^ 32
  let D := ((k : ℝ) * (((k : ℝ) + 1 / 2) * β + 1)) *
    (6 * (Real.sqrt (2 * Real.pi * (β / 2)))⁻¹) ^ 3
  let E := C * (T + 1) * (6 * (Real.sqrt (2 * Real.pi))⁻¹) ^ 3
  let v := u ^ (1 / 4 : ℝ)
  have hA : 0 ≤ A := by
    have h := binMomentConstant_nonneg 8
    dsimp only [A]
    positivity
  have hB : 0 ≤ B := by
    have h := binMomentConstant_nonneg 32
    dsimp only [B]
    positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hv : 0 ≤ v := Real.rpow_nonneg hu.le _
  have hQ : u ^ (13 / 20 : ℝ) ≤ v :=
    Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num)
  have hBath : u ^ (11 / 40 : ℝ) ≤ v :=
    Real.rpow_le_rpow_of_exponent_ge hu hu₁ (by norm_num)
  let conf := M * ENNReal.ofReal (Real.exp (-c / b))
  change conf + (ENNReal.ofReal (A * v) + ENNReal.ofReal (B * u ^ (13 / 20 : ℝ))) +
      ENNReal.ofReal (D * u ^ (13 / 20 : ℝ)) + ENNReal.ofReal (E * u ^ (11 / 40 : ℝ)) ≤
    conf + ENNReal.ofReal ((A + B + D + E) * v)
  calc
    _ ≤ conf + (ENNReal.ofReal (A * v) + ENNReal.ofReal (B * v)) +
        ENNReal.ofReal (D * v) + ENNReal.ofReal (E * v) :=
      add_le_add (add_le_add (add_le_add le_rfl (add_le_add le_rfl
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hQ hB))))
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hQ hD)))
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hBath hE))
    _ = conf + ((ENNReal.ofReal (A * v) + ENNReal.ofReal (B * v)) +
        ENNReal.ofReal (D * v) + ENNReal.ofReal (E * v)) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg hA hv) (mul_nonneg hB hv),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hA hv) (mul_nonneg hB hv)) (mul_nonneg hD hv),
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg (mul_nonneg hA hv) (mul_nonneg hB hv)) (mul_nonneg hD hv))
          (mul_nonneg hE hv)]
      congr 2
      ring

/-- A sufficient physical-time cap for the confinement loss to be at
most one quarter. -/
def confinementTimeCap (c : ℝ) (M : ℝ≥0∞) : ℝ := c / (4 * (M.toReal + 1))

theorem confinementTimeCap_pos {c : ℝ} (hc : 0 < c) (M : ℝ≥0∞) : 0 < confinementTimeCap c M := by
  unfold confinementTimeCap
  positivity

private theorem ofReal_quarter : ENNReal.ofReal (1 / 4 : ℝ) = (1 : ℝ≥0∞) / 4 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  norm_num

private theorem ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 : ℝ≥0∞) / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem confinement_loss_le_quarter {c b : ℝ} {M : ℝ≥0∞} (hM : M < ∞)
    (hb : 0 < b) (hbCap : b ≤ confinementTimeCap c M) :
    M * ENNReal.ofReal (Real.exp (-c / b)) ≤ (1 : ℝ≥0∞) / 4 := by
  let d := 4 * (M.toReal + 1)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hRatio : d ≤ c / b := by
    apply (le_div_iff₀ hb).mpr
    simpa only [mul_comm d] using (le_div_iff₀ hd).mp hbCap
  have hx : d ≤ Real.exp (c / b) := by
    have he := Real.add_one_le_exp (c / b)
    linarith only [hRatio, he]
  have hExp : Real.exp (-c / b) ≤ d⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ hd hx
  have hLower : M.toReal * d⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hd]
    dsimp only [d]
    linarith
  have hReal := (mul_le_mul_of_nonneg_left hExp ENNReal.toReal_nonneg).trans hLower
  rw [← ENNReal.ofReal_toReal hM.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact (ENNReal.ofReal_le_ofReal hReal).trans_eq ofReal_quarter

/-- Once both explicit cutoffs hold, the physical whole-period kernel
retains at least half of the direct Gaussian. -/
theorem half_le_retainedFraction {c T β b C u : ℝ} {M : ℝ≥0∞} (k : ℕ)
    (hM : M < ∞) (hT : 0 ≤ T) (hβ : 0 < β) (hC : 0 ≤ C) (hb : 0 < b)
    (hbCap : b ≤ confinementTimeCap c M) (hu : 0 < u) (hu₁ : u ≤ 1)
    (huCap : u < (1 / (4 * (diluteLossCoefficient T β k C + 1))) ^ (4 : ℝ)) :
    (1 : ℝ≥0∞) / 2 ≤
      1 - (qualityLoss c M T β b k u + DeletionArmBathGeometry.bathLoss T C u) := by
  let D := diluteLossCoefficient T β k C
  have hD : 0 ≤ D := diluteLossCoefficient_nonneg hT hβ hC k
  let z := 1 / (4 * (D + 1))
  have hz : 0 < z := by dsimp only [z]; positivity
  have huPow : u ^ (1 / 4 : ℝ) < z := by
    have h := Real.rpow_lt_rpow hu.le huCap (by norm_num : 0 < (1 / 4 : ℝ))
    change u ^ (1 / 4 : ℝ) < (z ^ (4 : ℝ)) ^ (1 / 4 : ℝ) at h
    rw [← Real.rpow_mul hz.le] at h
    norm_num at h
    exact h
  have hd : D * z ≤ 1 / 4 := by
    dsimp only [z]
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 4 * (D + 1))]
    linarith
  have hDil : ENNReal.ofReal (D * u ^ (1 / 4 : ℝ)) ≤ (1 : ℝ≥0∞) / 4 :=
    (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left huPow.le hD).trans hd)).trans_eq ofReal_quarter
  have hAdd : (1 : ℝ≥0∞) / 4 + 1 / 4 = 1 / 2 := by
    rw [← ofReal_quarter, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ofReal_half]
    congr 1
    norm_num
  have hTotal := (qualityLoss_add_bathLoss_le (c := c) (M := M) (b := b) hT hβ hC hu hu₁ k).trans
    ((add_le_add (confinement_loss_le_quarter hM hb hbCap) hDil).trans_eq hAdd)
  have hHalf : (1 : ℝ≥0∞) / 2 = 1 - 1 / 2 := by norm_num
  exact hHalf.trans_le (tsub_le_tsub_left hTotal 1)

end
end BoseEinstein.MarkedSegment.WholePeriodBath
