import BoseEinstein.DeletionTransportSubperiodObservedLift
import BoseEinstein.DeletionTransportTerminalWindingLimit
import BoseEinstein.WholePeriodFreezeLossBudget

/-! # Uniform numerical budgets for the observed subperiod bath -/

namespace BoseEinstein

open Filter MarkedSegment.WholePeriodBath
open scoped ENNReal

noncomputable section

open private confinement_loss_le_quarter ofReal_quarter ofReal_half from BoseEinstein.WholePeriodFreezeLossBudget

private theorem ofReal_three_eighths : ENNReal.ofReal (3 / 8 : ℝ) = (3 : ℝ≥0∞) / 8 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
  norm_num

/-- The mesh and bath loss can be kept below one eighth uniformly for
small positive regularity at fixed time and visitor cap. -/
theorem subperiodObservedBathLoss_le_three_eighths
    {c t timeScale C u : ℝ} {M : ℝ≥0∞} (hM : M < ∞)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hScale : 0 < timeScale)
    (hTimeCap : timeScale ≤ confinementTimeCap c M) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hSmall : diluteLossCoefficient t 1 0 C * u ^ (1 / 4 : ℝ) ≤ 1 / 8) :
    M * ENNReal.ofReal (Real.exp (-c / timeScale)) + deletionArmMeshLoss t u +
      DeletionArmBathGeometry.bathLoss t C u ≤ (3 : ℝ≥0∞) / 8 := by
  have hc := confinement_loss_le_quarter hM hScale hTimeCap
  have hLoss := qualityLoss_add_bathLoss_le (c := c) (M := M) (b := timeScale)
    ht (by norm_num : (0 : ℝ) < 1) hC hu hu₁ 0
  simp only [qualityLoss, deletionMultiPeriodArmSelfLoss, Nat.cast_zero, zero_mul,
    ENNReal.ofReal_zero, add_zero] at hLoss
  have hDil : ENNReal.ofReal (diluteLossCoefficient t 1 0 C * u ^ (1 / 4 : ℝ)) ≤
      ENNReal.ofReal (1 / 8) := by
    exact ENNReal.ofReal_le_ofReal hSmall
  have hEighth : ENNReal.ofReal (1 / 8 : ℝ) = (1 : ℝ≥0∞) / 8 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
    norm_num
  refine hLoss.trans ((add_le_add hc (hDil.trans_eq hEighth)).trans_eq ?_)
  rw [← ofReal_quarter, ← hEighth, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ofReal_three_eighths]
  norm_num

/-- At fixed positive arm time and finite visitor cap, the local chart
and half-free winding budget hold for all sufficiently large boxes
after a uniform small-regularity choice. -/
theorem eventually_subperiodObservedBath_budget
    {ι : Type*} {f : Filter ι} (L : ι → SideLength)
    (hL : Tendsto (fun i ↦ (L i).val) f atTop)
    {t radius c timeScale : ℝ} {M : ℝ≥0∞} (ht : 0 < t) (visitorCap : ℕ)
    (hM : M < ∞) (hScale : 0 < timeScale) (hTimeCap : timeScale ≤ confinementTimeCap c M) :
    ∃ u₀ > (0 : ℝ), ∀ u, 0 < u → u ≤ u₀ → u ≤ 1 ∧
      ∀ᶠ i in f,
        2 * (31 * radius) ≤ (L i).val / 2 ∧
        10 * radius + subperiodObservedFrozenBound t u radius ≤ (L i).val / 2 ∧
        ENNReal.ofReal ((1 + deletionTerminalWindingRemainder (L i) t) ^ 3) * (2 : ℝ≥0∞)⁻¹ ≤
          1 - (M * ENNReal.ofReal (Real.exp (-c / timeScale)) + deletionArmMeshLoss t u +
            DeletionArmBathGeometry.bathLoss t visitorCap u) := by
  let D := diluteLossCoefficient t 1 0 (visitorCap : ℝ)
  have hD : 0 ≤ D := diluteLossCoefficient_nonneg ht.le one_pos (by positivity) 0
  let d := 1 / (8 * (D + 1))
  have hd : 0 < d := by dsimp only [d]; positivity
  refine ⟨min 1 (d ^ (4 : ℝ)), lt_min zero_lt_one (by positivity), ?_⟩
  intro u hu hu₀
  have hu₁ := hu₀.trans (min_le_left _ _)
  refine ⟨hu₁, ?_⟩
  have huPow : u ^ (1 / 4 : ℝ) ≤ d := by
    have h := Real.rpow_le_rpow hu.le (hu₀.trans (min_le_right _ _)) (by norm_num : 0 ≤ (1 / 4 : ℝ))
    rw [← Real.rpow_mul hd.le] at h
    norm_num at h
    exact h
  have hDsmall : D * d ≤ 1 / 8 := by
    dsimp only [d]
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 8 * (D + 1))]
    linarith
  have hTotal := subperiodObservedBathLoss_le_three_eighths hM ht.le
    (show 0 ≤ (visitorCap : ℝ) by positivity) hScale hTimeCap hu hu₁
    ((mul_le_mul_of_nonneg_left huPow hD).trans hDsmall)
  have hChart := hL.eventually (eventually_ge_atTop (2 * (2 * (31 * radius))))
  have hRoom := hL.eventually (eventually_ge_atTop (2 * (10 * radius + subperiodObservedFrozenBound t u radius)))
  have hW := (tendsto_deletionTerminalWindingFactor L hL ht).eventually_lt_const (by norm_num : (1 : ℝ) < 5 / 4)
  filter_upwards [hChart, hRoom, hW] with i hi hj hw
  refine ⟨by linarith only [hi], by linarith only [hj], ?_⟩
  have hTwo : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by rw [ofReal_half, one_div]
  calc
    _ ≤ ENNReal.ofReal (5 / 4 : ℝ) * (2 : ℝ≥0∞)⁻¹ :=
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hw.le) bot_le
    _ = 1 - (3 : ℝ≥0∞) / 8 := by
      rw [hTwo, ← ENNReal.ofReal_mul (by norm_num), ← ofReal_three_eighths,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    _ ≤ _ := tsub_le_tsub_left hTotal 1

end
end BoseEinstein
