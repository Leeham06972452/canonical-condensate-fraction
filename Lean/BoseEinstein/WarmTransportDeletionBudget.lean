import BoseEinstein.WarmTransportHeldThresholdLoss
import BoseEinstein.WarmTransportTwoEndpointAssembly

/-! # Common intensity cutoff and the terminal error budget -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {E : Type*} [MeasurableSpace E]

/-- The cutoff used in the common deletion weight, expressed on the
same held record for both endpoint orientations. -/
def warmTransportHighIntensity (e : ℝ) (a c : E → ℝ) : Set E :=
  {x | e / 2 ≤ a x ∧ e / 2 ≤ c x}

theorem measurableSet_warmTransportHighIntensity (e : ℝ) {a c : E → ℝ}
    (ha : Measurable a) (hc : Measurable c) :
    MeasurableSet (warmTransportHighIntensity e a c) :=
  (measurableSet_le measurable_const ha).inter (measurableSet_le measurable_const hc)

omit [MeasurableSpace E] in
theorem mem_warmTransportHighIntensity_of_commonWeight_pos
    {e : ℝ} {a c : E → ℝ} {x : E} (h : 0 < commonDeletionWeight e e (a x) (c x)) :
    x ∈ warmTransportHighIntensity e a c := by
  unfold commonDeletionWeight at h
  split at h
  · rename_i hMin
    exact le_min_iff.mp hMin
  · exact False.elim (lt_irrefl _ h)

/-- The target intensity cancels the reciprocal threshold in the
exceptional probability estimate. -/
theorem warmTransportHighIntensity_badMass_le (ν : Measure E) [IsFiniteMeasure ν]
    {e err : ℝ} (he : 0 < e) {a c : E → ℝ} (ha : Measurable a) (hc : Measurable c)
    (haI : Integrable a ν) (hcI : Integrable c ν)
    (hErrA : (∫ x, |a x - e| ∂ν) ≤ err) (hErrC : (∫ x, |c x - e| ∂ν) ≤ err) :
    e * ν.real (warmTransportHighIntensity e a c)ᶜ ≤ 4 * err := by
  have h := warmTransportTerminalThresholdLoss_le ν ha hc haI hcI (half_pos he)
    (half_lt_self he) hErrA hErrC
  have hSet : (warmTransportHighIntensity e a c)ᶜ = {x | a x < e - e / 2 ∨ c x < e - e / 2} := by
    ext x
    change ¬ (e / 2 ≤ a x ∧ e / 2 ≤ c x) ↔ a x < e - e / 2 ∨ c x < e - e / 2
    rw [show e - e / 2 = e / 2 by ring, not_and_or, not_le, not_le]
  rw [hSet]
  apply (mul_le_mul_of_nonneg_left h.2.1 he.le).trans_eq
  field_simp
  ring

/-- A single scalar tolerance controls every term in the two-orientation
estimate, including the exceptional probability weighted by target mass. -/
theorem warmTransportTwoEndpoint_error_le
    {e error loss errHit errUnary reject bad clear route change : ℝ}
    (he : e ∈ Icc (0 : ℝ) 1) (hError : 0 < error)
    (hLoss : loss ≤ min 1 error / 64) (hHit : errHit ≤ min 1 error / 64)
    (hUnary : errUnary ≤ min 1 error / 64) (hReject : reject ≤ min 1 error / 64)
    (hClear : clear ≤ min 1 error / 64) (hRoute : route ≤ min 1 error / 64)
    (hChange : change ≤ min 1 error / 64) (hBad : e * bad ≤ 4 * (min 1 error / 64))
    (hRoute₀ : 0 ≤ route) :
    2 * (loss + (clear + route * (e + errUnary) + errHit + errUnary + 2 * e * (reject + bad))) +
      change * e + 10 * errUnary + 2 * e * reject ≤ error := by
  let t := min 1 error / 64
  have ht₀ : 0 ≤ t := div_nonneg (le_min zero_le_one hError.le) (by norm_num)
  have ht₁ : t ≤ 1 := by
    dsimp only [t]
    linarith only [min_le_left (1 : ℝ) error]
  have ht : 64 * t ≤ error := by
    dsimp only [t]
    linarith only [min_le_right (1 : ℝ) error]
  change errUnary ≤ t at hUnary
  have heC : e + errUnary ≤ 2 := by linarith only [he.2, hUnary, ht₁]
  have hr : route * (e + errUnary) ≤ 2 * t :=
    (mul_le_mul_of_nonneg_left heC hRoute₀).trans
      (by rw [mul_comm route]; exact mul_le_mul_of_nonneg_left hRoute (by norm_num))
  have hR : e * reject ≤ t :=
    (mul_le_mul_of_nonneg_left hReject he.1).trans (mul_le_of_le_one_left ht₀ he.2)
  have hC : change * e ≤ t :=
    (mul_le_mul_of_nonneg_right hChange he.1).trans (mul_le_of_le_one_right ht₀ he.2)
  change loss ≤ t at hLoss
  change errHit ≤ t at hHit
  change clear ≤ t at hClear
  change e * bad ≤ 4 * t at hBad
  linarith only [hLoss, hHit, hUnary, hClear, hr, hR, hC, hBad, ht₀, ht]

/-- Choose the physical marking and selection rates before the clock and
the three ordered spatial limits. The same rates meet the terminal
concentration and the manuscript mass-loss requirements. -/
theorem exists_warmTransportDeletionRates
    {massTolerance tolerance : ℝ} (hMass : 0 < massTolerance) (hTol : 0 < tolerance) :
    ∃ η ∈ Ioc (0 : ℝ) (1 / 8), ∃ limit > (0 : ℝ),
      4 * η ≤ massTolerance / 5 ∧ 6 * limit * (1 + massTolerance / 10) ≤ massTolerance / 5 ∧
      12 * η ≤ tolerance / 4 ∧ 6 * limit * (1 + tolerance / 24) ≤ tolerance / 4 := by
  let η := min (1 / 8 : ℝ) (min (massTolerance / 20) (tolerance / 48))
  let limit := min (massTolerance / (30 * (1 + massTolerance / 10)))
    (tolerance / (24 * (1 + tolerance / 24)))
  have hdM : 0 < 30 * (1 + massTolerance / 10) := by positivity
  have hdT : 0 < 24 * (1 + tolerance / 24) := by positivity
  have hηM : η ≤ massTolerance / 20 := (min_le_right _ _).trans (min_le_left _ _)
  have hηT : η ≤ tolerance / 48 := (min_le_right _ _).trans (min_le_right _ _)
  have hM := (le_div_iff₀ hdM).mp (min_le_left
    (massTolerance / (30 * (1 + massTolerance / 10))) (tolerance / (24 * (1 + tolerance / 24))))
  have hT := (le_div_iff₀ hdT).mp (min_le_right
    (massTolerance / (30 * (1 + massTolerance / 10))) (tolerance / (24 * (1 + tolerance / 24))))
  refine ⟨η, ⟨by dsimp only [η]; positivity, min_le_left _ _⟩, limit, by dsimp only [limit]; positivity,
    by linarith only [hηM], ?_, by linarith only [hηT], ?_⟩
  · change limit * (30 * (1 + massTolerance / 10)) ≤ massTolerance at hM
    nlinarith only [hM]
  · change limit * (24 * (1 + tolerance / 24)) ≤ tolerance at hT
    nlinarith only [hT]

/-- The observed positive terminal intensity already supplies a point
of the common remainder space. It can be used for Markov fallbacks on
rejected fibres without imposing a separate inhabitedness assumption. -/
theorem nonempty_warmTransportRemainder_of_hitDeviation {Y : Type*} [MeasurableSpace Y]
    (ν : Measure E) [IsProbabilityMeasure ν] (K : Kernel E Y) {e : ℝ} (he : 0 < e)
    (h : (∫ x, |(K x).real univ - e| ∂ν) < e) : Nonempty Y := by
  by_contra hn
  let _ : IsEmpty Y := not_nonempty_iff.mp hn
  have hEmpty : (univ : Set Y) = ∅ := by
    ext y
    exact isEmptyElim y
  simp only [hEmpty, measureReal_empty, zero_sub, abs_neg, abs_of_pos he, integral_const,
    probReal_univ, one_smul] at h
  exact (lt_irrefl e) h

end
end BoseEinstein
