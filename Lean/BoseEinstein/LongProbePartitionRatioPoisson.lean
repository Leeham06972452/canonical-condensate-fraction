import BoseEinstein.LongProbePartitionRatioConcentration
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson law and Gibbs reweighting for long-path probes

The scalar moment formula is derived from the Poisson distribution on
natural numbers. Repulsive Gibbs weights are bounded by one, so only the
normalizing ratio enters the comparison with the ideal reference.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The moment generating function of a natural-valued Poisson count. -/
theorem longProbe_poissonCycleCount_mgf {Ω : Type*} [MeasurableSpace Ω]
    (I : Measure Ω) (count : Ω → ℕ) (hc : Measurable count) (intensity : ℝ≥0)
    (hlaw : I.map count = poissonMeasure intensity) (t : ℝ) :
    mgf (fun x ↦ (count x : ℝ)) I t = Real.exp ((intensity : ℝ) * (Real.exp t - 1)) := by
  let f (n : ℕ) : ℝ := Real.exp ((n : ℝ) * t)
  have hf : Measurable f := Measurable.of_discrete
  change (∫ x, Real.exp (t * (count x : ℝ)) ∂I) = _
  simp_rw [mul_comm t]
  change (∫ x, f (count x) ∂I) = _
  rw [← integral_map hc.aemeasurable hf.aestronglyMeasurable, hlaw, integral_poissonMeasure]
  simp only [smul_eq_mul]
  calc
    _ = Real.exp (-(intensity : ℝ)) *
        (∑' n : ℕ, ((intensity : ℝ) * Real.exp t) ^ n / (n.factorial : ℝ)) := by
      rw [← tsum_mul_left]
      congr with n
      dsimp only [f]
      rw [mul_pow, ← Real.exp_nat_mul]
      ring
    _ = _ := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((intensity : ℝ) * Real.exp t)).tsum_eq,
        ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring

/-- Restricting the grand-canonical law to a sector and multiplying by
Gibbs weights in `[0, 1]` loses at most the normalizing factor. -/
theorem longProbe_sectorMeasure_le_of_weight_le_one {Ω : Type*} [MeasurableSpace Ω]
    (I : Measure Ω) {weight : Ω → ℝ≥0∞} (hweight : ∀ x, weight x ≤ 1) (normalization : ℝ) :
    I.withDensity (fun x ↦ ENNReal.ofReal (Real.exp normalization) * weight x) ≤
      ENNReal.ofReal (Real.exp normalization) • I := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards with x
  simpa only [mul_one] using mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp normalization))) (hweight x)

/-- The mass and sector restriction contribute this exact normalization. -/
theorem longProbe_sectorNormalization_eq {grand sector mass : ℝ}
    (hgrand : 0 < grand) (hsector : 0 < sector) :
    Real.exp (Real.log grand + mass - Real.log sector) =
      grand / (Real.exp (-mass) * sector) := by
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hgrand, Real.exp_neg,
    Real.exp_log hsector, Real.exp_neg]
  field_simp [(Real.exp_pos mass).ne', hsector.ne']

/-- The lower partition ratio using the Poisson law and the normalized
Gibbs density directly. The deletion inequality is for the marked count
in the perturbed sector, before the field and interactions are dropped. -/
theorem longProbe_activePartitionRatio_ge_of_poissonLaw {Ω : Type*} [MeasurableSpace Ω]
    (I P : Measure Ω) [IsProbabilityMeasure I] [IsProbabilityMeasure P]
    (count : Ω → ℕ) (hcount : Measurable count) (hcountInt : Integrable (fun x ↦ (count x : ℝ)) P)
    {coefficient mass normalization ε : ℝ} {intensity : ℝ≥0}
    {Y : ℕ → ℝ} {j k : ℕ} (hcoefficient : 0 < coefficient) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hmean : (intensity : ℝ) = coefficient * Real.exp (-mass))
    (hlaw : I.map count = poissonMeasure intensity)
    {weight : Ω → ℝ≥0∞} (hweight : ∀ x, weight x ≤ 1)
    (hP : P = I.withDensity (fun x ↦ ENNReal.ofReal (Real.exp normalization) * weight x))
    (hremove : (∫ x, (count x : ℝ) ∂P) ≤ coefficient * (Y (j - k) / Y j)) :
    (1 - ε) * Real.exp (-mass) *
      (1 - Real.exp (normalization - (ε ^ 2 / 4) * (coefficient * Real.exp (-mass)))) ≤
      Y (j - k) / Y j := by
  have hc : Measurable (fun x ↦ (count x : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp hcount
  have hdom := longProbe_sectorMeasure_le_of_weight_le_one I hweight normalization
  rw [← hP] at hdom
  have hint : Integrable (fun x ↦ Real.exp ((-(ε / 2)) * (count x : ℝ))) I := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  have hmgf := longProbe_poissonCycleCount_mgf I count hcount intensity hlaw (-(ε / 2))
  rw [hmean] at hmgf
  exact longProbe_activePartitionRatio_ge_of_cycleCount I P (fun x ↦ (count x : ℝ)) hc
    (fun x ↦ Nat.cast_nonneg (count x)) hcountInt hcoefficient hε hε₁ hdom hint hmgf hremove

end BoseEinstein
