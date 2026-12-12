import BoseEinstein.IdealAnnulusPressure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The ideal logarithmic pressure series

The heat series evaluates the continuum logarithmic pressure and gives a
bound for the error from positive mass. This is the normalization needed
for the measured entropy estimate.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

noncomputable section

/-- The value of the Riemann zeta series at five halves. -/
def zetaFiveHalves : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))

/-- The ideal massless logarithmic pressure, equal to inverse temperature
times the pressure in the rescaled variables. -/
def idealContinuumLogPressure (β : ℝ) : ℝ :=
  β ^ (-(3 / 2 : ℝ)) * zetaFiveHalves

private theorem hasSum_idealLogWeight {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1) * a) / ((n : ℝ) + 1)) (idealLogWeight a) := by
  have hr : |Real.exp (-a)| < 1 := by
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.2 (neg_neg_of_pos ha)
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hr
  refine h.congr_fun (fun n ↦ ?_)
  rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
  congr 2
  ring

private theorem summable_pSeries_add_one {s : ℝ} (hs : s < -1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ s) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hs)

private theorem summable_pressureSeries {β m : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) :
    Summable (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1) * (β * m)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
  refine (summable_pSeries_add_one (by norm_num : -(5 / 2 : ℝ) < -1)).of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _)) ?_
  intro n
  exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (by positivity)) (mul_nonneg hβ.le hm)))

private theorem lintegral_pressureTerm (β m : ℝ) (hβ : 0 < β) (n : ℕ) :
    (∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal
      (Real.exp (-((n : ℝ) + 1) * continuumIdealGap β m x) / ((n : ℝ) + 1))) =
      ENNReal.ofReal (((2 * Real.pi) ^ 3 * β ^ (-(3 / 2 : ℝ))) *
        (Real.exp (-((n : ℝ) + 1) * (β * m)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ)))) := by
  let t := (n : ℝ) + 1
  let a := β * rescaledKineticCoefficient * t
  let c := Real.exp (-t * (β * m)) / t
  have ht : 0 < t := by positivity
  have ha : 0 < a := mul_pos (mul_pos hβ rescaledKineticCoefficient_pos) ht
  have hc : 0 ≤ c := div_nonneg (Real.exp_nonneg _) ht.le
  have hg : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-a * momentumEuclideanNorm x ^ 2))) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_momentumEuclideanNorm.pow 2))).measurable.ennreal_ofReal
  have heq (x : Fin 3 → ℝ) :
      Real.exp (-t * continuumIdealGap β m x) / t =
        c * Real.exp (-a * momentumEuclideanNorm x ^ 2) := by
    dsimp only [c, a, continuumIdealGap]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  have hf : t ^ (-(3 / 2 : ℝ)) / t = t ^ (-(5 / 2 : ℝ)) := by
    calc
      _ = t ^ (-(3 / 2 : ℝ)) / t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ (-(3 / 2 : ℝ) - 1) := (Real.rpow_sub ht _ _).symm
      _ = _ := by congr 1; norm_num
  change (∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal (Real.exp (-t * continuumIdealGap β m x) / t)) = _
  simp_rw [heq, ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ hg, lintegral_momentumGaussian ha, ← ENNReal.ofReal_mul hc]
  change ENNReal.ofReal (c * (Real.sqrt (Real.pi / (β * rescaledKineticCoefficient * ((n : ℝ) + 1)))) ^ 3) = _
  rw [gaussian_modeIntegral_factor hβ n]
  change ENNReal.ofReal (c * ((2 * Real.pi) ^ 3 * (β ^ (-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ))))) = _
  congr 1
  rw [← hf]
  unfold c
  ring

/-- The continuum log-occupation weight is integrable at nonnegative mass,
and its pressure is given by the heat series. -/
theorem massiveIdealContinuumLogPressure_series {β m : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) :
    Integrable (fun x ↦ idealLogWeight (continuumIdealGap β m x)) volume ∧
      massiveIdealContinuumLogPressure β m =
        β ^ (-(3 / 2 : ℝ)) *
          (∑' n : ℕ, Real.exp (-((n : ℝ) + 1) * (β * m)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
  let f (x : Fin 3 → ℝ) := idealLogWeight (continuumIdealGap β m x)
  let G (n : ℕ) (x : Fin 3 → ℝ) := ENNReal.ofReal
    (Real.exp (-((n : ℝ) + 1) * continuumIdealGap β m x) / ((n : ℝ) + 1))
  let v (n : ℕ) := Real.exp (-((n : ℝ) + 1) * (β * m)) * ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))
  let c := (2 * Real.pi) ^ 3 * β ^ (-(3 / 2 : ℝ))
  have hs := summable_pressureSeries hβ hm
  have hf : Measurable f :=
    (measurable_const.sub
      (Real.continuous_exp.comp (continuous_continuumIdealGap β m).neg).measurable).log.neg
  have hnonneg (x : Fin 3 → ℝ) : 0 ≤ f x := idealLogWeight_nonneg
    (mul_nonneg hβ.le (add_nonneg (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm))
  have hG (n : ℕ) : Measurable (G n) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_continuumIdealGap β m))).div_const
      _).measurable.ennreal_ofReal
  have hnot : ∀ᵐ x : Fin 3 → ℝ ∂volume, x ≠ 0 := by
    change ({0}ᶜ : Set (Fin 3 → ℝ)) ∈ ae volume
    exact compl_mem_ae_iff.mpr (measure_singleton (0 : Fin 3 → ℝ))
  have hc : 0 ≤ c := mul_nonneg (by positivity) (Real.rpow_nonneg hβ.le _)
  have hv (n : ℕ) : 0 ≤ v n := mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hlin : (∫⁻ x, ENNReal.ofReal (f x)) = ENNReal.ofReal (c * (∑' n, v n)) := by
    calc
      _ = ∫⁻ x, ∑' n, G n x := by
        apply lintegral_congr_ae
        filter_upwards [hnot] with x hx
        have hn : 0 < momentumEuclideanNorm x :=
          (norm_pos_iff.2 hx).trans_le (coordinate_supNorm_le_momentumEuclideanNorm x)
        have ha : 0 < continuumIdealGap β m x := mul_pos hβ
          (add_pos_of_pos_of_nonneg (mul_pos rescaledKineticCoefficient_pos (sq_pos_of_pos hn)) hm)
        have hsum := hasSum_idealLogWeight ha
        change ENNReal.ofReal (idealLogWeight (continuumIdealGap β m x)) = _
        rw [← hsum.tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun n ↦ div_nonneg (Real.exp_nonneg _) (by positivity)) hsum.summable]
      _ = ∑' n, ∫⁻ x, G n x := lintegral_tsum fun n ↦ (hG n).aemeasurable
      _ = ∑' n, ENNReal.ofReal (c * v n) :=
        tsum_congr (lintegral_pressureTerm β m hβ)
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hc (hv n)) (hs.mul_left c),
          hs.tsum_mul_left c]
  have hi : Integrable f volume :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
      (Eventually.of_forall hnonneg)).1 (hlin.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hi, ?_⟩
  have hreal := (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnonneg)).trans hlin
  have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg)
    (mul_nonneg hc (tsum_nonneg hv))).1 hreal
  change (∫ x, f x) / (2 * Real.pi) ^ 3 = β ^ (-(3 / 2 : ℝ)) * ∑' n, v n
  rw [heq]
  unfold c
  field_simp [Real.pi_ne_zero]

theorem massiveIdealContinuumLogPressure_zero {β : ℝ} (hβ : 0 < β) :
    massiveIdealContinuumLogPressure β 0 = idealContinuumLogPressure β := by
  rw [(massiveIdealContinuumLogPressure_series hβ (le_refl (0 : ℝ))).2]
  simp only [mul_zero, Real.exp_zero, one_mul,
    idealContinuumLogPressure, zetaFiveHalves]

/-- A nonnegative mass can only reduce the continuum logarithmic pressure. -/
theorem massiveIdealContinuumLogPressure_le {β m : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) :
    massiveIdealContinuumLogPressure β m ≤ idealContinuumLogPressure β := by
  rw [(massiveIdealContinuumLogPressure_series hβ hm).2, idealContinuumLogPressure, zetaFiveHalves]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hβ.le _)
  refine (summable_pressureSeries hβ hm).tsum_le_tsum (fun n ↦ ?_)
    (summable_pSeries_add_one (by norm_num))
  apply mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _)
  exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (by positivity)) (mul_nonneg hβ.le hm))

/-- The loss in continuum pressure is at most the mass times the ideal
critical density, with the inverse-temperature factor for logarithmic pressure. -/
theorem idealContinuumLogPressure_sub_massive_le {β m : ℝ} (hβ : 0 < β) (hm : 0 ≤ m) :
    idealContinuumLogPressure β - massiveIdealContinuumLogPressure β m ≤
      β * m * (zetaThreeHalves * β ^ (-(3 / 2 : ℝ))) := by
  let w (n : ℕ) := ((n : ℝ) + 1) ^ (-(5 / 2 : ℝ))
  let v (n : ℕ) := Real.exp (-((n : ℝ) + 1) * (β * m)) * w n
  let d (n : ℕ) := ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  have hw : Summable w := summable_pSeries_add_one (by norm_num)
  have hv : Summable v := summable_pressureSeries hβ hm
  have hd : Summable d := summable_pSeries_add_one (by norm_num)
  have hterm (n : ℕ) : w n - v n ≤ (β * m) * d n := by
    let t := (n : ℝ) + 1
    have ht : 0 < t := by positivity
    have hsmall : 1 - Real.exp (-t * (β * m)) ≤ t * (β * m) := by
      linarith only [Real.add_one_le_exp (-t * (β * m))]
    have htW : t * w n = d n := by
      change t * t ^ (-(5 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ))
      rw [mul_comm, ← Real.rpow_add_one ht.ne']
      congr 1
      norm_num
    calc
      _ = (1 - Real.exp (-t * (β * m))) * w n := by dsimp only [v, t]; ring
      _ ≤ t * (β * m) * w n := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg ht.le _)
      _ = _ := by rw [show t * (β * m) * w n = (β * m) * (t * w n) by ring, htW]
  have hsum := (hw.sub hv).tsum_le_tsum hterm (hd.mul_left (β * m))
  rw [hw.tsum_sub hv, hd.tsum_mul_left] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hβ.le (-(3 / 2 : ℝ)))
  rw [idealContinuumLogPressure, (massiveIdealContinuumLogPressure_series hβ hm).2]
  change β ^ (-(3 / 2 : ℝ)) * (∑' n, w n) - β ^ (-(3 / 2 : ℝ)) * (∑' n, v n) ≤
    β * m * ((∑' n, d n) * β ^ (-(3 / 2 : ℝ)))
  rw [← mul_sub]
  exact hmul.trans_eq (by ring)

/-- The continuum massive pressure converges to the massless value when
the mass vanishes and the inverse temperature has a positive limit. -/
theorem tendsto_massiveIdealContinuumLogPressure {ι : Type*} {l : Filter ι}
    {β m : ι → ℝ} {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβpos : ∀ i, 0 < β i)
    (hm₀ : ∀ i, 0 ≤ m i) (hβ : Tendsto β l (𝓝 β₀)) (hm : Tendsto m l (𝓝 0)) :
    Tendsto (fun i ↦ massiveIdealContinuumLogPressure (β i) (m i)) l
      (𝓝 (idealContinuumLogPressure β₀)) := by
  have hpow := hβ.rpow_const (p := -(3 / 2 : ℝ)) (.inl hβ₀.ne')
  have hp : Tendsto (fun i ↦ idealContinuumLogPressure (β i)) l
      (𝓝 (idealContinuumLogPressure β₀)) := hpow.mul tendsto_const_nhds
  have hρ : Tendsto (fun i ↦ zetaThreeHalves * β i ^ (-(3 / 2 : ℝ))) l
      (𝓝 (zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)))) := tendsto_const_nhds.mul hpow
  have he : Tendsto (fun i ↦ β i * m i * (zetaThreeHalves * β i ^ (-(3 / 2 : ℝ)))) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hβ.mul hm).mul hρ
  have hlower := hp.sub he
  rw [sub_zero] at hlower
  exact hlower.squeeze hp (fun i ↦ sub_le_comm.1 (idealContinuumLogPressure_sub_massive_le
    (hβpos i) (hm₀ i))) (fun i ↦ massiveIdealContinuumLogPressure_le (hβpos i) (hm₀ i))

end
end BoseEinstein
