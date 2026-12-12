import BoseEinstein.LongProbePartitionRatioConcentration

/-!
# The dilute error in the active-sector partition ratio

The error from restricting the ideal reference is exponentially small
in volume once the normalization cost per volume is smaller than the
Poisson rate per volume. The fugacity and ideal mass factors approach
one in the bounded-inverse-temperature regime.
-/

namespace BoseEinstein

open Filter
open scoped Topology

/-- At a maximizing sector the ideal reference normalization is bounded by
the zero-field partition comparison and the pressure cost of the probe. -/
theorem longProbe_activeSector_normalization_le {grand sector canonical pressure β μ m : ℝ}
    {j N : ℕ} (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hm : 0 ≤ m) (hj : j ≤ N)
    (hcanonical : 0 < canonical) (hpressure : 0 < pressure)
    (hactive : sector = Real.exp (β * μ * (N - j : ℕ)) * canonical * pressure) :
    Real.log grand + β * m * j - Real.log sector ≤
      Real.log grand - Real.log canonical + β * m * N - Real.log pressure := by
  have hdiff : 0 ≤ ((N - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hμ' := mul_nonneg (mul_nonneg hβ hμ) hdiff
  have hm' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (mul_nonneg hβ hm)
  rw [hactive, Real.log_mul (mul_pos (Real.exp_pos _) hcanonical).ne' hpressure.ne',
    Real.log_mul (Real.exp_pos _).ne' hcanonical.ne', Real.log_exp]
  linarith only [hμ', hm']

/-- Converting the multiplicative concentration estimate to an additive error. -/
theorem longProbe_partitionRatio_deficit_le {ratio mass ε failure : ℝ}
    (hmass : 0 ≤ mass) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hfailure : 0 ≤ failure)
    (hratio : (1 - ε) * Real.exp (-mass) * (1 - failure) ≤ ratio) :
    1 - ratio ≤ ε + mass + failure := by
  have hA : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁
  have hA₁ : 1 - ε ≤ 1 := by linarith
  have hB := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hmass)
  have hAB : (1 - ε) * Real.exp (-mass) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hB hA).trans (by simpa only [mul_one] using hA₁)
  have hlower := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-mass)) hA
  have hmass' := mul_le_mul_of_nonneg_right hA₁ hmass
  have hfailure' := mul_le_mul_of_nonneg_right hAB hfailure
  nlinarith only [hratio, hlower, hmass', hfailure']

private theorem tendsto_longProbe_concentrationError {α : Type*} {l : Filter α}
    (volume mean normalization : α → ℝ) (hvolume : Tendsto volume l atTop)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hmean : ∀ᶠ n in l, c * volume n ≤ mean n)
    (hnorm : Tendsto (fun n ↦ normalization n / volume n) l (𝓝 0)) :
    Tendsto (fun n ↦ Real.exp (normalization n - (ε ^ 2 / 4) * mean n)) l (𝓝 0) := by
  let d := (ε ^ 2 / 4) * c / 2
  have hd : 0 < d := by dsimp only [d]; positivity
  have hnorm' := (tendsto_order.1 hnorm).2 _ hd
  have hvol := tendsto_atTop.1 hvolume 1
  have hlower : ∀ᶠ n in l, d * volume n ≤ (ε ^ 2 / 4) * mean n - normalization n := by
    filter_upwards [hmean, hnorm', hvol] with n hm hn hv
    have hv' : 0 < volume n := lt_of_lt_of_le zero_lt_one hv
    have hn' := (div_le_iff₀ hv').mp hn.le
    have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ ε ^ 2 / 4 by positivity)
    dsimp only [d] at hn' ⊢
    linarith only [hm', hn']
  have hgap : Tendsto (fun n ↦ (ε ^ 2 / 4) * mean n - normalization n) l atTop :=
    tendsto_atTop_mono' l hlower (hvolume.const_mul_atTop hd)
  apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp hgap).congr'
  exact Eventually.of_forall fun n ↦ by simp only [Function.comp_apply, neg_sub]

/-- Uniform convergence of all active-sector ratios covered by common
free-energy and count bounds. For Section 7, `ι` indexes the probe lists,
their fields and the maximizing sectors for those fields. -/
theorem eventually_uniform_longProbe_activePartitionRatio {α ι : Type*} {l : Filter α}
    (volume mean normalization mass rate : α → ℝ) (ratio : α → ι → ℝ)
    (hvolume : Tendsto volume l atTop) {c : ℝ} (hc : 0 < c)
    (hmean : ∀ᶠ n in l, c * volume n ≤ mean n)
    (hnorm : Tendsto (fun n ↦ normalization n / volume n) l (𝓝 0))
    (hmass : Tendsto mass l (𝓝 0)) (hmass₀ : ∀ᶠ n in l, 0 ≤ mass n)
    (hrate : Tendsto rate l (𝓝 0))
    (hlow : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ n in l, ∀ i,
      (1 - ε) * Real.exp (-mass n) *
        (1 - Real.exp (normalization n - (ε ^ 2 / 4) * mean n)) ≤ ratio n i)
    (hupp : ∀ᶠ n in l, ∀ i, ratio n i ≤ Real.exp (rate n)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l, ∀ i, |ratio n i - 1| < δ := by
  intro δ hδ
  let ε := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεδ : ε ≤ δ / 2 := min_le_left _ _
  have hε₁ : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have herror := tendsto_longProbe_concentrationError volume mean normalization hvolume hc hε hmean hnorm
  have hsmall := (tendsto_order.1 (hmass.add herror)).2 (δ / 2) (by simpa using half_pos hδ)
  have hExp : Tendsto (fun n ↦ Real.exp (rate n)) l (𝓝 1) := by
    change Tendsto (Real.exp ∘ rate) l (𝓝 1)
    rw [← Real.exp_zero]
    exact Real.continuous_exp.continuousAt.tendsto.comp hrate
  have hupper := (tendsto_order.1 hExp).2 (1 + δ) (by linarith)
  filter_upwards [hlow ε hε hε₁, hupp, hmass₀, hsmall, hupper] with n hlo hup hm hs hu
  intro i
  have hl := longProbe_partitionRatio_deficit_le hm hε.le hε₁ (Real.exp_nonneg _) (hlo i)
  apply abs_lt.mpr
  exact ⟨by linarith only [hl, hεδ, hs], by linarith only [hup i, hu]⟩

/-- The normalized bath activity is the partition ratio times the fugacity
factor for the removed particles. The active sector has normalized weight one. -/
theorem longProbe_bathRelativeWeight_eq (Y : ℕ → ℝ) {β μ : ℝ} {j k : ℕ} (hk : k ≤ j) :
    longProbeSectorActivity β μ Y (j - k) / longProbeSectorActivity β μ Y j =
      Real.exp (-(β * μ * k)) * (Y (j - k) / Y j) := by
  unfold longProbeSectorActivity
  have hexp : Real.exp (β * μ * (j - k : ℕ)) =
      Real.exp (-(β * μ * k)) * Real.exp (β * μ * j) := by
    rw [← Real.exp_add, Nat.cast_sub hk]
    congr 1
    ring
  rw [hexp, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- The perturbed bath excess, including its field contribution, increases
by at most the logarithmic ratio loss plus the chemical potential of the
removed particles. A nonnegative field lets us drop the bath field action. -/
theorem longProbe_bathExcess_le_of_partitionRatio (Y excess field : ℕ → ℝ)
    {β μ offset loss : ℝ} {j k : ℕ} (hk : k ≤ j) (hβ : 0 < β)
    (hY : 0 < Y j) (hBath : 0 < Y (j - k))
    (hidentity : ∀ i, excess i + field i = -Real.log (Y i) / β + offset - μ * i)
    (hfield : 0 ≤ field (j - k))
    (hratio : Real.exp (-(β * loss)) ≤ Y (j - k) / Y j) :
    excess (j - k) ≤ excess j + field j + μ * k + loss := by
  have h := Real.log_le_log (Real.exp_pos _) hratio
  rw [Real.log_exp, Real.log_div hBath.ne' hY.ne'] at h
  have h' : -(Real.log (Y (j - k)) - Real.log (Y j)) / β ≤ loss :=
    (div_le_iff₀ hβ).2 (by linarith only [h])
  have hid : excess (j - k) + field (j - k) - (excess j + field j) =
      -(Real.log (Y (j - k)) - Real.log (Y j)) / β + μ * k := by
    rw [hidentity, hidentity, Nat.cast_sub hk]
    ring
  linarith only [hfield, h', hid]

end BoseEinstein
