import BoseEinstein.RelativeEntropyFiniteReadout
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Relative entropy under arbitrary likelihood ratios
-/

namespace BoseEinstein

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For absolutely continuous probability measures, any uniform bound on the
relative entropy of their finite readouts controls their full relative entropy.
The likelihood ratio may be unbounded and the conclusion includes finiteness. -/
theorem klDiv_le_of_finite_readouts (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hAc : μ ≪ ν)
    {C : ℝ} (hPart : ∀ (a b : ℤ) (D : Ω → (Finset.Icc a b : Finset ℤ)), Measurable D →
      (∑ x, μ.real (D ⁻¹' {x}) * (Real.log (μ.real (D ⁻¹' {x})) - Real.log (ν.real (D ⁻¹' {x})))) ≤ C) :
    klDiv μ ν ≤ ENNReal.ofReal C := by
  let ρ (x : Ω) := (μ.rnDeriv ν x).toReal
  let B (n : ℕ) : ℝ := (n : ℝ) + 1
  let t (n : ℕ) (x : Ω) : ℝ := min (B n) (max (B n)⁻¹ (ρ x))
  let f (n : ℕ) (x : Ω) : ℝ := Real.log (t n x)
  let F (n : ℕ) (x : Ω) : ℝ := ρ x * f n x + 1 - t n x
  have hρ : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ₀ (x : Ω) : 0 ≤ ρ x := ENNReal.toReal_nonneg
  have hB (n : ℕ) : 1 ≤ B n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hB₀ (n : ℕ) : 0 < B n := zero_lt_one.trans_le (hB n)
  have hInv (n : ℕ) : (B n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hB n)
  have htLower (n : ℕ) (x : Ω) : (B n)⁻¹ ≤ t n x :=
    le_min ((hInv n).trans (hB n)) (le_max_left _ _)
  have htUpper (n : ℕ) (x : Ω) : t n x ≤ B n := min_le_left _ _
  have htPos (n : ℕ) (x : Ω) : 0 < t n x := (inv_pos.mpr (hB₀ n)).trans_le (htLower n x)
  have ht (n : ℕ) : Measurable (t n) := measurable_const.min (measurable_const.max hρ)
  have hf (n : ℕ) : Measurable (f n) := (ht n).log
  have hF (n : ℕ) : Measurable (F n) := ((hρ.mul (hf n)).add_const 1).sub (ht n)
  have hfBound (n : ℕ) (x : Ω) : |f n x| ≤ Real.log (B n) := by
    rw [abs_le]
    constructor
    · rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr (hB₀ n)) (htLower n x)
    · exact Real.log_le_log (htPos n x) (htUpper n x)
  have hF₀ (n : ℕ) (x : Ω) : 0 ≤ F n x := by
    have H : t n x * f n x ≤ ρ x * f n x := by
      by_cases hx : 1 ≤ ρ x
      · have htx : 1 ≤ t n x := le_min (hB n) (hx.trans (le_max_right _ _))
        have htr : t n x ≤ ρ x := (min_le_right _ _).trans (max_le ((hInv n).trans hx) le_rfl)
        exact mul_le_mul_of_nonneg_right htr (Real.log_nonneg htx)
      · have hx' := (le_of_not_ge hx)
        have htx : t n x ≤ 1 := (min_le_right _ _).trans (max_le (hInv n) hx')
        have htr : ρ x ≤ t n x := le_min (hx'.trans (hB n)) (le_max_right _ _)
        exact mul_le_mul_of_nonpos_right htr (Real.log_nonpos (htPos n x).le htx)
    refine (klFun_nonneg (htPos n x).le).trans ?_
    change t n x * f n x + 1 - t n x ≤ ρ x * f n x + 1 - t n x
    linarith only [H]
  have hMean (n : ℕ) : (∫⁻ x, ENNReal.ofReal (F n x) ∂ν) ≤ ENNReal.ofReal C := by
    have hfμ : Integrable (f n) μ := Integrable.of_bound (hf n).aestronglyMeasurable _
      (Eventually.of_forall (fun x ↦ by simpa only [Real.norm_eq_abs] using hfBound n x))
    have htν : Integrable (t n) ν := Integrable.of_bound (ht n).aestronglyMeasurable _
      (Eventually.of_forall (fun x ↦ by
        rw [Real.norm_of_nonneg (htPos n x).le]
        exact htUpper n x))
    have hfν : Integrable (fun x ↦ ρ x * f n x) ν := by
      rw [← Measure.withDensity_rnDeriv_eq μ ν hAc] at hfμ
      exact (integrable_withDensity_iff_integrable_smul'
        (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _)).1 hfμ
    have hvar := bounded_variational_le_of_finite_readouts μ ν hAc hPart (hf n) (hfBound n)
    have hExp (x) : Real.exp (f n x) = t n x := Real.exp_log (htPos n x)
    simp_rw [hExp] at hvar
    have hM : 0 < ∫ x, t n x ∂ν := by
      have h := integral_mono (integrable_const (B n)⁻¹) htν (htLower n)
      rw [integral_const, probReal_univ, one_smul] at h
      exact (inv_pos.mpr (hB₀ n)).trans_le h
    have hFi : Integrable (F n) ν := (hfν.add (integrable_const 1)).sub htν
    rw [← ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall (hF₀ n))]
    apply ENNReal.ofReal_le_ofReal
    have hSub : (∫ x, F n x ∂ν) = (∫ x, ρ x * f n x + 1 ∂ν) - ∫ x, t n x ∂ν := by
      simpa only [F, Pi.add_apply] using (integral_sub (hfν.add (integrable_const 1)) htν)
    rw [hSub, integral_add hfν (integrable_const 1), integral_const, probReal_univ, one_smul]
    have hMul : (∫ x, ρ x * f n x ∂ν) = ∫ x, f n x ∂μ :=
      integral_toReal_rnDeriv_mul hAc
    rw [hMul]
    linarith only [hvar, Real.log_le_sub_one_of_pos hM]
  have hBlim : Tendsto B atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hIlim : Tendsto (fun n ↦ (B n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hBlim
  have hLimit (x : Ω) : Tendsto (fun n ↦ ENNReal.ofReal (F n x)) atTop (𝓝 (ENNReal.ofReal (klFun (ρ x)))) := by
    by_cases hx : ρ x = 0
    · have hclamp (n) : t n x = (B n)⁻¹ := by
        simp only [t, hx, max_eq_left (inv_nonneg.mpr (hB₀ n).le),
          min_eq_right ((hInv n).trans (hB n))]
      have hFzero (n) : F n x = 1 - (B n)⁻¹ := by simp [F, hx, hclamp]
      simp_rw [hFzero]
      simpa only [hx, klFun, zero_mul, zero_add, sub_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x := (1 : ℝ))).sub hIlim)
    · have hLo : ∀ᶠ n in atTop, (B n)⁻¹ ≤ ρ x :=
        (tendsto_order.1 hIlim).2 _ (lt_of_le_of_ne (hρ₀ x) (Ne.symm hx)) |>.mono (fun _ h ↦ h.le)
      have hHi : ∀ᶠ n in atTop, ρ x ≤ B n := hBlim.eventually_ge_atTop _
      apply tendsto_const_nhds.congr'
      filter_upwards [hLo, hHi] with n hlo hhi
      have he : t n x = ρ x := by simp only [t, max_eq_right hlo, min_eq_right hhi]
      simp only [F, f, he, klFun]
  rw [klDiv_eq_lintegral_klFun_of_ac hAc]
  calc
    _ = ∫⁻ x, liminf (fun n : ℕ ↦ ENNReal.ofReal (F n x)) atTop ∂ν :=
      lintegral_congr (fun x ↦ (hLimit x).liminf_eq.symm)
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal (F n x) ∂ν) atTop :=
      lintegral_liminf_le (fun n ↦ (hF n).ennreal_ofReal)
    _ ≤ _ := (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hMean))

end
end BoseEinstein
