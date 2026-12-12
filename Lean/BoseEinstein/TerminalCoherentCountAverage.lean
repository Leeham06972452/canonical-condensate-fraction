import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial averages of decaying covariances

The normalized integral over a pair of terminal cubes is controlled by the
volume of a fixed neighborhood of the diagonal. The estimate applies to
every measurable window of the given volume, uniformly in its location.
-/

namespace BoseEinstein

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- A bound for the double integral of a stationary covariance. -/
theorem norm_integral_sub_covariance_le (μ : Measure E)
    [IsAddLeftInvariant μ] [IsNegInvariant μ] {s K : Set E}
    (hsf : μ s ≠ ∞) (hK : MeasurableSet K) (hKf : μ K ≠ ∞)
    {c : E → ℝ} (hc : Measurable c) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hBound : ∀ z, ‖c z‖ ≤ C) (hSmall : ∀ z ∉ K, ‖c z‖ ≤ δ) :
    ‖∫ x in s, ∫ y in s, c (x - y) ∂μ ∂μ‖ ≤
      (C * μ.real K + δ * μ.real s) * μ.real s := by
  let ν := μ.restrict s
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hsf.lt_top⟩
  let f (z : E × E) := c (z.1 - z.2)
  have hf : Measurable f := hc.comp (measurable_fst.sub measurable_snd)
  have hInt : Integrable f (ν.prod ν) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun z ↦ hBound (z.1 - z.2))
  have hInner (x : E) : ‖∫ y, c (x - y) ∂ν‖ ≤ C * μ.real K + δ * μ.real s := by
    let A := (fun y : E ↦ x - y) ⁻¹' K
    have hMP : MeasurePreserving (fun y : E ↦ x - y) μ μ := by
      rw [show (fun y : E ↦ x - y) = (fun y ↦ x + y) ∘ Neg.neg from
        funext (fun y ↦ sub_eq_add_neg x y)]
      exact (measurePreserving_add_left μ x).comp (measurePreserving_neg μ)
    have hA : MeasurableSet A := hMP.measurable hK
    have hAV : μ A = μ K := hMP.measure_preimage hK.nullMeasurableSet
    have hAVν : ν.real A ≤ μ.real K := by
      have h : ν A ≤ μ K := by
        rw [← hAV]
        exact Measure.le_iff'.mp (Measure.restrict_le_self (μ := μ) (s := s)) A
      exact ENNReal.toReal_mono hKf h
    have hMajorant (y : E) :
        ‖c (x - y)‖ ≤ A.indicator (fun _ ↦ C) y + δ := by
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        exact (hBound _).trans (le_add_of_nonneg_right hδ)
      · rw [indicator_of_notMem hy, zero_add]
        exact hSmall _ hy
    have hInd : Integrable (A.indicator (fun _ ↦ C)) ν :=
      (integrable_const C).indicator hA
    have hNorm : Integrable (fun y ↦ ‖c (x - y)‖) ν :=
      (integrable_const C).mono' ((hc.comp hMP.measurable).norm.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by simpa using hBound (x - y))
    calc
      ‖∫ y, c (x - y) ∂ν‖ ≤ ∫ y, ‖c (x - y)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y, A.indicator (fun _ ↦ C) y + δ ∂ν :=
        integral_mono hNorm (hInd.add (integrable_const δ)) hMajorant
      _ = ν.real A * C + μ.real s * δ := by
        rw [integral_add hInd (integrable_const δ), integral_indicator hA,
          setIntegral_const, integral_const, smul_eq_mul, smul_eq_mul]
        simp [ν, Measure.real]
      _ ≤ C * μ.real K + δ * μ.real s := by
        rw [mul_comm (ν.real A), mul_comm (μ.real s)]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hAVν hC) _
  change ‖∫ x, ∫ y, f (x, y) ∂ν ∂ν‖ ≤ _
  calc
    ‖∫ x, ∫ y, f (x, y) ∂ν ∂ν‖ ≤ ∫ x, ‖∫ y, f (x, y) ∂ν‖ ∂ν :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : E, C * μ.real K + δ * μ.real s ∂ν :=
      integral_mono hInt.integral_prod_left.norm (integrable_const _) hInner
    _ = _ := by
      rw [integral_const, smul_eq_mul, mul_comm]
      simp [ν, Measure.real]

/-- Bounded covariances that vanish at infinity have zero normalized spatial
average on every sequence or net of windows with diverging volume. -/
theorem tendsto_normalized_integral_sub_covariance {ι : Type*} {l : Filter ι}
    (μ : Measure E) [IsAddLeftInvariant μ] [IsNegInvariant μ] [IsLocallyFiniteMeasure μ]
    (s : ι → Set E) (hsf : ∀ i, μ (s i) ≠ ∞)
    (hVolume : Tendsto (fun i ↦ μ.real (s i)) l atTop)
    {c : E → ℝ} (hc : Measurable c) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ z, ‖c z‖ ≤ C) (hDecay : Tendsto c (cocompact E) (𝓝 0)) :
    Tendsto (fun i ↦ (∫ x in s i, ∫ y in s i, c (x - y) ∂μ ∂μ) /
      (μ.real (s i)) ^ 2) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hFar : {z : E | ‖c z‖ < ε / 2} ∈ cocompact E := by
    change ∀ᶠ z in cocompact E, ‖c z‖ < ε / 2
    simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs] using
      (Metric.tendsto_nhds.mp hDecay (ε / 2) (half_pos hε))
  obtain ⟨K, hK, hFarK⟩ := mem_cocompact.mp hFar
  have hInverse : Tendsto (fun i ↦ (C * μ.real K) / μ.real (s i)) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := C * μ.real K)).mul
        (tendsto_inv_atTop_zero.comp hVolume)
  filter_upwards [hVolume.eventually_gt_atTop 0,
    Metric.tendsto_nhds.mp hInverse (ε / 2) (half_pos hε)] with i hVi hIi
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hVi _), div_lt_iff₀ (pow_pos hVi _)]
  have hIi' : C * μ.real K < (ε / 2) * μ.real (s i) := by
    apply (div_lt_iff₀ hVi).mp
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hIi)
  have hInt := norm_integral_sub_covariance_le μ (hsf i) hK.measurableSet
    hK.measure_lt_top.ne hc hC (half_pos hε).le hBound (fun z hz ↦ (hFarK hz).le)
  rw [Real.norm_eq_abs] at hInt
  refine hInt.trans_lt ?_
  calc
    (C * μ.real K + ε / 2 * μ.real (s i)) * μ.real (s i) <
        (ε / 2 * μ.real (s i) + ε / 2 * μ.real (s i)) * μ.real (s i) :=
      mul_lt_mul_of_pos_right (add_lt_add_left hIi' _) hVi
    _ = ε * μ.real (s i) ^ 2 := by ring

end
end BoseEinstein
