import BoseEinstein.RelativeEntropyFiniteReadout

/-!
# Comparing reference densities in measured relative entropy
-/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory Set
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem klDiv_bounded_likelihood (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) {C : ℝ} (hC : ∀ x, f x ≤ C)
    (hμ : μ = ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    klDiv μ ν ≠ ⊤ ∧ Integrable (fun x ↦ Real.log (f x)) μ ∧
      (klDiv μ ν).toReal = ∫ x, Real.log (f x) ∂μ := by
  have hAc : μ ≪ ν := hμ.symm ▸ withDensity_absolutelyContinuous ν _
  have hrn : (fun x ↦ (μ.rnDeriv ν x).toReal) =ᵐ[ν] f := by
    rw [hμ]
    filter_upwards [ν.rnDeriv_withDensity hf.ennreal_ofReal] with x hx
    rw [hx, ENNReal.toReal_ofReal (hf₀ x)]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).exists_bound_of_continuousOn continuous_klFun.continuousOn
  have hI : Integrable (fun x ↦ klFun (f x)) ν := Integrable.of_bound
    (measurable_klFun.comp hf).aestronglyMeasurable B (Eventually.of_forall (fun x ↦ hB (f x) ⟨hf₀ x, hC x⟩))
  have hLL := (integrable_klFun_rnDeriv_iff hAc).1
    (hI.congr (hrn.symm.mono (fun _ h ↦ congrArg klFun h)))
  have hEq : llr μ ν =ᵐ[μ] fun x ↦ Real.log (f x) := (hAc.ae_eq hrn).mono (fun _ h ↦ congrArg Real.log h)
  exact ⟨klDiv_ne_top hAc hLL, hLL.congr hEq,
    (toReal_klDiv_of_measure_eq hAc (by simp)).trans (integral_congr_ae hEq)⟩

private theorem withDensity_reference_ratio (γ : Measure Ω) {p q : Ω → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    {C : ℝ} (hC : ∀ x, p x ≤ C * q x) :
    γ.withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      (γ.withDensity (fun x ↦ ENNReal.ofReal (q x))).withDensity (fun x ↦ ENNReal.ofReal (p x / q x)) := by
  have hRatio : Measurable (fun x ↦ ENNReal.ofReal (p x / q x)) := (hp.div hq).ennreal_ofReal
  rw [← withDensity_mul _ hq.ennreal_ofReal hRatio]
  apply congrArg γ.withDensity
  funext x
  change ENNReal.ofReal (p x) = ENNReal.ofReal (q x) * ENNReal.ofReal (p x / q x)
  rw [← ENNReal.ofReal_mul (hq₀ x)]
  congr 1
  by_cases hx : q x = 0
  · have hh := hC x
    rw [hx, mul_zero] at hh
    rw [hx, zero_mul]
    exact le_antisymm hh (hp₀ x)
  · rw [mul_comm, div_mul_cancel₀ _ hx]

/-- When the full reference density dominates a positive multiple of a
compressed reference density, it costs at most the negative log of that
multiple to use the full reference. -/
theorem klDiv_le_of_reference_density_domination (γ : Measure Ω) {p q d : Ω → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hd : Measurable d)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x) (hd₀ : ∀ x, 0 ≤ d x)
    {C Z : ℝ} (hC₀ : 0 ≤ C) (hZ : 0 < Z) (hC : ∀ x, p x ≤ C * q x) (hDom : ∀ x, Z * q x ≤ d x)
    [IsProbabilityMeasure (γ.withDensity (fun x ↦ ENNReal.ofReal (p x)))]
    [IsProbabilityMeasure (γ.withDensity (fun x ↦ ENNReal.ofReal (q x)))]
    [IsProbabilityMeasure (γ.withDensity (fun x ↦ ENNReal.ofReal (d x)))] :
    klDiv (γ.withDensity (fun x ↦ ENNReal.ofReal (p x))) (γ.withDensity (fun x ↦ ENNReal.ofReal (d x))) ≤
      ENNReal.ofReal ((klDiv (γ.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (γ.withDensity (fun x ↦ ENNReal.ofReal (q x)))).toReal - Real.log Z) := by
  let μ := γ.withDensity (fun x ↦ ENNReal.ofReal (p x))
  let ν := γ.withDensity (fun x ↦ ENNReal.ofReal (q x))
  let ξ := γ.withDensity (fun x ↦ ENNReal.ofReal (d x))
  have hCd (x) : p x ≤ (C / Z) * d x := by
    have he : (C / Z) * (Z * q x) = C * q x := by
      rw [← mul_assoc, div_mul_cancel₀ _ hZ.ne']
    exact (hC x).trans (he ▸ mul_le_mul_of_nonneg_left (hDom x) (div_nonneg hC₀ hZ.le))
  have hRatio {B : ℝ} (hB : 0 ≤ B) {g : Ω → ℝ} (hg₀ : ∀ x, 0 ≤ g x)
      (hg : ∀ x, p x ≤ B * g x) (x) : p x / g x ≤ B := by
    by_cases hz : g x = 0
    · simpa only [hz, div_zero] using hB
    · exact (div_le_iff₀ (lt_of_le_of_ne (hg₀ x) (fun H ↦ hz H.symm))).2 (hg x)
  obtain ⟨_, hiq, hEq⟩ := klDiv_bounded_likelihood μ ν (hp.div hq) (fun x ↦ div_nonneg (hp₀ x) (hq₀ x))
    (hRatio hC₀ hq₀ hC) (withDensity_reference_ratio γ hp hq hp₀ hq₀ hC)
  obtain ⟨hf, hid, hEd⟩ := klDiv_bounded_likelihood μ ξ (hp.div hd) (fun x ↦ div_nonneg (hp₀ x) (hd₀ x))
    (hRatio (div_nonneg hC₀ hZ.le) hd₀ hCd) (withDensity_reference_ratio γ hp hd hp₀ hd₀ hCd)
  change klDiv μ ξ ≤ ENNReal.ofReal ((klDiv μ ν).toReal - Real.log Z)
  rw [← ENNReal.ofReal_toReal hf, hEq, hEd]
  apply ENNReal.ofReal_le_ofReal
  have hPos : ∀ᵐ x ∂μ, 0 < p x := (ae_withDensity_iff hp.ennreal_ofReal).2
    (Eventually.of_forall (fun x h ↦ ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)))
  have hpt : ∀ᵐ x ∂μ, Real.log (p x / d x) ≤ Real.log (p x / q x) - Real.log Z := by
    filter_upwards [hPos] with x hx
    have hqpos : 0 < q x := by
      by_contra! hh
      have hq0 := le_antisymm hh (hq₀ x)
      have ht := hC x
      rw [hq0, mul_zero] at ht
      exact hx.not_ge ht
    have hdp := (mul_pos hZ hqpos).trans_le (hDom x)
    rw [← Real.log_div (div_pos hx hqpos).ne' hZ.ne', div_div, mul_comm (q x)]
    exact Real.log_le_log (div_pos hx hdp) (div_le_div_of_nonneg_left hx.le (mul_pos hZ hqpos) (hDom x))
  have hI : Integrable (fun x ↦ Real.log (p x / q x) - Real.log Z) μ := hiq.sub (integrable_const _)
  have h := integral_mono_ae hid hI hpt
  have hiq' : Integrable (fun x ↦ Real.log (p x / q x)) μ := hiq
  rw [integral_sub hiq' (integrable_const _), integral_const, probReal_univ, one_smul] at h
  exact h

end
end BoseEinstein
