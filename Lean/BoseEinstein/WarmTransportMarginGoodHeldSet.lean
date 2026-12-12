import BoseEinstein.WarmTransportIntegratedMargin
import BoseEinstein.WarmTransportIntensityKernel

/-! # Restricting the warm comparison to good held records -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

variable {E D Y : Type*} [MeasurableSpace E] [MeasurableSpace D] [MeasurableSpace Y]

/-- A test of held coordinates alone leaves the original route weights
unchanged on the passing records. -/
theorem warmTransportRouteAcceptance_inter_held (R : Kernel E D) (A : Set (E × D))
    (G : Set E) (x : E) :
    warmTransportRouteAcceptance R (A ∩ Prod.fst ⁻¹' G) x =
      G.indicator (warmTransportRouteAcceptance R A) x := by
  by_cases hx : x ∈ G
  · have h : Prod.mk x ⁻¹' (A ∩ Prod.fst ⁻¹' G) = Prod.mk x ⁻¹' A := by
      ext d
      change (x, d) ∈ A ∧ x ∈ G ↔ (x, d) ∈ A
      simp [hx]
    rw [indicator_of_mem hx]
    exact congrArg ((R x).real) h
  · have h : Prod.mk x ⁻¹' (A ∩ Prod.fst ⁻¹' G) = ∅ := by
      ext d
      change (x, d) ∈ A ∧ x ∈ G ↔ d ∈ (∅ : Set D)
      simp [hx]
    rw [indicator_of_notMem hx, warmTransportRouteAcceptance, h, measureReal_empty]

private theorem integrable_warmTransportRouteAcceptance (ν : Measure E) [IsFiniteMeasure ν]
    (R : Kernel E D) [IsMarkovKernel R] {A : Set (E × D)} (hA : MeasurableSet A) :
    Integrable (warmTransportRouteAcceptance R A) ν := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_warmTransportRouteAcceptance R A hA).aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ by
    have hx := warmTransportRouteAcceptance_mem_Icc R A x
    simpa only [Real.norm_of_nonneg hx.1] using hx.2

/-- Removing bad held records adds at most their original probability to
the average rejection of the actual sampler. -/
theorem integral_warmTransportRouteRejection_inter_held_le
    (ν : Measure E) [IsFiniteMeasure ν] (R : Kernel E D) [IsMarkovKernel R]
    {A : Set (E × D)} (hA : MeasurableSet A) {G : Set E} (hG : MeasurableSet G) :
    (∫ x, 1 - warmTransportRouteAcceptance R (A ∩ Prod.fst ⁻¹' G) x ∂ν) ≤
      (∫ x, 1 - warmTransportRouteAcceptance R A x ∂ν) + ν.real Gᶜ := by
  let oneBad := Gᶜ.indicator fun _ : E ↦ (1 : ℝ)
  have hBad : Integrable oneBad ν := (integrable_const _).indicator hG.compl
  have hAccept := integrable_warmTransportRouteAcceptance ν R hA
  have hAccepted := integrable_warmTransportRouteAcceptance ν R (hA.inter (measurable_fst hG))
  calc
    _ ≤ ∫ x, 1 - warmTransportRouteAcceptance R A x + oneBad x ∂ν := by
      apply integral_mono ((integrable_const _).sub hAccepted) (((integrable_const _).sub hAccept).add hBad)
      intro x
      change 1 - warmTransportRouteAcceptance R (A ∩ Prod.fst ⁻¹' G) x ≤
        1 - warmTransportRouteAcceptance R A x + oneBad x
      rw [warmTransportRouteAcceptance_inter_held]
      by_cases hx : x ∈ G
      · simp [oneBad, hx]
      · simp only [indicator_of_notMem hx, sub_zero, oneBad,
          indicator_of_mem (mem_compl hx)]
        linarith [(warmTransportRouteAcceptance_mem_Icc R A x).2]
    _ = _ := by
      rw [integral_add (f := fun x ↦ 1 - warmTransportRouteAcceptance R A x)
        ((integrable_const _).sub hAccept) hBad]
      dsimp only [oneBad]
      rw [integral_indicator hG.compl, integral_const, smul_eq_mul, mul_one]
      rw [measureReal_def, Measure.restrict_apply_univ, measureReal_def]

/-- Integrate a local margin for the exact finite deletion kernel against
the full held law. The exceptional cost uses the original held probability
and intensity deviations, and the resampled endpoint keeps its original
intensity after the integration. -/
theorem warmTransportMargin_comp_totalVariation_le
    (ν : Measure E) [IsProbabilityMeasure ν]
    (R : Kernel E D) [IsMarkovKernel R] {A : Set (E × D)} (hA : MeasurableSet A)
    {G : Set E} (hG : MeasurableSet G)
    (K : Kernel E Y) [IsFiniteKernel K] (L : Kernel E Y) [IsMarkovKernel L]
    {c : E → ℝ} (hc : Measurable c) (hc₀ : ∀ x, 0 ≤ c x)
    {bound : ℝ} (hcBound : ∀ x, c x ≤ bound)
    {e errK errL reject bad clear route : ℝ} (he : 0 ≤ e) (hClear : 0 ≤ clear) (hRoute : 0 ≤ route)
    (hKI : Integrable (fun x ↦ (K x).real univ) ν) (hcI : Integrable c ν)
    (hErrK : (∫ x, |(K x).real univ - e| ∂ν) ≤ errK)
    (hErrL : (∫ x, |c x - e| ∂ν) ≤ errL)
    (hReject : (∫ x, 1 - warmTransportRouteAcceptance R A x ∂ν) ≤ reject)
    (hBad : ν.real Gᶜ ≤ bad)
    (hBinary : ∀ᵐ x ∂ν, warmTransportRouteAcceptance R A x = 0 ∨ warmTransportRouteAcceptance R A x = 1)
    (hPoint : ∀ᵐ x ∂ν, x ∈ G → warmTransportRouteAcceptance R A x = 1 →
      let _ : IsFiniteKernel (warmTransportIntensityKernel L hc) :=
        isFiniteKernel_warmTransportIntensityKernel L hc hcBound
      ((K x).toSignedMeasure - (warmTransportIntensityKernel L hc x).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (clear + route * c x)) :
    let μ := ν.withDensity fun x ↦ ENNReal.ofReal (c x)
    let _ : IsFiniteMeasure μ := isFiniteMeasure_deletionIntensity ν hcI (Eventually.of_forall hc₀)
    ((K ∘ₘ ν).toSignedMeasure - (L ∘ₘ μ).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (clear + route * (e + errL) + errK + errL + 2 * e * (reject + bad)) := by
  intro μ hμ
  let Lc := warmTransportIntensityKernel L hc
  let _ : IsFiniteKernel Lc := isFiniteKernel_warmTransportIntensityKernel L hc hcBound
  have hReal : (fun x ↦ (Lc x).real univ) = c := funext fun x ↦
    warmTransportIntensityKernel_real_univ L hc x (hc₀ x)
  let B := A ∩ Prod.fst ⁻¹' G
  have hB : MeasurableSet B := hA.inter (measurable_fst hG)
  have hRejectB : (∫ x, 1 - warmTransportRouteAcceptance R B x ∂ν) ≤ reject + bad :=
    (integral_warmTransportRouteRejection_inter_held_le ν R hA hG).trans (add_le_add hReject hBad)
  have hBinaryB : ∀ᵐ x ∂ν, warmTransportRouteAcceptance R B x = 0 ∨ warmTransportRouteAcceptance R B x = 1 := by
    filter_upwards [hBinary] with x hx
    rw [warmTransportRouteAcceptance_inter_held]
    by_cases hg : x ∈ G
    · rwa [indicator_of_mem hg]
    · exact Or.inl (indicator_of_notMem hg _)
  have hLocal : ∀ᵐ x ∂ν, warmTransportRouteAcceptance R B x = 1 →
      ((K x).toSignedMeasure - (Lc x).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (clear + route * (Lc x).real univ) := by
    filter_upwards [hPoint] with x hx hw
    rw [warmTransportRouteAcceptance_inter_held] at hw
    by_cases hg : x ∈ G
    · rw [indicator_of_mem hg] at hw
      rw [show (Lc x).real univ = c x from congrFun hReal x]
      exact hx hg hw
    · simp [indicator_of_notMem hg] at hw
  have hTV := warmTransportIntegratedMargin_totalVariation_le ν R hB K Lc he hClear hRoute
    hKI (hReal ▸ hcI) (errK := errK) (errL := errL) (reject := reject + bad) hErrK
    (by simpa only [congrFun hReal] using hErrL) hRejectB hBinaryB hLocal
  have hSigned : (Lc ∘ₘ ν).toSignedMeasure = (L ∘ₘ μ).toSignedMeasure := by
    ext U hU
    rw [Measure.toSignedMeasure_apply_measurable hU, Measure.toSignedMeasure_apply_measurable hU]
    exact congrArg (fun η : Measure Y ↦ η.real U) (warmTransportIntensityKernel_comp ν L hc)
  rwa [hSigned] at hTV

end
end BoseEinstein
