import BoseEinstein.WarmTransportAcceptedTerminalVariation
import BoseEinstein.WarmTransportRetainedPhysicalKernel

/-! Integrating the held margin with the observed intensity and rejection costs. -/

namespace BoseEinstein

open Filter GoodSiteRouting MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

open private integral_intensity_le_target_add_error
  from BoseEinstein.WarmTransportAcceptedTerminalVariation

noncomputable section

variable {E Y D : Type*} [MeasurableSpace E] [MeasurableSpace Y] [MeasurableSpace D]

private theorem warmTransportFiniteLaw_difference_le (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (P.toSignedMeasure - Q.toSignedMeasure).totalVariation univ ≤ P univ + Q univ := by
  rw [SignedMeasure.totalVariation_eq_variation, sub_eq_add_neg]
  refine (VectorMeasure.variation_add_le univ).trans_eq ?_
  rw [Measure.add_apply]
  simp only [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_neg]
  rw [SignedMeasure.totalVariation_eq_variation P.toSignedMeasure,
    SignedMeasure.totalVariation_eq_variation Q.toSignedMeasure,
    Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure]

set_option maxHeartbeats 1400000 in
/-- On accepted fibres, integrate the exact Gibbs versus resampling
margin. On rejected fibres, the original and resampled masses are
charged using their measured intensity errors and the actual sampler
rejection probability. The kernels include the physical normalization
of those intensities. -/
theorem warmTransportIntegratedMargin_totalVariation_le
    (ν : Measure E) [IsProbabilityMeasure ν]
    (R : Kernel E D) [IsMarkovKernel R] {A : Set (E × D)} (hA : MeasurableSet A)
    (K L : Kernel E Y) [IsFiniteKernel K] [IsFiniteKernel L]
    {e errK errL reject clear route : ℝ} (he : 0 ≤ e) (hc : 0 ≤ clear) (hr : 0 ≤ route) :
    let accept := warmTransportRouteAcceptance R A
    let a := fun x ↦ (K x).real univ
    let c := fun x ↦ (L x).real univ
    Integrable a ν → Integrable c ν →
    (∫ x, |a x - e| ∂ν) ≤ errK →
    (∫ x, |c x - e| ∂ν) ≤ errL →
    (∫ x, 1 - accept x ∂ν) ≤ reject →
    (∀ᵐ x ∂ν, accept x = 0 ∨ accept x = 1) →
    (∀ᵐ x ∂ν, accept x = 1 →
      ((K x).toSignedMeasure - (L x).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (clear + route * c x)) →
    ((K ∘ₘ ν).toSignedMeasure - (L ∘ₘ ν).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (clear + route * (e + errL) + errK + errL + 2 * e * reject) := by
  intro accept a c haI hcI hErrK hErrL hReject hBinary hGood
  let bound (x : E) := clear + route * c x + |a x - e| + |c x - e| + (2 * e) * (1 - accept x)
  have hAccept : Measurable accept := measurable_warmTransportRouteAcceptance R A hA
  have hAcceptI : Integrable accept ν :=
    (integrable_const (1 : ℝ)).mono' hAccept.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        have h := warmTransportRouteAcceptance_mem_Icc R A x
        change ‖warmTransportRouteAcceptance R A x‖ ≤ 1
        simpa only [Real.norm_of_nonneg h.1] using h.2)
  have hObsK : Integrable (fun x ↦ |a x - e|) ν := (haI.sub (integrable_const e)).abs
  have hObsL : Integrable (fun x ↦ |c x - e|) ν := (hcI.sub (integrable_const e)).abs
  have hRejectI : Integrable (fun x ↦ 1 - accept x) ν := (integrable_const (1 : ℝ)).sub hAcceptI
  have hRouteI : Integrable (fun x ↦ route * c x) ν := hcI.const_mul route
  have hConstI : Integrable (fun _ : E ↦ clear) ν := integrable_const _
  have hI : Integrable bound ν :=
    (((hConstI.add hRouteI).add hObsK).add hObsL).add (hRejectI.const_mul (2 * e))
  have hNonneg (x : E) : 0 ≤ bound x := by
    have hx := (warmTransportRouteAcceptance_mem_Icc R A x).2
    have hc₀ : 0 ≤ c x := measureReal_nonneg
    dsimp only [bound]
    positivity
  have hPoint : ∀ᵐ x ∂ν, ((K x).toSignedMeasure - (L x).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (bound x) := by
    filter_upwards [hBinary, hGood] with x hx hGood
    have hc₀ : 0 ≤ c x := measureReal_nonneg
    rcases hx with hNo | hYes
    · refine (warmTransportFiniteLaw_difference_le (K x) (L x)).trans ?_
      have hOfReal : (K x) univ + (L x) univ = ENNReal.ofReal (a x + c x) := by
        rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
        simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hOfReal]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [bound]
      rw [hNo, sub_zero, mul_one]
      linarith only [le_abs_self (a x - e), le_abs_self (c x - e), hc, mul_nonneg hr hc₀]
    · refine (hGood hYes).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [bound]
      rw [hYes, sub_self, mul_zero, add_zero]
      linarith only [abs_nonneg (a x - e), abs_nonneg (c x - e)]
  have hTV := deletionKernelMixture_totalVariation_le_lintegral ν K L
    (fun x ↦ ENNReal.ofReal (bound x)) hPoint
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hNonneg)] at hTV
  refine hTV.trans (ENNReal.ofReal_le_ofReal ?_)
  have hMean := integral_intensity_le_target_add_error ν hcI hErrL
  dsimp only [bound]
  rw [integral_add (f := fun x ↦ clear + route * c x + |a x - e| + |c x - e|)
    (((hConstI.add hRouteI).add hObsK).add hObsL) (hRejectI.const_mul (2 * e)),
    integral_add (f := fun x ↦ clear + route * c x + |a x - e|) ((hConstI.add hRouteI).add hObsK) hObsL,
    integral_add (f := fun x ↦ clear + route * c x) (hConstI.add hRouteI) hObsK,
    integral_add hConstI hRouteI, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul]
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hMean hr)) hErrK) hErrL)
      (mul_le_mul_of_nonneg_left hReject (by positivity))

/-- The integrated bound uses the rejection integral of the actual
compact warm route sampler on the selected physical environment. -/
theorem warmTransportPhysicalIntegratedMargin_totalVariation_le
    (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
    (r reg clearance : ℝ) (cap visitors quota : ℕ) (α : Icc (0 : ℝ) 1) (q : ℝ)
    {base depth : ℕ} (hb : 4 ≤ base) (x y : ℕ → Child base)
    (K L : Kernel (WarmTransportClosedEnvironment b T k) Y) [IsFiniteKernel K] [IsFiniteKernel L]
    {e errK errL reject clear route : ℝ} (he : 0 ≤ e) (hc : 0 ≤ clear) (hr : 0 ≤ route) :
    let ν := warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q
    let sampler := warmTransportRetainedPhysicalKernel b T k r quota (depth := depth) hb x y
    let A := Prod.snd ⁻¹' {WarmRouteOutput.rejected}ᶜ
    let accept := warmTransportRouteAcceptance sampler A
    let a := fun x ↦ (K x).real univ
    let c := fun x ↦ (L x).real univ
    (hν : IsProbabilityMeasure ν) →
    let _ : IsProbabilityMeasure ν := hν
    Integrable a ν → Integrable c ν →
    (∫ x, |a x - e| ∂ν) ≤ errK →
    (∫ x, |c x - e| ∂ν) ≤ errL →
    (∫ x, 1 - accept x ∂ν) ≤ reject →
    (∀ᵐ x ∂ν, accept x = 1 →
      ((K x).toSignedMeasure - (L x).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (clear + route * c x)) →
    ((K ∘ₘ ν).toSignedMeasure - (L ∘ₘ ν).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (clear + route * (e + errL) + errK + errL + 2 * e * reject) := by
  intro ν sampler A accept a c hν hProb haI hcI hErrK hErrL hReject hGood
  let leaf := @warmTransportRetainedPhysicalLeaf b T k r quota base depth
  have hLeaf : ∀ l (u : Child (base ^ l)), MeasurableSet {z | leaf z l u} :=
    fun _ u ↦ measurableSet_warmTransportRetainedPhysicalLeaf b T k r quota u
  have hA : MeasurableSet A := measurable_snd (measurableSet_singleton _).compl
  have hBinary (z : WarmTransportClosedEnvironment b T k) : accept z = 0 ∨ accept z = 1 := by
    have h := warmPhysicalRouteKernel_acceptance (depth := depth) hb x y leaf (hLeaf depth) z
    let S := {z | Accepted depth (recursivelyGood depth (leaf z))
      (routeObstacle (recursivelyGood depth (leaf z))) x y}
    change accept z = S.indicator (fun _ ↦ (1 : ℝ)) z at h
    by_cases hS : z ∈ S
    · exact Or.inr (h.trans (indicator_of_mem hS _))
    · exact Or.inl (h.trans (indicator_of_notMem hS _))
  let _ : IsMarkovKernel sampler := isMarkovKernel_warmPhysicalRouteKernel
    (depth := depth) hb x y leaf (hLeaf depth)
  exact warmTransportIntegratedMargin_totalVariation_le ν sampler hA K L he hc hr haI hcI
    hErrK hErrL hReject (Eventually.of_forall hBinary) hGood

end
end BoseEinstein
