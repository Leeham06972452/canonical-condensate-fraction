import BoseEinstein.WarmTransportAcceptedMeasureRectangle
import BoseEinstein.WarmTransportProfileMeasure
import BoseEinstein.WarmTransportTaggedDeletionMeasurable

/-! The warm rectangle with the actual retained profile and deletion laws. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OAI.HardSphere
open scoped ENNReal

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "κ" => wholePeriodCanonicalRemainderReference b T k v
local notation "density" => warmTransportTerminalDensity b T k v r reg clearance cap visitors
local notation "mean" => warmTransportTerminalMean b T k v r reg clearance cap visitors
local notation "law" => warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors
local notation "supported" => WholePeriodCanonicalSupportedMean b T k v r reg clearance cap visitors

private theorem warmTransport_terminalVolume_ne_zero {U : Set X} (hU : uniformInsertedRoot b.side U ≠ 0) :
    (volume : Measure X) U ≠ 0 := by
  intro h
  apply hU
  rw [uniformInsertedRoot, Measure.smul_apply, smul_eq_mul, h, mul_zero]

theorem isFiniteMeasure_warmTransportTerminalDeletionLaw_of_nonempty {α q : ℝ} (hα : 0 < α)
    (hZ : 0 < interactionPartitionFunction b v T) (hq : 0 < q) (hq₁ : q ≤ 1)
    (home U : Set X) (hHome : MeasurableSet home) (hU : uniformInsertedRoot b.side U ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) : IsFiniteMeasure (law α q home U ρ) := by
  let μU := terminalEndpointMeasure (volume : Measure X) U
  let _ : IsProbabilityMeasure μU := isProbabilityMeasure_terminalEndpointMeasure volume
    (warmTransport_terminalVolume_ne_zero b hU)
  have hMeas := measurable_wholePeriodCanonicalTerminalProfile_joint b T k v r reg clearance cap visitors q home hHome
  obtain ⟨hI, hMean⟩ := warmTransportTerminalDensity_integrable b T k v r reg clearance cap visitors
    hq hq₁ hα hZ home hρ hMeas μU
  exact isFiniteMeasure_warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors hq hq₁
    α home U hρ hMeas hI hMean

set_option maxHeartbeats 1300000 in
/-- The whole-period terminal rectangle on the exact retained diagonal.
The supply and transport errors refer to finite measures on the common
physical remainder. -/
theorem canonicalTerminalRectangle_ge_of_warmTerminalDeletionLaws
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hZ : 0 < interactionPartitionFunction b v T)
    {q edgeError : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r) (hEdge : 0 < edgeError)
    (hScale : edgeError ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    (hMean : ∀ x ∈ U, ∀ y ∈ V, supported edgeError x y ∧ supported edgeError y x)
    (home₁ home₂ : Set X) (hHome₁ : MeasurableSet home₁) (hHome₂ : MeasurableSet home₂)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (K₁ K₂ : Kernel E Rem) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    {a c accept : E → ℝ} (ha : Measurable a) (hc : Measurable c) (hAccept : Measurable accept)
    (haI : Integrable a ν) (hcI : Integrable c ν)
    (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y) (hc₀ : ∀ᵐ y ∂ν, 0 ≤ c y)
    (hProb : ∀ᵐ y ∂ν, accept y ∈ Icc (0 : ℝ) 1)
    {e δ errA errC reject εF εG εT : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hErrA : (∫ y, |a y - e| ∂ν) ≤ errA) (hErrC : (∫ y, |c y - e| ∂ν) ≤ errC)
    (hReject : (∫ y, 1 - accept y ∂ν) ≤ reject)
    (hTV :
      let acc := deletionCommonAcceptedEnvironment ν e δ a c accept
      let _ : IsFiniteMeasure acc := isFiniteMeasure_deletionCommonAcceptedEnvironment ν hδ₀ hδ ha₀ hc₀ hProb
      ((K₁ ∘ₘ acc).toSignedMeasure - (K₂ ∘ₘ acc).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εT) :
    let μ := uniformInsertedRoot b.side
    let ν₁ := ν.withDensity (fun y ↦ ENNReal.ofReal (a y))
    let ν₂ := ν.withDensity (fun y ↦ ENNReal.ofReal (c y))
    let _ : IsFiniteMeasure ν₁ := isFiniteMeasure_deletionIntensity ν haI ha₀
    let _ : IsFiniteMeasure ν₂ := isFiniteMeasure_deletionIntensity ν hcI hc₀
    let _ : IsFiniteMeasure (law α q home₁ U ρ) := isFiniteMeasure_warmTransportTerminalDeletionLaw_of_nonempty
      b T k v r reg clearance cap visitors hα hZ hq (hq₁.trans (by norm_num)) home₁ U hHome₁ hU₀ hρ
    let _ : IsFiniteMeasure (law α q home₂ V ρ) := isFiniteMeasure_warmTransportTerminalDeletionLaw_of_nonempty
      b T k v r reg clearance cap visitors hα hZ hq (hq₁.trans (by norm_num)) home₂ V hHome₂ hV₀ hρ
    (∀ᵐ p ∂κ α, ∀ x ∈ U, density q home₁ ρ (p, x) ≤ D * mean q home₁ U ρ p) →
    (∀ᵐ p ∂κ α, ∀ y ∈ V, density q home₂ ρ (p, y) ≤ D * mean q home₂ V ρ p) →
    ((law α q home₁ U ρ).toSignedMeasure - (K₁ ∘ₘ ν₁).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εF →
    ((law α q home₂ V ρ).toSignedMeasure - (K₂ ∘ₘ ν₂).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εG →
    ENNReal.ofReal (ρ * ((e - 2 * (errA + errC) - e * reject - εT / 2 - εF - εG) / D)) *
      (μ U * μ V) ≤ ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro μ ν₁ ν₂ hFinite₁ hFinite₂ hFiniteLaw₁ hFiniteLaw₂ hProfile₁ hProfile₂ hApprox₁ hApprox₂
  have hqOne : q ≤ 1 := hq₁.trans (by norm_num)
  let _ : IsProbabilityMeasure (terminalEndpointMeasure (volume : Measure X) U) :=
    isProbabilityMeasure_terminalEndpointMeasure volume (warmTransport_terminalVolume_ne_zero b hU₀)
  let _ : IsProbabilityMeasure (terminalEndpointMeasure (volume : Measure X) V) :=
    isProbabilityMeasure_terminalEndpointMeasure volume (warmTransport_terminalVolume_ne_zero b hV₀)
  have hMeas₁ := measurable_wholePeriodCanonicalTerminalProfile_joint b T k v r reg clearance cap visitors q home₁ hHome₁
  have hMeas₂ := measurable_wholePeriodCanonicalTerminalProfile_joint b T k v r reg clearance cap visitors q home₂ hHome₂
  obtain ⟨hInt₁, hMean₁⟩ := warmTransportTerminalDensity_integrable b T k v r reg clearance cap visitors
    hq hqOne hα hZ home₁ hρ hMeas₁ (terminalEndpointMeasure volume U)
  obtain ⟨hInt₂, hMean₂⟩ := warmTransportTerminalDensity_integrable b T k v r reg clearance cap visitors
    hq hqOne hα hZ home₂ hρ hMeas₂ (terminalEndpointMeasure volume V)
  have hMarg (x y : X) (hxy : supported edgeError x y) :=
    wholePeriodCanonicalPositiveMarginals_of_supportedMean b T k v r reg clearance cap visitors
      x y hRange hr hEdge hq hq₁ hScale hSmall hxy
  refine canonicalTerminalRectangle_ge_of_warmAcceptedEnvironments_of_globalTV b T k v r reg clearance cap visitors
    hα hα₁ hZ q hU hV hU₀ hV₀ (fun x hx y hy ↦ ⟨hMarg x y (hMean x hx y hy).1, hMarg y x (hMean x hx y hy).2⟩)
    home₁ home₂ (hMeas₁.ennreal_toReal.div_const ρ) (hMeas₂.ennreal_toReal.div_const ρ)
    (warmTransportTerminalDensity_nonneg b T k v r reg clearance cap visitors q home₁ hρ.le)
    (warmTransportTerminalDensity_nonneg b T k v r reg clearance cap visitors q home₂ hρ.le) hρ hD
    (fun x _ p ↦ (ofReal_mul_warmTransportTerminalDensity b T k v r reg clearance cap visitors hq hqOne home₁ hρ
      (p, x)).le) (fun y _ p ↦ (ofReal_mul_warmTransportTerminalDensity b T k v r reg clearance cap visitors
      hq hqOne home₂ hρ (p, y)).le) ν K₁ K₂ ha hc hAccept haI hcI ha₀ hc₀ hProb hδ₀ hδ hεF hεG hεT
    hErrA hErrC hReject hTV hInt₁ hInt₂ hMean₁ hMean₂ hProfile₁ hProfile₂ ?_ ?_
  · rw [warmTransportTerminalDeletionLaw_toSignedMeasure b T k v r reg clearance cap visitors hq hqOne α
      home₁ U hρ hMeas₁ hInt₁ hMean₁] at hApprox₁
    exact hApprox₁
  · rw [warmTransportTerminalDeletionLaw_toSignedMeasure b T k v r reg clearance cap visitors hq hqOne α
      home₂ V hρ hMeas₂ hInt₂ hMean₂] at hApprox₂
    exact hApprox₂

end
end BoseEinstein
