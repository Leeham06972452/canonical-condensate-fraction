import BoseEinstein.CanonicalWholePeriodTerminalRectangle
import BoseEinstein.WarmTransportAcceptedMeasure

/-! The accepted law on the common whole-period remainder gives the terminal rectangle. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OAI.HardSphere
open scoped ENNReal

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "κ" => wholePeriodCanonicalRemainderReference b T k v
local notation "profile" => wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors
local notation "marginals" => WholePeriodCanonicalPositiveMarginals b v T k r reg clearance cap visitors

set_option maxHeartbeats 1000000 in
/-- The two common accepted endpoint laws come from the same environment
probability, with their masses charged only for observed intensity deviations
and rejected paths. The whole-period affinity uses the averaged deletion
errors and the common accepted transport error. -/
theorem canonicalTerminalRectangle_ge_of_warmAcceptedEnvironments_of_globalTV
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hZ : 0 < interactionPartitionFunction b v T) (q : ℝ)
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    (hMarginal : ∀ x ∈ U, ∀ y ∈ V, marginals q x y ∧ marginals q y x)
    (home₁ home₂ : Set X) {f g : Rem × X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ p, 0 ≤ f p) (hg₀ : ∀ p, 0 ≤ g p)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hfLe : ∀ x ∈ U, ∀ p, ENNReal.ofReal (ρ * f (p, x)) ≤ profile q home₁ x p)
    (hgLe : ∀ y ∈ V, ∀ p, ENNReal.ofReal (ρ * g (p, y)) ≤ profile q home₂ y p)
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
    let μU := terminalEndpointMeasure volume U
    let μV := terminalEndpointMeasure volume V
    let fMass := fun p ↦ ∫ x, f (p, x) ∂μU
    let gMass := fun p ↦ ∫ y, g (p, y) ∂μV
    let ν₁ := ν.withDensity (fun y ↦ ENNReal.ofReal (a y))
    let ν₂ := ν.withDensity (fun y ↦ ENNReal.ofReal (c y))
    let _ : IsFiniteMeasure ν₁ := isFiniteMeasure_deletionIntensity ν haI ha₀
    let _ : IsFiniteMeasure ν₂ := isFiniteMeasure_deletionIntensity ν hcI hc₀
    (∀ p, Integrable (fun x ↦ f (p, x)) μU) →
    (∀ p, Integrable (fun y ↦ g (p, y)) μV) →
    Integrable fMass (κ α) → Integrable gMass (κ α) →
    (∀ᵐ p ∂κ α, ∀ x ∈ U, f (p, x) ≤ D * fMass p) →
    (∀ᵐ p ∂κ α, ∀ y ∈ V, g (p, y) ≤ D * gMass p) →
    SignedMeasure.totalVariation ((κ α).withDensityᵥ fMass - (K₁ ∘ₘ ν₁).toSignedMeasure) univ ≤ ENNReal.ofReal εF →
    SignedMeasure.totalVariation ((κ α).withDensityᵥ gMass - (K₂ ∘ₘ ν₂).toSignedMeasure) univ ≤ ENNReal.ofReal εG →
    ENNReal.ofReal (ρ * ((e - 2 * (errA + errC) - e * reject - εT / 2 - εF - εG) / D)) *
      (μ U * μ V) ≤ ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro μ μU μV fMass gMass ν₁ ν₂ hFinite₁ hFinite₂ hIntF hIntG hMassIntF hMassIntG
    hProfileF hProfileG hApproxF hApproxG
  let acc := deletionCommonAcceptedEnvironment ν e δ a c accept
  let _ : IsFiniteMeasure acc := isFiniteMeasure_deletionCommonAcceptedEnvironment ν hδ₀ hδ ha₀ hc₀ hProb
  have hMass := deletionCommonAcceptedLaw_mass ν K₁ K₂ hδ₀ hδ ha hc haI hcI hAccept ha₀ hc₀
    hProb hErrA hErrC hReject
  have hMassG : e - 2 * (errA + errC) - e * reject ≤ (K₂ ∘ₘ acc).real univ :=
    hMass.2.2.2.trans_eq (congrArg ENNReal.toReal hMass.2.2.1)
  exact canonicalTerminalRectangle_ge_of_wholePeriodRemainderTransport_of_marginals b T k v r reg clearance
    cap visitors hα hα₁ hZ q hU hV hU₀ hV₀ hMarginal home₁ home₂ hf hg hf₀ hg₀ hρ hD hfLe hgLe
    (K₁ ∘ₘ ν₁) (K₂ ∘ₘ ν₂) (K₁ ∘ₘ acc) (K₂ ∘ₘ acc) hMass.1 hMass.2.1 hεF hεG hεT
    hMass.2.2.2 hMassG hIntF hIntG hMassIntF hMassIntG hProfileF hProfileG hApproxF hApproxG hTV

set_option maxHeartbeats 1000000 in
/-- The conditional transport comparisons bound the total variation of
the two accepted laws after averaging over the measured environments. -/
theorem canonicalTerminalRectangle_ge_of_warmAcceptedEnvironments
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hZ : 0 < interactionPartitionFunction b v T) (q : ℝ)
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    (hMarginal : ∀ x ∈ U, ∀ y ∈ V, marginals q x y ∧ marginals q y x)
    (home₁ home₂ : Set X) {f g : Rem × X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ p, 0 ≤ f p) (hg₀ : ∀ p, 0 ≤ g p)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hfLe : ∀ x ∈ U, ∀ p, ENNReal.ofReal (ρ * f (p, x)) ≤ profile q home₁ x p)
    (hgLe : ∀ y ∈ V, ∀ p, ENNReal.ofReal (ρ * g (p, y)) ≤ profile q home₂ y p)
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
    (ε : E → ℝ≥0∞) (hError : ENNReal.ofReal e * (∫⁻ y, ε y ∂ν) ≤ ENNReal.ofReal εT)
    (hTV : ∀ᵐ y ∂ν, 0 < commonDeletionWeight e δ (a y) (c y) * accept y →
      ((K₁ y).toSignedMeasure - (K₂ y).toSignedMeasure).totalVariation univ ≤ ε y) :
    let μ := uniformInsertedRoot b.side
    let μU := terminalEndpointMeasure volume U
    let μV := terminalEndpointMeasure volume V
    let fMass := fun p ↦ ∫ x, f (p, x) ∂μU
    let gMass := fun p ↦ ∫ y, g (p, y) ∂μV
    let ν₁ := ν.withDensity (fun y ↦ ENNReal.ofReal (a y))
    let ν₂ := ν.withDensity (fun y ↦ ENNReal.ofReal (c y))
    let _ : IsFiniteMeasure ν₁ := isFiniteMeasure_deletionIntensity ν haI ha₀
    let _ : IsFiniteMeasure ν₂ := isFiniteMeasure_deletionIntensity ν hcI hc₀
    (∀ p, Integrable (fun x ↦ f (p, x)) μU) →
    (∀ p, Integrable (fun y ↦ g (p, y)) μV) →
    Integrable fMass (κ α) → Integrable gMass (κ α) →
    (∀ᵐ p ∂κ α, ∀ x ∈ U, f (p, x) ≤ D * fMass p) →
    (∀ᵐ p ∂κ α, ∀ y ∈ V, g (p, y) ≤ D * gMass p) →
    SignedMeasure.totalVariation ((κ α).withDensityᵥ fMass - (K₁ ∘ₘ ν₁).toSignedMeasure) univ ≤ ENNReal.ofReal εF →
    SignedMeasure.totalVariation ((κ α).withDensityᵥ gMass - (K₂ ∘ₘ ν₂).toSignedMeasure) univ ≤ ENNReal.ofReal εG →
    ENNReal.ofReal (ρ * ((e - 2 * (errA + errC) - e * reject - εT / 2 - εF - εG) / D)) *
      (μ U * μ V) ≤ ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  have hTVacc :=
    (deletionCommonAcceptedLaw_totalVariation_le ν K₁ K₂ hδ₀ hδ ha hc hAccept ha₀ hc₀ hProb ε hTV).trans hError
  exact canonicalTerminalRectangle_ge_of_warmAcceptedEnvironments_of_globalTV b T k v r reg clearance
    cap visitors hα hα₁ hZ q hU hV hU₀ hV₀ hMarginal home₁ home₂ hf hg hf₀ hg₀ hρ hD hfLe hgLe
    ν K₁ K₂ ha hc hAccept haI hcI ha₀ hc₀ hProb hδ₀ hδ hεF hεG hεT hErrA hErrC hReject hTVacc

end
end BoseEinstein
