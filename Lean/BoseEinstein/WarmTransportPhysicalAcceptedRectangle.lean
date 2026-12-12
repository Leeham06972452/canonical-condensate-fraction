import BoseEinstein.WarmTransportAcceptedReadoutTV
import BoseEinstein.WarmTransportProfileRectangle

/-! The canonical warm rectangle with the comparison paid on the
measured joint accepted route law. -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set OAI.HardSphere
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

set_option maxHeartbeats 1600000 in
/-- The exact retained diagonal gives the warm terminal rectangle when the
local centered changes and actual accepted route readouts have a small
measured total cost. -/
theorem canonicalTerminalRectangle_ge_of_warmPhysicalAcceptedReadouts
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hZ : 0 < interactionPartitionFunction b v T)
    {q edgeError : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hRange : confinementRange v ≤ r) (hr : 0 ≤ r) (hEdge : 0 < edgeError)
    (hScale : edgeError ≤ q ^ (4 * (cap + 1))) (hSmall : 2 * (2 : ℝ) ^ (2 * cap) * q ≤ 1 / 3)
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    (hMean : ∀ x ∈ U, ∀ y ∈ V, supported edgeError x y ∧ supported edgeError y x)
    (home₁ home₂ : Set X) (hHome₁ : MeasurableSet home₁) (hHome₂ : MeasurableSet home₂)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    {E Route : Type*} [MeasurableSpace E] [MeasurableSpace Route]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (R : Kernel E Route) [IsMarkovKernel R] {A : Set (E × Route)} (hA : MeasurableSet A)
    (K₁ K₂ : Kernel E Rem) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    (J₁ J₂ : Kernel (E × Route) Rem) [IsMarkovKernel J₁] [IsMarkovKernel J₂]
    {a c C₁ C₂ : E → ℝ} (ha : Measurable a) (hc : Measurable c)
    (haI : Integrable a ν) (hcI : Integrable c ν)
    (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y) (hc₀ : ∀ᵐ y ∂ν, 0 ≤ c y)
    {e δ errA errC reject εF εG εT V₁ V₂ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e) (he : e ≤ 1)
    (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hErrA : (∫ y, |a y - e| ∂ν) ≤ errA) (hErrC : (∫ y, |c y - e| ∂ν) ≤ errC)
    (hReject : (∫ y, 1 - warmTransportRouteAcceptance R A y ∂ν) ≤ reject)
    (hC₁ : Measurable C₁) (hC₂ : Measurable C₂)
    (hC₁₀ : ∀ᵐ y ∂ν, 0 ≤ C₁ y) (hC₂₀ : ∀ᵐ y ∂ν, 0 ≤ C₂ y)
    (hInt₁ : Integrable (fun y ↦ commonDeletionWeight e δ (a y) (c y) * C₁ y) ν)
    (hInt₂ : Integrable (fun y ↦ commonDeletionWeight e δ (a y) (c y) * C₂ y) ν)
    (hMoment₁ : (∫ y, commonDeletionWeight e δ (a y) (c y) * C₁ y ∂ν) ≤ V₁)
    (hMoment₂ : (∫ y, commonDeletionWeight e δ (a y) (c y) * C₂ y ∂ν) ≤ V₂)
    (ε : E × Route → ℝ≥0∞) :
    let μ := uniformInsertedRoot b.side
    let ν₁ := ν.withDensity (fun y ↦ ENNReal.ofReal (a y))
    let ν₂ := ν.withDensity (fun y ↦ ENNReal.ofReal (c y))
    let _ : IsFiniteMeasure ν₁ := isFiniteMeasure_deletionIntensity ν haI ha₀
    let _ : IsFiniteMeasure ν₂ := isFiniteMeasure_deletionIntensity ν hcI hc₀
    let _ : IsFiniteMeasure (law α q home₁ U ρ) := isFiniteMeasure_warmTransportTerminalDeletionLaw_of_nonempty
      b T k v r reg clearance cap visitors hα hZ hq (hq₁.trans (by norm_num)) home₁ U hHome₁ hU₀ hρ
    let _ : IsFiniteMeasure (law α q home₂ V ρ) := isFiniteMeasure_warmTransportTerminalDeletionLaw_of_nonempty
      b T k v r reg clearance cap visitors hα hZ hq (hq₁.trans (by norm_num)) home₂ V hHome₂ hV₀ hρ
    let accept := warmTransportRouteAcceptance R A
    let joint := ((ν.withDensity (fun y ↦ ENNReal.ofReal (commonDeletionWeight e δ (a y) (c y))) ⊗ₘ R).restrict A)
    let T₁ := warmTransportAcceptedReadout R A J₁
    let T₂ := warmTransportAcceptedReadout R A J₂
    let _ := isMarkovKernel_warmTransportAcceptedReadout R A hA J₁
    let _ := isMarkovKernel_warmTransportAcceptedReadout R A hA J₂
    (∀ᵐ y ∂ν, ENNReal.ofReal (accept y) *
      ((K₁ y).toSignedMeasure - (T₁ y).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (Real.sqrt (C₁ y))) →
    (∀ᵐ y ∂ν, ENNReal.ofReal (accept y) *
      ((T₂ y).toSignedMeasure - (K₂ y).toSignedMeasure).totalVariation univ ≤
        ENNReal.ofReal (Real.sqrt (C₂ y))) →
    (∀ᵐ z ∂joint, ((J₁ z).toSignedMeasure - (J₂ z).toSignedMeasure).totalVariation univ ≤ ε z) →
    ENNReal.ofReal (Real.sqrt V₁) + (∫⁻ z, ε z ∂joint) + ENNReal.ofReal (Real.sqrt V₂) ≤ ENNReal.ofReal εT →
    (∀ᵐ p ∂κ α, ∀ x ∈ U, density q home₁ ρ (p, x) ≤ D * mean q home₁ U ρ p) →
    (∀ᵐ p ∂κ α, ∀ y ∈ V, density q home₂ ρ (p, y) ≤ D * mean q home₂ V ρ p) →
    ((law α q home₁ U ρ).toSignedMeasure - (K₁ ∘ₘ ν₁).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εF →
    ((law α q home₂ V ρ).toSignedMeasure - (K₂ ∘ₘ ν₂).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εG →
    ENNReal.ofReal (ρ * ((e - 2 * (errA + errC) - e * reject - εT / 2 - εF - εG) / D)) *
      (μ U * μ V) ≤ ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro μ ν₁ ν₂ hF₁ hF₂ hLaw₁ hLaw₂ accept joint T₁ T₂ hT₁ hT₂
    hErr₁ hErr₂ hRoute hTotal hProfile₁ hProfile₂ hApprox₁ hApprox₂
  have hProb : ∀ᵐ y ∂ν, accept y ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall (warmTransportRouteAcceptance_mem_Icc R A)
  have hAccept : Measurable accept := measurable_warmTransportRouteAcceptance R A hA
  have hTV :
      let acc := deletionCommonAcceptedEnvironment ν e δ a c accept
      let _ : IsFiniteMeasure acc := isFiniteMeasure_deletionCommonAcceptedEnvironment ν hδ₀ hδ ha₀ hc₀ hProb
      ((K₁ ∘ₘ acc).toSignedMeasure - (K₂ ∘ₘ acc).toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εT :=
    (warmTransportAcceptedReadout_totalVariation_le_of_centeredMoments ν R hA K₁ K₂ J₁ J₂
      hδ₀ hδ he ha hc ha₀ hc₀ hC₁ hC₂ hC₁₀ hC₂₀ hInt₁ hInt₂ hMoment₁ hMoment₂ ε hErr₁ hErr₂ hRoute).trans hTotal
  exact canonicalTerminalRectangle_ge_of_warmTerminalDeletionLaws b T k v r reg clearance cap visitors
    hα hα₁ hZ hq hq₁ hRange hr hEdge hScale hSmall hU hV hU₀ hV₀ hMean home₁ home₂ hHome₁ hHome₂
    hρ hD ν K₁ K₂ ha hc hAccept haI hcI ha₀ hc₀ hProb hδ₀ hδ hεF hεG hεT hErrA hErrC hReject hTV
    hProfile₁ hProfile₂ hApprox₁ hApprox₂

end
end BoseEinstein
