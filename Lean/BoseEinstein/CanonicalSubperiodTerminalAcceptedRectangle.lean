import BoseEinstein.CanonicalSubperiodTerminalDeletedLaw
import BoseEinstein.CanonicalSubperiodTerminalIntegrability
import BoseEinstein.DeletionTransportCommonAcceptedLaw

/-! # Assembling the physical terminal rectangle from accepted environments -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext
open OAI.HardSphere
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "κ" => canonicalSubperiodRemainderReference b l hr v T
local notation "retained" => canonicalSubperiodTerminalRetainedDensity v l hr radius regularity
  clearance anchorCap visitorCap baseline fill

private theorem isFiniteMeasure_endpointIntensity_comp {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {a : E → ℝ} (ha : Integrable a ν) (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y)
    (K : Kernel E Ω) [IsMarkovKernel K] :
    IsFiniteMeasure (K ∘ₘ ν.withDensity (fun y ↦ ENNReal.ofReal (a y))) := by
  let _ := isFiniteMeasure_deletionIntensity ν ha ha₀
  infer_instance

set_option maxHeartbeats 1400000 in
/-- A comparison on the accepted environments gives a rectangle estimate
for the actual retained diagonal assignment profiles. The two accepted
laws, their submeasure property, and their common mass are derived from
the endpoint intensities and the measured acceptance probability. -/
theorem canonicalTerminalRectangle_ge_of_subperiodAcceptedEnvironments
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    (hMarginal : ∀ x ∈ U, ∀ y ∈ V, ∀ (i : Fin b.particles) (F : Finset (Fin b.particles))
      (hF : i ∉ F) (a c : Equiv.Perm (Fin b.particles)) (t t' : X), (t = x ∧ t' = y ∨ t = y ∧ t' = x) →
      SubperiodSplitPositiveBranchProjects b i v l hr a c F hF radius regularity clearance
        anchorCap visitorCap baseline fill q t t')
    (keepU keepV : SubperiodTerminalRetention b)
    (hKeepU : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keepU t p})
    (hKeepV : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keepV t p})
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (K₁ K₂ : Kernel E Ω) [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    {a c accept : E → ℝ} (ha : Measurable a) (hc : Measurable c) (hAccept : Measurable accept)
    (haI : Integrable a ν) (hcI : Integrable c ν)
    (ha₀ : ∀ᵐ y ∂ν, 0 ≤ a y) (hc₀ : ∀ᵐ y ∂ν, 0 ≤ c y)
    (hProb : ∀ᵐ y ∂ν, accept y ∈ Icc (0 : ℝ) 1)
    {e δ errA errC reject εU εV εT : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ e)
    (hεU : 0 ≤ εU) (hεV : 0 ≤ εV) (hεT : 0 ≤ εT)
    (hErrA : (∫ y, |a y - e| ∂ν) ≤ errA) (hErrC : (∫ y, |c y - e| ∂ν) ≤ errC)
    (hReject : (∫ y, 1 - accept y ∂ν) ≤ reject)
    (ε : E → ℝ≥0∞) (hError : ENNReal.ofReal e * (∫⁻ y, ε y ∂ν) ≤ ENNReal.ofReal εT)
    (hTV : ∀ᵐ y ∂ν, 0 < commonDeletionWeight e δ (a y) (c y) * accept y →
      ((K₁ y).toSignedMeasure - (K₂ y).toSignedMeasure).totalVariation univ ≤ ε y) :
    let μ := uniformInsertedRoot b.side
    let μU := terminalEndpointMeasure volume U
    let μV := terminalEndpointMeasure volume V
    let mU := fun p ↦ ∫ x, retained keepU q p x ∂μU
    let mV := fun p ↦ ∫ x, retained keepV q p x ∂μV
    let P := K₁ ∘ₘ ν.withDensity (fun y ↦ ENNReal.ofReal (a y))
    let Q := K₂ ∘ₘ ν.withDensity (fun y ↦ ENNReal.ofReal (c y))
    let _ := isFiniteMeasure_endpointIntensity_comp b haI ha₀ K₁
    let _ := isFiniteMeasure_endpointIntensity_comp b hcI hc₀ K₂
    (∀ᵐ p ∂κ, ∀ x ∈ U, retained keepU q p x ≤ D * mU p) →
    (∀ᵐ p ∂κ, ∀ y ∈ V, retained keepV q p y ≤ D * mV p) →
    SignedMeasure.totalVariation (Measure.withDensityᵥ κ (fun p ↦ mU p / ρ) - P.toSignedMeasure) univ ≤ ENNReal.ofReal εU →
    SignedMeasure.totalVariation (Measure.withDensityᵥ κ (fun p ↦ mV p / ρ) - Q.toSignedMeasure) univ ≤ ENNReal.ofReal εV →
    ENNReal.ofReal (ρ * ((e - 2 * (errA + errC) - e * reject - εT / 2 - εU - εV) / D)) *
      (μ U * μ V) ≤ ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro μ μU μV mU mV P Q hFiniteP hFiniteQ hProfileU hProfileV hApproxU hApproxV
  have hEndpointVolume (S : Set X) (hS : uniformInsertedRoot b.side S ≠ 0) : (volume : Measure X) S ≠ 0 := by
    intro h
    apply hS
    rw [uniformInsertedRoot, Measure.smul_apply, smul_eq_mul, h, mul_zero]
  obtain ⟨hIntU, hmU⟩ := canonicalSubperiodTerminalRetainedDensity_integrable b v l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl T hZ hq hq₁ keepU hKeepU U (hEndpointVolume U hU₀)
  obtain ⟨hIntV, hmV⟩ := canonicalSubperiodTerminalRetainedDensity_integrable b v l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl T hZ hq hq₁ keepV hKeepV V (hEndpointVolume V hV₀)
  let acc := deletionCommonAcceptedEnvironment ν e δ a c accept
  let _ := isFiniteMeasure_deletionCommonAcceptedEnvironment ν hδ₀ hδ ha₀ hc₀ hProb
  let Pacc := K₁ ∘ₘ acc
  let Qacc := K₂ ∘ₘ acc
  have hMass := deletionCommonAcceptedLaw_mass ν K₁ K₂ hδ₀ hδ ha hc haI hcI hAccept ha₀ hc₀
    hProb hErrA hErrC hReject
  have hSameMass : Pacc.real univ = Qacc.real univ := congrArg ENNReal.toReal hMass.2.2.1
  have hQMass : e - 2 * (errA + errC) - e * reject ≤ Qacc.real univ :=
    hMass.2.2.2.trans_eq hSameMass
  have hTVacc : (Pacc.toSignedMeasure - Qacc.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εT :=
    (deletionCommonAcceptedLaw_totalVariation_le ν K₁ K₂ hδ₀ hδ ha hc hAccept ha₀ hc₀ hProb ε hTV).trans hError
  let F (p : Ω × X) := retained keepU q p.1 p.2 / ρ
  let G (p : Ω × X) := retained keepV q p.1 p.2 / ρ
  have hF : Measurable F := (measurable_canonicalSubperiodTerminalRetainedDensity v l hr radius regularity
    clearance anchorCap visitorCap baseline fill keepU hKeepU q).div_const _
  have hG : Measurable G := (measurable_canonicalSubperiodTerminalRetainedDensity v l hr radius regularity
    clearance anchorCap visitorCap baseline fill keepV hKeepV q).div_const _
  have hNonneg (keep : SubperiodTerminalRetention b) (p : Ω × X) :
      0 ≤ retained keep q p.1 p.2 / ρ := div_nonneg
    (canonicalSubperiodTerminalRetainedDensity_nonneg v l hr radius regularity clearance anchorCap visitorCap
      baseline fill keep q p.1 p.2) hρ.le
  have hDom (keep : SubperiodTerminalRetention b) (p : Ω) (x : X) :
      ENNReal.ofReal (ρ * (retained keep q p x / ρ)) ≤
        canonicalSubperiodGroupedDensity b l hr v radius regularity clearance anchorCap visitorCap
          baseline fill q x x p := by
    rw [mul_comm ρ, div_mul_cancel₀ _ hρ.ne']
    exact ofReal_canonicalSubperiodTerminalRetainedDensity_le_grouped v l hr radius regularity clearance
      anchorCap visitorCap baseline fill keep q p x
  have hAvgU (p : Ω) : (∫ x, F (p, x) ∂μU) = mU p / ρ := integral_div _ _
  have hAvgV (p : Ω) : (∫ x, G (p, x) ∂μV) = mV p / ρ := integral_div _ _
  have hMeanU : (fun p ↦ ∫ x, F (p, x) ∂μU) = (fun p ↦ mU p / ρ) := funext hAvgU
  have hMeanV : (fun p ↦ ∫ x, G (p, x) ∂μV) = (fun p ↦ mV p / ρ) := funext hAvgV
  have hBound := canonicalTerminalRectangle_ge_of_subperiodRemainderTransport_of_marginals b v T l hr
    radius regularity clearance anchorCap visitorCap baseline fill hl ht hZ hU hV hU₀ hV₀ hMarginal
    hF hG (hNonneg keepU) (hNonneg keepV) hρ hD
    (fun x _ p ↦ hDom keepU p x) (fun x _ p ↦ hDom keepV p x)
    P Q Pacc Qacc hMass.1 hMass.2.1 hεU hεV hεT hMass.2.2.2 hQMass
  apply hBound (fun p ↦ (hIntU p).div_const _) (fun p ↦ (hIntV p).div_const _)
  · change Integrable (fun p ↦ ∫ x, F (p, x) ∂μU) κ
    rw [hMeanU]
    exact hmU.div_const _
  · change Integrable (fun p ↦ ∫ x, G (p, x) ∂μV) κ
    rw [hMeanV]
    exact hmV.div_const _
  · filter_upwards [hProfileU] with p hp x hx
    change retained keepU q p x / ρ ≤ D * (∫ t, F (p, t) ∂μU)
    rw [hAvgU, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hp x hx) hρ.le
  · filter_upwards [hProfileV] with p hp y hy
    change retained keepV q p y / ρ ≤ D * (∫ t, G (p, t) ∂μV)
    rw [hAvgV, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hp y hy) hρ.le
  · change SignedMeasure.totalVariation (Measure.withDensityᵥ κ (fun p ↦ ∫ x, F (p, x) ∂μU) -
      P.toSignedMeasure) univ ≤ _
    rwa [hMeanU]
  · change SignedMeasure.totalVariation (Measure.withDensityᵥ κ (fun p ↦ ∫ x, G (p, x) ∂μV) -
      Q.toSignedMeasure) univ ≤ _
    rwa [hMeanV]
  · exact hTVacc

end
end BoseEinstein
