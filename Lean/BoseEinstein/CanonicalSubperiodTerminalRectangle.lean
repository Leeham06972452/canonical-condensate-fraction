import BoseEinstein.OpenArmCanonicalSubperiodRemainderMeasure
import BoseEinstein.CanonicalTerminalRectangleMeasuredProfile

/-! # The physical subperiod affinity in the terminal rectangle comparison -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere
open scoped ENNReal

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "Ω" => SubperiodRemainder b
local notation "κ" => canonicalSubperiodRemainderReference b l hr v T
local notation "d" => canonicalSubperiodGroupedDensity b l hr v radius regularity clearance anchorCap visitorCap baseline fill
local notation "X" => Torus b.side

/-- The actual canonical subperiod measures provide the open-kernel
domination in the projected terminal transport comparison from the two
measured crossed marginals. -/
theorem canonicalTerminalRectangle_ge_of_subperiodRemainderTransport_of_marginals
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    {q : ℝ}
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    (hMarginal : ∀ x ∈ U, ∀ y ∈ V, ∀ (i : Fin b.particles) (F : Finset (Fin b.particles))
      (hF : i ∉ F) (a c : Equiv.Perm (Fin b.particles)) (t t' : X), (t = x ∧ t' = y ∨ t = y ∧ t' = x) →
      SubperiodSplitPositiveBranchProjects b i v l hr a c F hF radius regularity clearance
        anchorCap visitorCap baseline fill q t t')
    {f g : Ω × X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ p, 0 ≤ f p) (hg₀ : ∀ p, 0 ≤ g p)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hfLe : ∀ x ∈ U, ∀ p, ENNReal.ofReal (ρ * f (p, x)) ≤ d q x x p)
    (hgLe : ∀ y ∈ V, ∀ p, ENNReal.ofReal (ρ * g (p, y)) ≤ d q y y p)
    (P Q Pacc Qacc : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure Pacc] [IsFiniteMeasure Qacc] (hSubF : Pacc ≤ P) (hSubG : Qacc ≤ Q)
    {a εF εG εT : ℝ} (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hMassF : a ≤ Pacc.real univ) (hMassG : a ≤ Qacc.real univ) :
    let μ := uniformInsertedRoot b.side
    let μU := terminalEndpointMeasure volume U
    let μV := terminalEndpointMeasure volume V
    let fMass := fun p ↦ ∫ x, f (p, x) ∂μU
    let gMass := fun p ↦ ∫ y, g (p, y) ∂μV
    (∀ p, Integrable (fun x ↦ f (p, x)) μU) →
    (∀ p, Integrable (fun y ↦ g (p, y)) μV) →
    Integrable fMass κ →
    Integrable gMass κ →
    (∀ᵐ p ∂κ, ∀ x ∈ U, f (p, x) ≤ D * fMass p) →
    (∀ᵐ p ∂κ, ∀ y ∈ V, g (p, y) ≤ D * gMass p) →
    SignedMeasure.totalVariation (Measure.withDensityᵥ κ fMass - P.toSignedMeasure) univ ≤ ENNReal.ofReal εF →
    SignedMeasure.totalVariation (Measure.withDensityᵥ κ gMass - Q.toSignedMeasure) univ ≤ ENNReal.ofReal εG →
    (Pacc.toSignedMeasure - Qacc.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εT →
    ENNReal.ofReal (ρ * ((a - εT / 2 - εF - εG) / D)) * (μ U * μ V) ≤
      ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  let _ : IsFiniteMeasure κ := isFiniteMeasure_canonicalSubperiodRemainderReference b l hr v T hl hZ
  have hOpen (x : X) (hx : x ∈ U) (y : X) (hy : y ∈ V) :
      ENNReal.ofReal ρ * ENNReal.ofReal (∫ p, Real.sqrt (f (p, x) * g (p, y)) ∂κ) ≤
        canonicalOpenCycleKernel b v T x y :=
    (ofReal_affinity_le_canonicalSubperiodRecordedAffinity b l hr v T radius regularity clearance
      anchorCap visitorCap baseline fill hl q x y hρ.le (fun p ↦ f (p, x)) (fun p ↦ g (p, y))
      (fun _ ↦ hf₀ _) (fun _ ↦ hg₀ _) (hfLe x hx) (hgLe y hy)).trans
      (canonicalSubperiodRecordedAffinity_le_openCycleKernel_of_marginals b v l hr radius regularity clearance
        anchorCap visitorCap baseline fill T hl ht x y q (hMarginal x hx y hy))
  exact canonicalTerminalRectangle_ge_of_transportMeasuresAffinity_ae b v T κ hU hV hU₀ hV₀ hf hg hf₀ hg₀
    hρ hD hOpen P Q Pacc Qacc hSubF hSubG hεF hεG hεT hMassF hMassG

/-- The pointwise pair-mean form of the terminal rectangle bound. -/
theorem canonicalTerminalRectangle_ge_of_subperiodRemainderTransport
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2) (hZ : 0 < interactionPartitionFunction b v T)
    (hRange : confinementRange v ≤ radius) (hRad : 0 ≤ radius)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1 / 2)
    (hScale : ε ≤ q ^ (4 * (anchorCap + 1))) (hqSmall : 2 * (2 : ℝ) ^ (2 * anchorCap) * q ≤ 1 / 3)
    {U V : Set X} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hU₀ : uniformInsertedRoot b.side U ≠ 0) (hV₀ : uniformInsertedRoot b.side V ≠ 0)
    (hMean : ∀ x ∈ U, ∀ y ∈ V, ∀ (i : Fin b.particles) (F : Finset (Fin b.particles))
      (hF : i ∉ F) (a c : Equiv.Perm (Fin b.particles)) (t t' : X), (t = x ∧ t' = y ∨ t = y ∧ t' = x) →
      SubperiodSplitDeficitBound b i v l hr a c F hF radius regularity clearance
        anchorCap visitorCap baseline fill ε t t')
    {f g : Ω × X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ p, 0 ≤ f p) (hg₀ : ∀ p, 0 ≤ g p)
    {ρ D : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hfLe : ∀ x ∈ U, ∀ p, ENNReal.ofReal (ρ * f (p, x)) ≤ d q x x p)
    (hgLe : ∀ y ∈ V, ∀ p, ENNReal.ofReal (ρ * g (p, y)) ≤ d q y y p)
    (P Q Pacc Qacc : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [IsFiniteMeasure Pacc] [IsFiniteMeasure Qacc] (hSubF : Pacc ≤ P) (hSubG : Qacc ≤ Q)
    {a εF εG εT : ℝ} (hεF : 0 ≤ εF) (hεG : 0 ≤ εG) (hεT : 0 ≤ εT)
    (hMassF : a ≤ Pacc.real univ) (hMassG : a ≤ Qacc.real univ) :
    let μ := uniformInsertedRoot b.side
    let μU := terminalEndpointMeasure volume U
    let μV := terminalEndpointMeasure volume V
    let fMass := fun p ↦ ∫ x, f (p, x) ∂μU
    let gMass := fun p ↦ ∫ y, g (p, y) ∂μV
    (∀ p, Integrable (fun x ↦ f (p, x)) μU) →
    (∀ p, Integrable (fun y ↦ g (p, y)) μV) →
    Integrable fMass κ →
    Integrable gMass κ →
    (∀ p x, x ∈ U → f (p, x) ≤ D * fMass p) →
    (∀ p y, y ∈ V → g (p, y) ≤ D * gMass p) →
    SignedMeasure.totalVariation (Measure.withDensityᵥ κ fMass - P.toSignedMeasure) univ ≤ ENNReal.ofReal εF →
    SignedMeasure.totalVariation (Measure.withDensityᵥ κ gMass - Q.toSignedMeasure) univ ≤ ENNReal.ofReal εG →
    (Pacc.toSignedMeasure - Qacc.toSignedMeasure).totalVariation univ ≤ ENNReal.ofReal εT →
    ENNReal.ofReal (ρ * ((a - εT / 2 - εF - εG) / D)) * (μ U * μ V) ≤
      ∫⁻ p in U ×ˢ V, canonicalOpenCycleKernel b v T p.1 p.2 ∂μ.prod μ := by
  intro μ μU μV fMass gMass hfI hgI hfMass hgMass hfProfile hgProfile hErrF hErrG hErrT
  exact canonicalTerminalRectangle_ge_of_subperiodRemainderTransport_of_marginals b v T l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl ht hZ hU hV hU₀ hV₀
    (fun x hx y hy i F hF a c t t' h ↦
      map_forget_subperiodSplitPositiveBranchMeasure b i v l hr a c F radius regularity clearance
        anchorCap visitorCap baseline fill hl hF t t' hRange hRad hε hq hq₁ hScale hqSmall
        (hMean x hx y hy i F hF a c t t' h))
    hf hg hf₀ hg₀ hρ hD hfLe hgLe P Q Pacc Qacc hSubF hSubG hεF hεG hεT hMassF hMassG
    hfI hgI hfMass hgMass (ae_of_all _ hfProfile) (ae_of_all _ hgProfile) hErrF hErrG hErrT

end
end BoseEinstein
