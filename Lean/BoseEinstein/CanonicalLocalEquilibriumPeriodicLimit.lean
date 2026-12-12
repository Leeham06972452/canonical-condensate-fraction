import BoseEinstein.CanonicalPeriodicLocalWeyl
import BoseEinstein.CanonicalPhysicalWeylLimit
import BoseEinstein.CanonicalLocalEquilibriumWarmLimit
import BoseEinstein.CanonicalLocalEquilibriumColdLimit
import BoseEinstein.TerminalGaussianCount
import BoseEinstein.CanonicalColdEntropyScales
import BoseEinstein.CanonicalHusimiLowFieldKinetic
import BoseEinstein.CanonicalHusimiWarmDensityBudget
import BoseEinstein.LocalEquilibriumEntropyDefect

/-! # Canonical warm local equilibrium from the physical periodic Weyl limit -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

theorem localEquilibriumWeylCoefficient_condensatePhaseLaw (q : ℝ)
    (covariance : ((Fin 3 → ℝ) → ℝ) → ℝ) (f : Position → ℂ) :
    localEquilibriumWeylCoefficient (condensatePhaseLaw q) covariance f =
      (∫ u : Circle, husimiFieldPhase (thermalFourierAmplitude f 0) ((u : ℂ) * (q : ℂ)) ∂husimiPhaseHaar) *
      (Real.exp (-(∫ x, ‖f x‖ ^ 2) / 2 - covariance (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) : ℂ) := by
  have hScale : Measurable (fun u : Circle ↦ (u : ℂ) * (q : ℂ)) := Circle.measurable_coe.mul_const _
  have hPhase : Measurable (husimiFieldPhase (thermalFourierAmplitude f 0)) := by
    unfold husimiFieldPhase
    fun_prop
  rw [localEquilibriumWeylCoefficient, condensatePhaseLaw, integral_map hScale.aemeasurable hPhase.aestronglyMeasurable,
    ← Complex.ofReal_exp, mul_comm]

/-- The scaled entropy defect, the low field's first and fourth moments, and
the local count tail identify the warm canonical sharp-cut limit. -/
theorem canonicalLocalEquilibrium_warm_of_referenceEntropy_and_lowMoments
    {ι : Type*} {l : Filter ι} [NeBot l] (L : SideLength)
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hSub : ∀ i, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b i).side.val)
    {J : (i : ι) → Finset (Fin (b i).particles) → Type*}
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {βref m r P : ι → ℝ} {β₀ β ρ C d : ℝ}
    (h₀ : 0 < β₀) (hβ : 0 < β) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop)
    (hβlim : Tendsto βref l (𝓝 β)) (hβ₀ : ∀ᶠ i in l, β₀ ≤ βref i)
    (hm : ∀ i, 0 < m i) (hm₀ : Tendsto m l (𝓝 0))
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C)
    {ε₂ ε₄ : ι → ℝ} (h₂ : Tendsto ε₂ l (𝓝 0)) (h₄ : Tendsto ε₄ l (𝓝 0)) :
    let Q := localHalfOpenCube 0 L.val
    let state (i : ι) := canonicalCartesianCutExpectation (b i) (measurableSet_localHalfOpenCube 0 L.val)
      (hSub i) (B i) (v i) (τ i)
    let count (i : ι) := canonicalTerminalNumberLaw (b i) (v i) (τ i) (localTorusPositionLift (b i).side ⁻¹' Q)
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let S (i : ι) := weylLowModes (b i).side (r i)
    let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
    let μ (i : ι) := (s i).husimiLowFieldMeasure (S i) (T i)
    let p := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (βref i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0) →
    (∀ᶠ i in l, d - ε₂ i ≤ ∫ z, ‖z‖ ^ 2 ∂μ i) →
    (∀ᶠ i in l, (∫ z, ‖z‖ ^ 4 ∂μ i) ≤ d ^ 2 + ε₄ i) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂count i) < ε) →
    Tendsto state l (𝓝 (halfOpenCoherentMixture L
      (thermalCoherentAmplitudeLaw hβ (condensatePhaseLaw (Real.sqrt d))) p)) ∧
      d = ρ - zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
  intro Q state count s S T μ p hD hLower hUpper hTail
  have hBound : ∀ᶠ i in l, (b i).density ≤ ρ + 1 :=
    (hρ.eventually (eventually_lt_nhds (show ρ < ρ + 1 by linarith))).mono fun _ hi ↦ hi.le
  let phase := condensatePhaseLaw (Real.sqrt d)
  have hR : (fun z : ℂ ↦ ‖z‖ ^ 2) =ᵐ[phase] (fun _ ↦ d) := by
    change ∀ᵐ z ∂condensatePhaseLaw (Real.sqrt d), ‖z‖ ^ 2 = d
    simpa only [Real.sq_sqrt hd] using ae_norm_sq_condensatePhaseLaw (Real.sqrt d)
  have hPhase : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) phase := (integrable_const d).congr hR.symm
  have hCut := canonicalLocalEquilibrium_warm_of_smooth_weyl hβ L b v τ hSub B hZ hC hBound
    hBulk hρ phase hPhase ?_ hTail
  · refine ⟨hCut.1, ?_⟩
    rw [← hCut.2, integral_congr_ae hR, integral_const, probReal_univ, one_smul]
  · intro u f hRep hCompact hSmooth hSupp
    let g := terminalProbeSpatial f
    have hSmoothG := contDiff_terminalProbeSpatial hSmooth
    have hCompactG := hasCompactSupport_terminalProbeSpatial hCompact
    have hG₂ : Integrable (fun x ↦ ‖g x‖ ^ 2) := by
      simp only [pow_two]
      exact (hSmoothG.continuous.norm.mul hSmoothG.continuous.norm).integrable_of_hasCompactSupport
        (hCompactG.norm.mul_left)
    have hW := tendsto_canonicalPhysicalWeylExpectation_of_referenceEntropy_and_lowMoments b v τ hZ
      h₀ hβ hd hL hβlim hβ₀ hm hm₀ hr hr₀ hP hrP hρ hBulk hSmoothG hCompactG hG₂ h₂ h₄
      hD hLower hUpper
    rw [← localEquilibriumWeylCoefficient_condensatePhaseLaw] at hW
    exact tendsto_cartesianCutWeyl_of_periodic L b v τ hSub B hZ hL u hRep hSupp
      hSmoothG.continuous.measurable hG₂ hW

/-- The warm reference entropy controls the low second moment. The sharp
upper fourth moment then identifies the phase radius and the local state. -/
theorem canonicalLocalEquilibrium_warm_of_referenceEntropy_and_fourthMoment
    {ι : Type*} {l : Filter ι} [NeBot l] (L : SideLength)
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hSub : ∀ i, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b i).side.val)
    {J : (i : ι) → Finset (Fin (b i).particles) → Type*}
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {βref m r P : ι → ℝ} {β₀ β ρ C : ℝ}
    (h₀ : 0 < β₀) (hβ : 0 < β) (hC : 0 ≤ C)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop)
    (hβlim : Tendsto βref l (𝓝 β)) (hβ₀ : ∀ᶠ i in l, β₀ ≤ βref i)
    (hm : ∀ i, 0 < m i) (hm₀ : Tendsto m l (𝓝 0))
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hMassVolume : Tendsto (fun i ↦ ((b i).volume * m i)⁻¹) l (𝓝 0))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C)
    {ε₄ : ι → ℝ} (h₄ : Tendsto ε₄ l (𝓝 0)) :
    let d := ρ - zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
    let Q := localHalfOpenCube 0 L.val
    let state (i : ι) := canonicalCartesianCutExpectation (b i) (measurableSet_localHalfOpenCube 0 L.val)
      (hSub i) (B i) (v i) (τ i)
    let count (i : ι) := canonicalTerminalNumberLaw (b i) (v i) (τ i) (localTorusPositionLift (b i).side ⁻¹' Q)
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let S (i : ι) := weylLowModes (b i).side (r i)
    let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
    let p := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    0 ≤ d →
    Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (βref i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0) →
    (∀ᶠ i in l, (∫ z, ‖z‖ ^ 4 ∂(s i).husimiLowFieldMeasure (S i) (T i)) ≤ d ^ 2 + ε₄ i) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂count i) < ε) →
    Tendsto state l (𝓝 (halfOpenCoherentMixture L
      (thermalCoherentAmplitudeLaw hβ (condensatePhaseLaw (Real.sqrt d))) p)) := by
  intro d Q state count s S T p hd hD hUpper hTail
  have hStat : ∀ᶠ i in l, (s i).selectedHusimiWaveStationary :=
    Eventually.of_forall fun i ↦ canonicalPhysicalSectorTrial_selectedHusimiWaveStationary _ _ _ (hZ i)
  obtain ⟨ε₂, h₂, hLower⟩ := exists_husimiLowField_norm_sq_lower_error_of_warm_entropy s hStat hβ
    hβlim hm hr hρ hMassVolume hD T
  exact (canonicalLocalEquilibrium_warm_of_referenceEntropy_and_lowMoments L b v τ hSub B hZ h₀ hβ hd hC
    hL hβlim hβ₀ hm hm₀ hr hr₀ hP hrP hρ hBulk h₂ h₄ hD hLower hUpper hTail).1

/-- A periodic characteristic with no thermal covariance identifies the
constant-field canonical sharp-cut mixture at diverging inverse temperature. -/
theorem canonicalLocalEquilibrium_cold_of_periodic_weyl
    {ι : Type*} {l : Filter ι} [NeBot l] (L : SideLength)
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hSub : ∀ i, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b i).side.val)
    {J : (i : ι) → Finset (Fin (b i).particles) → Type*}
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {ρ C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C) :
    let Q := localHalfOpenCube 0 L.val
    let state (i : ι) := canonicalCartesianCutExpectation (b i) (measurableSet_localHalfOpenCube 0 L.val)
      (hSub i) (B i) (v i) (τ i)
    let count (i : ι) := canonicalTerminalNumberLaw (b i) (v i) (τ i) (localTorusPositionLift (b i).side ⁻¹' Q)
    let p := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    (∀ (f : (Fin 3 → ℝ) → ℂ), HasCompactSupport f → ContDiff ℝ ∞ f →
      Function.support f ⊆ terminalCubeInterior L →
      ∀ (hf : Measurable (terminalProbeSpatial f)) (hf₂ : Integrable (fun x ↦ ‖terminalProbeSpatial f x‖ ^ 2)),
      Tendsto (fun i ↦ (canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)).periodicWeylExpectation
        (physicalCartesianWeylProbe (b i).side hf hf₂)) l
        (𝓝 (localEquilibriumWeylCoefficient (condensatePhaseLaw (Real.sqrt d)) (fun _ ↦ 0) (terminalProbeSpatial f)))) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂count i) < ε) →
    Tendsto state l (𝓝 (halfOpenCoherentMixture L (coldCoherentAmplitudeLaw (condensatePhaseLaw (Real.sqrt d))) p)) ∧
      d = ρ := by
  intro Q state count p hW hTail
  have hBound : ∀ᶠ i in l, (b i).density ≤ ρ + 1 :=
    (hρ.eventually (eventually_lt_nhds (show ρ < ρ + 1 by linarith))).mono fun _ hi ↦ hi.le
  let phase := condensatePhaseLaw (Real.sqrt d)
  have hR : (fun z : ℂ ↦ ‖z‖ ^ 2) =ᵐ[phase] (fun _ ↦ d) := by
    change ∀ᵐ z ∂condensatePhaseLaw (Real.sqrt d), ‖z‖ ^ 2 = d
    simpa only [Real.sq_sqrt hd] using ae_norm_sq_condensatePhaseLaw (Real.sqrt d)
  have hPhase : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) phase := (integrable_const d).congr hR.symm
  have hCut := canonicalLocalEquilibrium_cold_of_smooth_weyl L b v τ hSub B hZ hC hBound
    hBulk hρ phase hPhase ?_ hTail
  · refine ⟨hCut.1, ?_⟩
    rw [← hCut.2, integral_congr_ae hR, integral_const, probReal_univ, one_smul]
  · intro u f hRep hCompact hSmooth hSupp
    let g := terminalProbeSpatial f
    have hSmoothG := contDiff_terminalProbeSpatial hSmooth
    have hCompactG := hasCompactSupport_terminalProbeSpatial hCompact
    have hG₂ : Integrable (fun x ↦ ‖g x‖ ^ 2) := by
      simp only [pow_two]
      exact (hSmoothG.continuous.norm.mul hSmoothG.continuous.norm).integrable_of_hasCompactSupport
        (hCompactG.norm.mul_left)
    exact tendsto_cartesianCutWeyl_of_periodic L b v τ hSub B hZ hL u hRep hSupp
      hSmoothG.continuous.measurable hG₂ (hW f hCompact hSmooth hSupp hSmoothG.continuous.measurable hG₂)

/-- The cold canonical sharp-cut state converges to the uniform-phase
constant field when the reference entropy and the low-field moments saturate. -/
theorem canonicalLocalEquilibrium_cold_of_referenceEntropy_and_lowMoments
    {ι : Type*} {l : Filter ι} [NeBot l] (L : SideLength)
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hSub : ∀ i, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b i).side.val)
    {J : (i : ι) → Finset (Fin (b i).particles) → Type*}
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {βref m r P : ι → ℝ} {ρ C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop) (hβ : Tendsto βref l atTop)
    (hm : ∀ i, 0 < m i) (hm₀ : Tendsto m l (𝓝 0))
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C)
    {ε₂ ε₄ : ι → ℝ} (h₂ : Tendsto ε₂ l (𝓝 0)) (h₄ : Tendsto ε₄ l (𝓝 0)) :
    let Q := localHalfOpenCube 0 L.val
    let state (i : ι) := canonicalCartesianCutExpectation (b i) (measurableSet_localHalfOpenCube 0 L.val)
      (hSub i) (B i) (v i) (τ i)
    let count (i : ι) := canonicalTerminalNumberLaw (b i) (v i) (τ i) (localTorusPositionLift (b i).side ⁻¹' Q)
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let S (i : ι) := weylLowModes (b i).side (r i)
    let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
    let μ (i : ι) := (s i).husimiLowFieldMeasure (S i) (T i)
    let p := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (βref i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0) →
    (∀ᶠ i in l, d - ε₂ i ≤ ∫ z, ‖z‖ ^ 2 ∂μ i) →
    (∀ᶠ i in l, (∫ z, ‖z‖ ^ 4 ∂μ i) ≤ d ^ 2 + ε₄ i) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂count i) < ε) →
    Tendsto state l (𝓝 (halfOpenCoherentMixture L (coldCoherentAmplitudeLaw (condensatePhaseLaw (Real.sqrt d))) p)) ∧
      d = ρ := by
  intro Q state count s S T μ p hD hLower hUpper hTail
  refine canonicalLocalEquilibrium_cold_of_periodic_weyl L b v τ hSub B hZ hC hd hL hρ hBulk ?_ hTail
  intro f hCompact hSmooth _ hf hf₂
  have hW := tendsto_canonicalPhysicalWeylExpectation_cold_of_referenceEntropy_and_lowMoments b v τ hZ
    hd hL hβ hm hm₀ hr hr₀ hP hrP hρ hBulk (contDiff_terminalProbeSpatial hSmooth)
    (hasCompactSupport_terminalProbeSpatial hCompact) hf₂ h₂ h₄ hD hLower hUpper
  rw [localEquilibriumWeylCoefficient_condensatePhaseLaw, sub_zero]
  exact hW

/-- Vanishing measured kinetic density supplies the cold reference entropy
and fixes the low second moment. The remaining fluctuation input is the
sharp upper fourth-moment bound on shrinking low-momentum blocks. -/
theorem canonicalLocalEquilibrium_cold_of_kinetic_and_fourthMoment
    {ι : Type*} {l : Filter ι} [NeBot l] (L : SideLength)
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hSub : ∀ i, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b i).side.val)
    {J : (i : ι) → Finset (Fin (b i).particles) → Type*}
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {P : ι → ℝ} {ρ C : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ ρ)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop) (hP : Tendsto P l atTop)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C) :
    let Q := localHalfOpenCube 0 L.val
    let state (i : ι) := canonicalCartesianCutExpectation (b i) (measurableSet_localHalfOpenCube 0 L.val)
      (hSub i) (B i) (v i) (τ i)
    let count (i : ι) := canonicalTerminalNumberLaw (b i) (v i) (τ i) (localTorusPositionLift (b i).side ⁻¹' Q)
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let K (i : ι) := (s i).asFockTrial.modeExpectation
      (fun k ↦ rescaledKineticCoefficient * momentumNorm (b i).side k ^ 2) / (b i).volume
    let p := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    Tendsto K l (𝓝 0) →
    (∀ r : ι → ℝ, (∀ i, 0 < r i) → Tendsto r l (𝓝 0) →
      Tendsto (fun i ↦ K i / r i ^ 2) l (𝓝 0) →
      ∃ ε₄ : ι → ℝ, Tendsto ε₄ l (𝓝 0) ∧
        ∀ᶠ i in l, (∫ z, ‖z‖ ^ 4 ∂(s i).husimiLowFieldMeasure
          (weylLowModes (b i).side (r i)) (thermalAnnulusModes (b i).side (r i) (P i))) ≤ ρ ^ 2 + ε₄ i) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂count i) < ε) →
    Tendsto state l (𝓝 (halfOpenCoherentMixture L (coldCoherentAmplitudeLaw (condensatePhaseLaw (Real.sqrt ρ))) p)) := by
  intro Q state count s K p hK hFourth hTail
  have hBound : ∀ᶠ i in l, (s i).asFockTrial.meanParticles / (b i).side.val ^ 3 ≤ ρ + 1 := by
    filter_upwards [hρ.eventually (eventually_lt_nhds (show ρ < ρ + 1 by linarith))] with i hi
    simpa only [SectorSpectralTrial.asFockTrial_meanParticles, Box.density, Box.volume] using hi.le
  obtain ⟨β, m, r, _, hβ, hm, hm₀, hr, hr₀, hD, hKcut⟩ :=
    exists_coldReferenceEntropy_scales (fun i ↦ (b i).side) v (fun i ↦ (s i).asFockTrial) hL hK
      (Eventually.of_forall fun i ↦ (s i).asFockTrial_weightedSectorEnergy_summable)
      (add_nonneg hd zero_le_one) hBound
  have hrP : ∀ᶠ i in l, r i ≤ P i := by
    filter_upwards [hr₀.eventually_lt_const (show (0 : ℝ) < 1 from one_pos), hP.eventually_ge_atTop 1]
      with i hr1 hP1
    exact hr1.le.trans hP1
  let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
  let M (i : ι) := ∫ z : ℂ, ‖z‖ ^ 2 ∂(s i).husimiLowFieldMeasure (weylLowModes (b i).side (r i)) (T i)
  have hM : Tendsto M l (𝓝 ρ) := tendsto_husimiLowField_norm_sq_of_kinetic s
    (Eventually.of_forall fun i ↦ canonicalPhysicalSectorTrial_selectedHusimiWaveStationary _ _ _ (hZ i))
    hr hr₀ hL hρ hKcut T
  let ε₂ (i : ι) := ρ - M i
  have h₂ : Tendsto ε₂ l (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ρ)).sub hM
  obtain ⟨ε₄, h₄, hUpper⟩ := hFourth r hr hr₀ hKcut
  have hLower : ∀ᶠ i in l, ρ - ε₂ i ≤ M i := Eventually.of_forall fun i ↦ by
    dsimp only [ε₂]
    linarith
  exact (canonicalLocalEquilibrium_cold_of_referenceEntropy_and_lowMoments L b v τ hSub B hZ hC hd
    hL hβ hm hm₀ hr hr₀ hP hrP hρ hBulk h₂ h₄ hD hLower hUpper hTail).1

end
end BoseEinstein
