import BoseEinstein.CanonicalHusimiWeakCompactness
import BoseEinstein.CanonicalLocalEquilibriumPeriodicLimit

/-! # Coherent canonical local limits before identifying the phase radius -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

/-- Weak convergence of the low Husimi field suffices for the periodic
physical Weyl limit. Radius and higher moments can be identified later. -/
theorem tendsto_canonicalPhysicalWeylExpectation_of_weakLowField
    {ι : Type*} {l : Filter ι}
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {β m r P : ι → ℝ} {β₀ heatLimit ρ C : ℝ}
    (h₀ : 0 < β₀) (hL : Tendsto (fun i ↦ (b i).side.val) l atTop)
    (hβ₀ : ∀ᶠ i in l, β₀ ≤ β i) (hm : ∀ i, 0 < m i)
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C)
    {f : Position → ℂ} (hf : ContDiff ℝ ∞ f) (hSupp : HasCompactSupport f)
    (hf₂ : Integrable (fun x ↦ ‖f x‖ ^ 2))
    (hThermal : Tendsto (fun i ↦ thermalWeylCovariance (b i).side (β i) (m i) (r i) (P i)
      (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) l (𝓝 heatLimit))
    (μ : ProbabilityMeasure ℂ) :
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let S (i : ι) := weylLowModes (b i).side (r i)
    let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
    Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0) →
    Tendsto (fun i ↦ (s i).husimiLowFieldProbability (S i) (T i)) l (𝓝 μ) →
    Tendsto (fun i ↦ (s i).periodicWeylExpectation (physicalCartesianWeylProbe (b i).side
      hf.continuous.measurable hf₂)) l
      (𝓝 ((∫ z, husimiFieldPhase (thermalFourierAmplitude f 0) z ∂(μ : Measure ℂ)) *
        (Real.exp (-(∫ x, ‖f x‖ ^ 2) / 2 - heatLimit) : ℂ))) := by
  intro s S T hD hWeak
  have hStat : ∀ᶠ i in l, (s i).selectedHusimiWaveStationary :=
    Eventually.of_forall (fun i ↦ canonicalPhysicalSectorTrial_selectedHusimiWaveStationary
      (b i) (v i) (τ i) (hZ i))
  have hEnergy : ∀ᶠ i in l, (s i).energy / (b i).side.val ^ 3 ≤ C :=
    hBulk.mono (fun i hi ↦ canonicalPhysicalSectorTrial_energy_density_le (b i) (v i) (τ i) (hZ i) hi)
  have hE := tendsto_physicalWeylReplacementCost_of_normalizedDefect h₀ hr hr₀
    (fun i ↦ ENNReal.toReal_nonneg (a := ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i))))) hD f
  have hLow := tendsto_integral_husimiFieldPhase_of_weak hWeak (thermalFourierAmplitude f 0)
  apply tendsto_periodicWeylExpectation_physicalProbe_of_lowField_of_covariance s hStat h₀ hL hβ₀ hm hr hr₀ hP hrP
    hρ hEnergy hf hSupp hf₂ hThermal
  · simpa only [SectorSpectralTrial.asFockTrial_idealEntropyDefect] using hE
  · change Tendsto (fun i ↦ ∫ z, husimiFieldPhase (thermalFourierAmplitude f 0) z
      ∂(s i).husimiLowFieldMeasure (S i) (T i)) l _ at hLow
    simpa only [husimiFieldPhase, SectorSpectralTrial.integral_husimiLowFieldMeasure_characteristic] using hLow

set_option maxHeartbeats 700000 in
theorem tendsto_localCutWeyl_of_referenceWeakLowField
    {ι : Type*} {l : Filter ι} (L : SideLength)
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hSub : ∀ i, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b i).side.val)
    {J : (i : ι) → Finset (Fin (b i).particles) → Type*}
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {β m r P : ι → ℝ} {β₀ ρ C : ℝ} (h₀ : 0 < β₀)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop) (hβ₀ : ∀ᶠ i in l, β₀ ≤ β i)
    (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0))
    (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C)
    (μ : ProbabilityMeasure ℂ) (covariance : ((Fin 3 → ℝ) → ℝ) → ℝ)
    (hThermal : ∀ {f : Position → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun i ↦ thermalWeylCovariance (b i).side (β i) (m i) (r i) (P i)
        (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)) l
        (𝓝 (covariance (fun p ↦ ‖thermalFourierAmplitude f p‖ ^ 2)))) :
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let S (i : ι) := weylLowModes (b i).side (r i)
    let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
    Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0) →
    Tendsto (fun i ↦ (s i).husimiLowFieldProbability (S i) (T i)) l (𝓝 μ) →
    ∀ (u : CartesianCutOrbital (cartesianTerminalCube L.val)) (f : (Fin 3 → ℝ) → ℂ),
      (u : (Fin 3 → ℝ) → ℂ) =ᵐ[(volume : Measure (Fin 3 → ℝ)).restrict (cartesianTerminalCube L.val)] f →
      HasCompactSupport f → ContDiff ℝ ∞ f → Function.support f ⊆ terminalCubeInterior L →
      Tendsto (fun i ↦ restrictCartesianSymmetricExpectation _ (canonicalCartesianCutExpectation (b i)
        (measurableSet_localHalfOpenCube 0 L.val) (hSub i) (B i) (v i) (τ i))
        (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap) l
        (𝓝 (localEquilibriumWeylCoefficient (μ : Measure ℂ) covariance (terminalProbeSpatial f))) := by
  intro s S T hD hWeak u f hRep hCompact hSmooth hSupp
  let g := terminalProbeSpatial f
  have hSmoothG := contDiff_terminalProbeSpatial hSmooth
  have hCompactG := hasCompactSupport_terminalProbeSpatial hCompact
  have hG₂ : Integrable (fun x ↦ ‖g x‖ ^ 2) := by
    simp only [pow_two]
    exact (hSmoothG.continuous.norm.mul hSmoothG.continuous.norm).integrable_of_hasCompactSupport
      (hCompactG.norm.mul_left)
  have hW := tendsto_canonicalPhysicalWeylExpectation_of_weakLowField b v τ hZ h₀ hL hβ₀ hm hr hr₀
    hP hrP hρ hBulk hSmoothG hCompactG hG₂ (hThermal hSmoothG hCompactG) μ hD hWeak
  have hCut := tendsto_cartesianCutWeyl_of_periodic L b v τ hSub B hZ hL u hRep hSupp
    hSmoothG.continuous.measurable hG₂ hW
  rw [localEquilibriumWeylCoefficient, ← Complex.ofReal_exp, mul_comm]
  exact hCut

/-- The weak warm Husimi amplitude law determines the actual coherent
sharp-cut limit and its second moment before any fourth-moment estimate. -/
theorem canonicalLocalEquilibrium_warm_of_weakLowField
    {ι : Type*} {l : Filter ι} [NeBot l] (L : SideLength)
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hSub : ∀ i, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b i).side.val)
    {J : (i : ι) → Finset (Fin (b i).particles) → Type*}
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {β m r P : ι → ℝ} {β₀ βlim ρ C : ℝ} (h₀ : 0 < β₀) (hβlim : 0 < βlim) (hC : 0 ≤ C)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop) (hβ : Tendsto β l (𝓝 βlim))
    (hβ₀ : ∀ᶠ i in l, β₀ ≤ β i) (hm : ∀ i, 0 < m i) (hm₀ : Tendsto m l (𝓝 0))
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0)) (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C)
    (μ : ProbabilityMeasure ℂ) (hμ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (μ : Measure ℂ)) :
    let Q := localHalfOpenCube 0 L.val
    let state (i : ι) := canonicalCartesianCutExpectation (b i) (measurableSet_localHalfOpenCube 0 L.val)
      (hSub i) (B i) (v i) (τ i)
    let count (i : ι) := canonicalTerminalNumberLaw (b i) (v i) (τ i) (localTorusPositionLift (b i).side ⁻¹' Q)
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let S (i : ι) := weylLowModes (b i).side (r i)
    let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
    let p := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0) →
    Tendsto (fun i ↦ (s i).husimiLowFieldProbability (S i) (T i)) l (𝓝 μ) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂count i) < ε) →
    Tendsto state l (𝓝 (halfOpenCoherentMixture L (thermalCoherentAmplitudeLaw hβlim μ) p)) ∧
      (∫ z : ℂ, ‖z‖ ^ 2 ∂(μ : Measure ℂ)) = ρ - zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) := by
  intro Q state count s S T p hD hWeak hTail
  have hBound : ∀ᶠ i in l, (b i).density ≤ ρ + 1 :=
    (hρ.eventually (eventually_lt_nhds (show ρ < ρ + 1 by linarith))).mono fun _ hi ↦ hi.le
  refine canonicalLocalEquilibrium_warm_of_smooth_weyl hβlim L b v τ hSub B hZ hC hBound hBulk hρ
    (μ : Measure ℂ) hμ ?_ hTail
  exact tendsto_localCutWeyl_of_referenceWeakLowField L b v τ hSub B hZ h₀ hL hβ₀ hm hr hr₀ hP hrP hρ
    hBulk μ (continuumThermalWeylCovariance βlim) (fun hf hs ↦
      tendsto_thermalWeylCovariance_smoothCompactSupport hL hβlim hβ (fun i ↦ (hm i).le) hm₀ hr hr₀ hP hf hs)
    hD hWeak

/-- In the cold regime the same weak identification yields the mixture of
constant coherent fields and fixes its second moment to the full density. -/
theorem canonicalLocalEquilibrium_cold_of_weakLowField
    {ι : Type*} {l : Filter ι} [NeBot l] (L : SideLength)
    (b : ι → Box) (v : ι → Interaction) (τ : ι → Temperature)
    (hSub : ∀ i, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b i).side.val)
    {J : (i : ι) → Finset (Fin (b i).particles) → Type*}
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (τ i))
    {β m r P : ι → ℝ} {ρ C : ℝ} (hC : 0 ≤ C)
    (hL : Tendsto (fun i ↦ (b i).side.val) l atTop) (hβ : Tendsto β l atTop)
    (hm : ∀ i, 0 < m i) (hm₀ : Tendsto m l (𝓝 0))
    (hr : ∀ i, 0 < r i) (hr₀ : Tendsto r l (𝓝 0)) (hP : Tendsto P l atTop) (hrP : ∀ᶠ i in l, r i ≤ P i)
    (hρ : Tendsto (fun i ↦ (b i).density) l (𝓝 ρ))
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (τ i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (τ i))) / (b i).volume ≤ C)
    (μ : ProbabilityMeasure ℂ) (hμ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (μ : Measure ℂ)) :
    let Q := localHalfOpenCube 0 L.val
    let state (i : ι) := canonicalCartesianCutExpectation (b i) (measurableSet_localHalfOpenCube 0 L.val)
      (hSub i) (B i) (v i) (τ i)
    let count (i : ι) := canonicalTerminalNumberLaw (b i) (v i) (τ i) (localTorusPositionLift (b i).side ⁻¹' Q)
    let s (i : ι) := canonicalPhysicalSectorTrial (b i) (v i) (τ i) (hZ i)
    let S (i : ι) := weylLowModes (b i).side (r i)
    let T (i : ι) := thermalAnnulusModes (b i).side (r i) (P i)
    let p := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    Tendsto (fun i ↦ (ENNReal.ofReal ((s i).asFockTrial.idealEntropyDefect
      (idealModeGap (b i).side (β i) (m i)))).toReal / ((b i).volume * r i ^ 2)) l (𝓝 0) →
    Tendsto (fun i ↦ (s i).husimiLowFieldProbability (S i) (T i)) l (𝓝 μ) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂count i) < ε) →
    Tendsto state l (𝓝 (halfOpenCoherentMixture L (coldCoherentAmplitudeLaw μ) p)) ∧
      (∫ z : ℂ, ‖z‖ ^ 2 ∂(μ : Measure ℂ)) = ρ := by
  intro Q state count s S T p hD hWeak hTail
  have hBound : ∀ᶠ i in l, (b i).density ≤ ρ + 1 :=
    (hρ.eventually (eventually_lt_nhds (show ρ < ρ + 1 by linarith))).mono fun _ hi ↦ hi.le
  refine canonicalLocalEquilibrium_cold_of_smooth_weyl L b v τ hSub B hZ hC hBound hBulk hρ
    (μ : Measure ℂ) hμ ?_ hTail
  exact tendsto_localCutWeyl_of_referenceWeakLowField L b v τ hSub B hZ one_pos hL (hβ.eventually_ge_atTop 1)
    hm hr hr₀ hP hrP hρ hBulk μ (fun _ ↦ 0) (fun hf hs ↦
      tendsto_thermalWeylCovariance_cold_fourier hL hβ (fun i ↦ (hm i).le) hm₀ hr hr₀ hP
        (hf.continuous.integrable_of_hasCompactSupport hs)) hD hWeak

end
end BoseEinstein
