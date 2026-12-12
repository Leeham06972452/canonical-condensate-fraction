import BoseEinstein.LocalEquilibriumPhysicalProbeCharacteristic

/-! # Canonical local equilibrium with zero thermal covariance -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private def constantContinuousAmplitude (z : ℂ) : ContinuousMap Position ℂ :=
  ContinuousMap.const Position z

private theorem measurable_constantContinuousAmplitude : Measurable constantContinuousAmplitude :=
  ContinuousMap.measurable_iff_eval.mpr fun _ ↦ measurable_id

/-- The constant condensate field when the inverse temperature diverges. -/
def coldCoherentAmplitudeLaw (μ : Measure ℂ) : Measure (ContinuousMap Position ℂ) :=
  μ.map constantContinuousAmplitude

instance isProbabilityMeasure_coldCoherentAmplitudeLaw (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (coldCoherentAmplitudeLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_constantContinuousAmplitude.aemeasurable).mpr inferInstance

theorem coldCoherentAmplitudeLaw_stationary (μ : Measure ℂ) (y : Position) :
    (coldCoherentAmplitudeLaw μ).map (recenterContinuousField y) = coldCoherentAmplitudeLaw μ := by
  rw [coldCoherentAmplitudeLaw, Measure.map_map (measurable_recenterContinuousField y)
    measurable_constantContinuousAmplitude]
  rfl

theorem integral_sq_coldCoherentAmplitudeLaw (μ : Measure ℂ) (x : Position)
    (hμ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ) :
    Integrable (fun φ : ContinuousMap Position ℂ ↦ ‖φ x‖ ^ 2) (coldCoherentAmplitudeLaw μ) ∧
      (∫ φ : ContinuousMap Position ℂ, ‖φ x‖ ^ 2 ∂coldCoherentAmplitudeLaw μ) =
        ∫ z : ℂ, ‖z‖ ^ 2 ∂μ := by
  have hF : Measurable (fun φ : ContinuousMap Position ℂ ↦ ‖φ x‖ ^ 2) :=
    (ContinuousMap.measurable_eval x).norm.pow_const 2
  unfold coldCoherentAmplitudeLaw
  exact ⟨(integrable_map_measure hF.aestronglyMeasurable
    measurable_constantContinuousAmplitude.aemeasurable).mpr hμ,
    integral_map measurable_constantContinuousAmplitude.aemeasurable hF.aestronglyMeasurable⟩

/-- The spatial Weyl coefficient of the constant field has no thermal
covariance and retains the quantum vacuum factor. -/
theorem halfOpenCoherentMixture_weyl_eq_coldWeylCoefficient (L : SideLength)
    (u : CartesianCutOrbital (cartesianTerminalCube L.val)) {f : (Fin 3 → ℝ) → ℂ}
    (hf : ContDiff ℝ smoothOrder f) (hCompact : HasCompactSupport f)
    (hRep : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube L.val)] f)
    (hLoc : Function.support f ⊆ terminalCubeInterior L) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    let p := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    restrictCartesianSymmetricExpectation _ (halfOpenCoherentMixture L (coldCoherentAmplitudeLaw μ) p)
      (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap =
      localEquilibriumWeylCoefficient μ (fun _ ↦ 0) (terminalProbeSpatial f) := by
  intro p
  let ν := coldCoherentAmplitudeLaw μ
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hCf := hasCompactSupport_terminalProbeSpatial hCompact
  have hSf := contDiff_terminalProbeSpatial hf
  have hInt : Integrable (terminalProbeSpatial f) := hSf.continuous.integrable_of_hasCompactSupport hCf
  obtain ⟨R, hR⟩ := hCf.isCompact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hSupport (x : Position) (hx : (N : ℝ) < ‖x‖) : terminalProbeSpatial f x = 0 := by
    apply notMem_support.mp
    intro hx'
    exact (not_lt_of_ge (hR x (subset_tsupport _ hx'))) (hN.trans hx)
  have hMeas : Measurable (fun φ : LocalContinuousField ↦
      localFieldWeylPhase (continuousFieldProbePairing (terminalProbeSpatial f) φ)) :=
    continuous_localFieldWeylPhase.measurable.comp (measurable_continuousFieldProbePairing N hInt hSupport)
  rw [halfOpenCoherentMixture_weyl_eq_spatialProbe L u hRep hLoc ν, localEquilibriumWeylCoefficient, sub_zero,
    thermalFourierAmplitude_zero_eq_integral]
  congr 1
  change (∫ φ, localFieldWeylPhase (continuousFieldProbePairing (terminalProbeSpatial f) φ)
    ∂μ.map constantContinuousAmplitude) = _
  rw [integral_map measurable_constantContinuousAmplitude.aemeasurable hMeas.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  change localFieldWeylPhase (∫ x, terminalProbeSpatial f x * conj z) = _
  rw [integral_mul_const, localFieldWeylPhase_mul_conj]

/-- With zero thermal covariance, smooth physical Weyl convergence
identifies the local canonical state with the constant-field coherent
mixture, whose second moment equals the limiting density. -/
theorem canonicalLocalEquilibrium_cold_of_smooth_weyl
    {ι : Type*} {l : Filter ι} [NeBot l] (L : SideLength)
    (b : ι → Box) (v : ι → Interaction) (T : ι → Temperature)
    (hSub : ∀ i, localHalfOpenCube 0 L.val ⊆ localHalfOpenCube 0 (b i).side.val)
    {J : (i : ι) → Finset (Fin (b i).particles) → Type*}
    (B : ∀ i S, HilbertBasis (J i S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b i) S (localHalfOpenCube 0 L.val))))
    (hZ : ∀ i, 0 < interactionPartitionFunction (b i) (v i) (T i))
    {R C : ℝ} (hC : 0 ≤ C) (hDensity : ∀ᶠ i in l, (b i).density ≤ R)
    (hBulk : ∀ᶠ i in l, (2 * canonicalFreeEnergy (b i) (v i) (T i) -
      canonicalFreeEnergy (b i) (v i) (doubleTemperature (T i))) / (b i).volume ≤ C)
    {d : ℝ} (hDensLim : Tendsto (fun i ↦ (b i).density) l (𝓝 d))
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ) :
    let Q := localHalfOpenCube 0 L.val
    let S (i : ι) := canonicalCartesianCutExpectation (b i) (measurableSet_localHalfOpenCube 0 L.val)
      (hSub i) (B i) (v i) (T i)
    let P (i : ι) := canonicalTerminalNumberLaw (b i) (v i) (T i) (localTorusPositionLift (b i).side ⁻¹' Q)
    let p := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    (∀ (u : CartesianCutOrbital (cartesianTerminalCube L.val)) (f : (Fin 3 → ℝ) → ℂ),
      (u : (Fin 3 → ℝ) → ℂ) =ᵐ[cartesianCutVolume (cartesianTerminalCube L.val)] f →
      HasCompactSupport f → ContDiff ℝ smoothOrder f → Function.support f ⊆ terminalCubeInterior L →
      Tendsto (fun i ↦ restrictCartesianSymmetricExpectation Q (S i)
        (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap) l
        (𝓝 (localEquilibriumWeylCoefficient μ (fun _ ↦ 0) (terminalProbeSpatial f)))) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂P i) < ε) →
    Tendsto S l (𝓝 (halfOpenCoherentMixture L (coldCoherentAmplitudeLaw μ) p)) ∧
      (∫ z : ℂ, ‖z‖ ^ 2 ∂μ) = d := by
  intro Q S P p hW hTail
  let ν := coldCoherentAmplitudeLaw μ
  have hMom := integral_sq_coldCoherentAmplitudeLaw μ 0 hμ
  have hState := canonicalLocalEquilibrium_stationary_limit_of_dense_weyl L b v T hSub B hZ hC
    hDensity hBulk hDensLim ν (coldCoherentAmplitudeLaw_stationary μ) hMom.1
    (dense_terminalCubeSmoothProbes L) ?_ hTail
  · exact ⟨hState.1, hMom.2.symm.trans hState.2⟩
  · rintro u ⟨f, hRep, hCompact, hSmooth, hSupport⟩
    have h := hW u f hRep hCompact hSmooth hSupport
    have hCoeff := halfOpenCoherentMixture_weyl_eq_coldWeylCoefficient L u hSmooth hCompact hRep hSupport μ
    have hMeas : AEStronglyMeasurable p ν :=
      (stronglyMeasurable_halfOpenFieldOrbital L _ _).aestronglyMeasurable
    change restrictCartesianSymmetricExpectation Q (halfOpenCoherentMixture L ν p)
      (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap = _ at hCoeff
    rw [← hCoeff, halfOpenCoherentMixture_weyl L ν hMeas u] at h
    exact h

end
end BoseEinstein
