import BoseEinstein.LocalEquilibriumPhysicalProbeCharacteristic

/-! # Canonical local equilibrium from the paper's warm Weyl limit -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The stationary continuous field with an independent condensate and
thermal Gaussian noise at positive finite inverse temperature. -/
def thermalCoherentAmplitudeLaw {β : ℝ} (hβ : 0 < β) (μ : Measure ℂ) :
    Measure (ContinuousMap Position ℂ) :=
  (μ.prod (continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ))).map
    addConstantContinuousField

instance isProbabilityMeasure_thermalCoherentAmplitudeLaw {β : ℝ} (hβ : 0 < β)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (thermalCoherentAmplitudeLaw hβ μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_addConstantContinuousField.aemeasurable).mpr inferInstance

theorem thermalCoherentAmplitudeLaw_stationary {β : ℝ} (hβ : 0 < β)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (y : Position) :
    (thermalCoherentAmplitudeLaw hβ μ).map (recenterContinuousField y) =
      thermalCoherentAmplitudeLaw hβ μ :=
  measure_map_recenter_addConstantContinuousField μ _ y (continuousThermalGaussianProbability_map_recenter hβ y)

/-- The one-point intensity is the condensate second moment plus the ideal
thermal density. -/
theorem integral_sq_thermalCoherentAmplitudeLaw {β : ℝ} (hβ : 0 < β)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hμ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ)
    (x : Position) :
    Integrable (fun φ : ContinuousMap Position ℂ ↦ ‖φ x‖ ^ 2) (thermalCoherentAmplitudeLaw hβ μ) ∧
      (∫ φ : ContinuousMap Position ℂ, ‖φ x‖ ^ 2 ∂thermalCoherentAmplitudeLaw hβ μ) =
        (∫ z : ℂ, ‖z‖ ^ 2 ∂μ) + zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
  let ν : Measure (ContinuousMap Position ℂ) := continuousThermalGaussianProbability hβ
  let F (p : ℂ × ContinuousMap Position ℂ) := ‖p.1 + p.2 x‖ ^ 2
  have hν := (integral_sq_continuousThermalGaussianProbability hβ x).1
  have hX : Measurable (fun φ : ContinuousMap Position ℂ ↦ ‖φ x‖ ^ 2) :=
    (ContinuousMap.measurable_eval x).norm.pow_const 2
  have hF : Integrable F (μ.prod ν) := by
    refine (((hμ.comp_fst ν).const_mul 2).add ((hν.comp_snd μ).const_mul 2)).mono'
      (((measurable_fst.add ((ContinuousMap.measurable_eval x).comp measurable_snd)).norm.pow_const 2
        ).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖p.1 + p.2 x‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2 x‖ ^ 2
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖p.1‖ - ‖p.2 x‖)])
  have hMap := measurable_addConstantContinuousField.aemeasurable (μ := μ.prod ν)
  refine ⟨(integrable_map_measure hX.aestronglyMeasurable hMap).mpr hF, ?_⟩
  rw [thermalCoherentAmplitudeLaw, integral_map hMap hX.aestronglyMeasurable]
  change (∫ p, F p ∂μ.prod ν) = _
  rw [integral_prod F hF]
  let b := zetaThreeHalves * β ^ (-(3 / 2 : ℝ))
  have hb : 0 ≤ b := mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβ.le _)
  have hPoint (z : ℂ) : (∫ φ : ContinuousMap Position ℂ, F (z, φ) ∂ν) = ‖z‖ ^ 2 + b := by
    have heval : Measurable (fun φ : ContinuousMap Position ℂ ↦ φ x) := ContinuousMap.measurable_eval x
    have hTest : Measurable (fun u : ℂ ↦ ‖z + u‖ ^ 2) := by fun_prop
    change (∫ φ : ContinuousMap Position ℂ, ‖z + φ x‖ ^ 2 ∂ν) = _
    rw [← integral_map heval.aemeasurable hTest.aestronglyMeasurable,
      continuousThermalGaussianProbability_map_eval hβ x, integral_circularGaussian_shift_sq]
    congr 1
    change (b.toNNReal : ℝ) = b
    rw [Real.toNNReal_of_nonneg hb]
    rfl
  simp_rw [hPoint]
  rw [integral_add hμ (integrable_const b), integral_const, probReal_univ, one_smul]

/-- The physical canonical sharp-cut states converge to the warm coherent
mixture, whose condensate second moment is the limiting density minus
the ideal thermal density. -/
theorem canonicalLocalEquilibrium_warm_of_smooth_weyl
    {ι : Type*} {l : Filter ι} [NeBot l] {β : ℝ} (hβ : 0 < β) (L : SideLength)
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
        (𝓝 (localEquilibriumWeylCoefficient μ (continuumThermalWeylCovariance β) (terminalProbeSpatial f)))) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂P i) < ε) →
    Tendsto S l (𝓝 (halfOpenCoherentMixture L (thermalCoherentAmplitudeLaw hβ μ) p)) ∧
      (∫ z : ℂ, ‖z‖ ^ 2 ∂μ) = d - zetaThreeHalves * β ^ (-(3 / 2 : ℝ)) := by
  intro Q S P p hW hTail
  let ν := thermalCoherentAmplitudeLaw hβ μ
  have hMom := integral_sq_thermalCoherentAmplitudeLaw hβ μ hμ 0
  have hState := canonicalLocalEquilibrium_stationary_limit_of_dense_weyl L b v T hSub B hZ hC
    hDensity hBulk hDensLim ν (thermalCoherentAmplitudeLaw_stationary hβ μ) hMom.1
    (dense_terminalCubeSmoothProbes L) ?_ hTail
  · exact ⟨hState.1, by linarith [hState.2, hMom.2]⟩
  · rintro u ⟨f, hRep, hCompact, hSmooth, hSupport⟩
    have h := hW u f hRep hCompact hSmooth hSupport
    have hCoeff := halfOpenCoherentMixture_weyl_eq_localEquilibriumWeylCoefficient
      hβ L u hSmooth hCompact hRep hSupport μ
    have hMeas : AEStronglyMeasurable p ν :=
      (stronglyMeasurable_halfOpenFieldOrbital L _ _).aestronglyMeasurable
    change restrictCartesianSymmetricExpectation Q (halfOpenCoherentMixture L ν p)
      (cartesianHalfOpenWeyl L u).toLinearIsometry.toContinuousLinearMap = _ at hCoeff
    rw [← hCoeff, halfOpenCoherentMixture_weyl L ν hMeas u] at h
    exact h

end
end BoseEinstein
