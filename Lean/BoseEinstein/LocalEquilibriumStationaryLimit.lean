import BoseEinstein.LocalEquilibriumCoherentState
import BoseEinstein.LocalEquilibriumDensityReadout
import BoseEinstein.LocalEquilibriumTranslatedAmplitude

/-! # Physical local-state and density identification for a stationary field -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
open private cartesianCutVolume from BoseEinstein.CanonicalTerminalCoherentProjection
open private finite_cutNeumannCell from BoseEinstein.CanonicalTerminalNeumannColumns

noncomputable section

abbrev LocalContinuousField := ContinuousMap Position ℂ

/-- A continuous field expressed in the Cartesian coordinates of the cut. -/
def localContinuousFieldCartesian (φ : LocalContinuousField) (x : Fin 3 → ℝ) : ℂ :=
  φ (WithLp.toLp 2 x)

theorem measurable_localContinuousFieldCartesian :
    Measurable (fun p : LocalContinuousField × (Fin 3 → ℝ) ↦
      localContinuousFieldCartesian p.1 p.2) := by
  have h : Continuous (fun p : LocalContinuousField × Position ↦ p.1 p.2) := by fun_prop
  exact h.measurable.comp (measurable_fst.prodMk
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp measurable_snd))

theorem integrable_sq_localContinuousFieldCartesian (L : SideLength) (φ : LocalContinuousField) :
    Integrable (fun x ↦ ‖localContinuousFieldCartesian φ x‖ ^ 2)
      (cartesianCutVolume (localHalfOpenCube 0 L.val)) := by
  have h := φ.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ))
  exact (h.norm.pow 2).continuousOn.integrableOn_compact (isCompact_localClosedCube 0 L.val)
    |>.mono_set (localHalfOpenCube_subset_closedCube 0 L.val)

/-- All spatial points of a stationary continuous field have the same square
moment as the origin. -/
theorem integral_sq_localContinuousField_eq_origin (μ : Measure LocalContinuousField)
    (hStationary : ∀ y, μ.map (recenterContinuousField y) = μ)
    (hOrigin : Integrable (fun φ : LocalContinuousField ↦ ‖φ 0‖ ^ 2) μ) (x : Position) :
    Integrable (fun φ : LocalContinuousField ↦ ‖φ x‖ ^ 2) μ ∧
      (∫ φ : LocalContinuousField, ‖φ x‖ ^ 2 ∂μ) =
        ∫ φ : LocalContinuousField, ‖φ 0‖ ^ 2 ∂μ := by
  let F (φ : LocalContinuousField) := ‖φ 0‖ ^ 2
  have hm : MeasurePreserving (recenterContinuousField x) μ μ :=
    ⟨measurable_recenterContinuousField x, hStationary x⟩
  have hF (φ : LocalContinuousField) : (F ∘ recenterContinuousField x) φ = ‖φ x‖ ^ 2 := by
    simp [F, recenterContinuousField]
  rw [← funext hF]
  refine ⟨hm.integrable_comp_of_integrable hOrigin, ?_⟩
  have hMeas : AEStronglyMeasurable F (μ.map (recenterContinuousField x)) := by
    rw [hm.map_eq]
    exact hOrigin.aestronglyMeasurable
  change (∫ φ, F (recenterContinuousField x φ) ∂μ) = ∫ φ, F φ ∂μ
  rw [← integral_map hm.measurable.aemeasurable hMeas, hm.map_eq]

/-- Dense physical Weyl convergence, the Neumann compactness caps and
uniform local number tails identify both the coherent local state and its
one-point intensity in the physical canonical family. -/
theorem canonicalLocalEquilibrium_stationary_limit_of_dense_weyl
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
    (μ : Measure LocalContinuousField) [IsProbabilityMeasure μ]
    (hStationary : ∀ y, μ.map (recenterContinuousField y) = μ)
    (hOrigin : Integrable (fun φ : LocalContinuousField ↦ ‖φ 0‖ ^ 2) μ)
    {D : Set (CartesianCutOrbital (cartesianTerminalCube L.val))} (hD : Dense D) :
    let Q := localHalfOpenCube 0 L.val
    let S (i : ι) := canonicalCartesianCutExpectation (b i) (measurableSet_localHalfOpenCube 0 L.val)
      (hSub i) (B i) (v i) (T i)
    let orbital := halfOpenFieldOrbital L measurable_localContinuousFieldCartesian
      (integrable_sq_localContinuousFieldCartesian L)
    let P (i : ι) := canonicalTerminalNumberLaw (b i) (v i) (T i) (localTorusPositionLift (b i).side ⁻¹' Q)
    (∀ z ∈ D, Tendsto (fun i ↦ restrictCartesianSymmetricExpectation Q (S i)
        (cartesianHalfOpenWeyl L z).toLinearIsometry.toContinuousLinearMap) l
        (𝓝 (Complex.exp (-⟪z, z⟫_ℂ / 2) *
          ∫ φ, Complex.exp (⟪orbital φ, z⟫_ℂ - ⟪z, orbital φ⟫_ℂ) ∂μ))) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ i in l, (∫ n, numberTail M n ∂P i) < ε) →
    Tendsto S l (𝓝 (halfOpenCoherentMixture L μ orbital)) ∧
      (∫ φ : LocalContinuousField, ‖φ 0‖ ^ 2 ∂μ) = d := by
  intro Q S orbital P hW hTail
  have hφ := measurable_localContinuousFieldCartesian
  have h₂ := integrable_sq_localContinuousFieldCartesian L
  let ω := halfOpenCoherentMixture L μ orbital
  have hMeas := stronglyMeasurable_halfOpenFieldOrbital L hφ h₂
  have hState : Tendsto S l (𝓝 ω) :=
    tendsto_canonicalCartesianCutExpectation_of_dense_halfOpenWeyl L b v T hSub B
      (.of_forall hZ) hC hDensity hBulk μ hMeas.aestronglyMeasurable hD hW
  refine ⟨hState, ?_⟩
  have hInt := integrable_cartesianCoherentFock_expectation Q μ hφ h₂
  have hLaw (k : ℕ) : Tendsto (fun i ↦ (P i).real {k}) l
      (𝓝 ((cartesianCoherentCountMixture Q μ localContinuousFieldCartesian).real {k})) := by
    have h := tendsto_canonicalTerminalNumberLaw_fixed_of_state
      (measurableSet_localHalfOpenCube 0 L.val) b v T hZ hSub
      (fun i S ↦ physicalCutNeumannBasis (b i) S 0 L.property) B ω hState k
    change Tendsto (fun i ↦ (P i).real {k}) l
      (𝓝 ((halfOpenCoherentMixture L μ
        (halfOpenFieldOrbital L hφ h₂) (cartesianCutNumberProjection Q k)).re)) at h
    rw [halfOpenCoherentMixture_eq_spatial L hφ h₂ μ,
      cartesianCoherentCountMixture_eq_integral_projection μ hφ h₂ k hInt] at h
    exact h
  have hPoint (x : Fin 3 → ℝ) := integral_sq_localContinuousField_eq_origin μ
    hStationary hOrigin (WithLp.toLp 2 x)
  exact canonicalLocalEquilibrium_pointIntensity_eq_density L.property b v T hSub hZ
    hDensLim μ hφ h₂ hPoint hLaw hTail

end
end BoseEinstein
