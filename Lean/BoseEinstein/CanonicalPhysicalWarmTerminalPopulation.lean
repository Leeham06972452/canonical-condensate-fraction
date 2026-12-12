import BoseEinstein.CanonicalPhysicalWarmNumberLimit
import BoseEinstein.CanonicalWarmTerminalGaussianField
import BoseEinstein.CanonicalTerminalGaussianCountLimit

/-! # Terminal count concentration of the actual warm canonical gas -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped NNReal Topology
open private cartesianCutVolume measurable_coherentCountWeight from BoseEinstein.CanonicalTerminalCoherentProjection

noncomputable section

theorem cartesianCoherentCountMixture_thermalCoherentAmplitudeLaw {β : ℝ} (hβ : 0 < β)
    (Q : Set (Fin 3 → ℝ)) [IsFiniteMeasure (cartesianCutVolume Q)] (μ : Measure ℂ) :
    cartesianCoherentCountMixture Q (thermalCoherentAmplitudeLaw hβ μ) localContinuousFieldCartesian =
      cartesianCoherentCountMixture Q (μ.prod (continuousThermalGaussianProbability hβ : Measure (ContinuousMap Position ℂ)))
        terminalDisplacedField := by
  apply Measure.ext_of_singleton
  intro k
  simp only [cartesianCoherentCountMixture_apply, thermalCoherentAmplitudeLaw]
  rw [lintegral_map (measurable_coherentCountWeight measurable_localContinuousFieldCartesian k)
    measurable_addConstantContinuousField]
  rfl

set_option maxHeartbeats 1500000 in
/-- The actual warm rounded terminal count per unit volume converges to
one in mean absolute deviation after taking the target terminal width to
infinity, with the thermodynamic and dilute limits first. -/
theorem belowCriticalWarmTerminalPopulationDeviation_from_physical
    {ι σ : Type*} {dilute : Filter ι} [NeBot dilute] {lScale : Filter σ}
    (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) dilute (𝓝 θ)) (A : σ → SideLength) :
    let B (p : ι × Box) := scaledBox (hρ p.1) p.2
    ∀ (m n : σ → ι × Box → ℕ) (_hm : ∀ s p, 0 < m s p) (_hn : ∀ s p, 0 < n s p)
      (site : ∀ s p, Fin 3 → Fin (m s p)) (cell : ∀ s p, Fin 3 → Fin (n s p))
      (trim : σ → ι × Box → ℝ) (_hTrim : ∀ s p, 0 ≤ trim s p) (_hTrim₁ : ∀ s p, trim s p < 1 / 2),
    (∀ s, Tendsto (fun p ↦ torusTerminalCubeWidth (B p).side (m s p) (n s p) (trim s p))
      (volumeThenDilute dilute ρ) (𝓝 ((A s).val))) →
    Tendsto (fun s ↦ (A s).val ^ 3) lScale atTop →
    ∃ Δ : σ → ℝ, Tendsto Δ lScale (𝓝 0) ∧ ∀ s, Tendsto (fun p ↦ ∫ ω,
      |canonicalTerminalCount (B p) (torusTerminalCube (B p).side (site s p) (trim s p) (cell s p))
        (fun _ ↦ univ) ω / torusTerminalCubeWidth (B p).side (m s p) (n s p) (trim s p) ^ 3 - 1|
        ∂canonicalLoopMeasure (B p) (v.densityDilation (hρ p.1)) (densityDilationTemperature (hρ p.1) (T p.1)))
      (volumeThenDilute dilute ρ) (𝓝 (Δ s)) := by
  intro B m n hm hn site cell trim hTrim hTrim₁ hWidth hLarge
  let F := volumeThenDilute dilute ρ
  let w (p : ι × Box) := v.densityDilation (hρ p.1)
  let τ (p : ι × Box) := densityDilationTemperature (hρ p.1) (T p.1)
  let C := {p : ι × Box | 0 < interactionPartitionFunction (B p) (w p) (τ p)}
  let i : C → ι × Box := Subtype.val
  have hC : range i ∈ F := by
    rw [show range i = C from Subtype.range_coe]
    exact eventually_scaledBox_partition_pos_volumeThenDilute v ρ hρ T hρ₀
  have hI : Tendsto i (comap i F) F := tendsto_comap
  let βlim := (4 * Real.pi) / (idealTemperature 1 * θ)
  have hβlim : 0 < βlim := div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos (idealTemperature_pos one_pos) hθ)
  let r := Real.sqrt (1 - θ ^ (3 / 2 : ℝ))
  let b := (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ))).toNNReal
  have hb : (b : ℝ) = θ ^ (3 / 2 : ℝ) := by
    have hBeta := (tendsto_inverseTemperatures_of_reducedTemperature ρ T hρ hθ hWarm).2
    have hVar := (((Real.continuousAt_rpow_const βlim (-(3 / 2 : ℝ)) (Or.inl hβlim.ne')).tendsto.comp hBeta).const_mul
      zetaThreeHalves)
    change Tendsto (fun i ↦ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ))) dilute
      (𝓝 (zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)))) at hVar
    rw [Real.coe_toNNReal _ (mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβlim.le _))]
    exact tendsto_nhds_unique hVar (tendsto_idealDensities_of_reducedTemperature ρ T hρ hWarm).1
  have hMass : r ^ 2 + (b : ℝ) = 1 := by
    rw [hb, show r ^ 2 = 1 - θ ^ (3 / 2 : ℝ) from
      Real.sq_sqrt (sub_nonneg.mpr (Real.rpow_lt_one hθ.le hθ₁ (by norm_num : (0 : ℝ) < 3 / 2)).le)]
    ring
  have hDensity := (tendsto_scaledBox_density_volumeThenDilute dilute ρ hρ).comp hI
  have hG := continuousThermalGaussianProbability_terminalGaussianField hβlim
  have hNorm (x : Fin 3 → ℝ) : ‖terminalThermalTwoPoint βlim x‖ ≤ (b : ℝ) := by
    simp only [b, Real.coe_toNNReal _ (mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβlim.le _))]
    exact norm_terminalThermalTwoPoint_le hβlim x
  have hLaw (s : σ) (j : ℕ) := by
    have : IsFiniteMeasure (cartesianCutVolume (localHalfOpenCube 0 (A s).val)) := ⟨by
      rw [cartesianCutVolume, Measure.restrict_apply_univ]
      exact (measure_mono (localHalfOpenCube_subset_closedCube _ _)).trans_lt
        (isCompact_localClosedCube 0 (A s).val).measure_lt_top⟩
    have hx := belowCriticalWarmRoundedNumberLimit_from_physical v ρ T hρ hρ₀ hθ hθ₁ hWarm (A s) j
      (m s) (n s) (hm s) (hn s) (site s) (cell s) (trim s) (hTrim s) (hTrim₁ s) (hWidth s)
    rw [cartesianCoherentCountMixture_thermalCoherentAmplitudeLaw] at hx
    exact hx.comp hI
  rw [← hMass] at hDensity
  obtain ⟨Δ, hΔ, h⟩ := tendsto_canonicalTerminalTotalCount_cube_successive_of_gaussianField
    (B ∘ i) (w ∘ i) (τ ∘ i) (fun p ↦ p.property) (fun s ↦ m s ∘ i) (fun s ↦ n s ∘ i)
    (fun s p ↦ hm s (i p)) (fun s p ↦ hn s (i p)) (fun s p ↦ site s (i p)) (fun s p ↦ cell s (i p))
    (fun s p ↦ trim s (i p)) (fun s p ↦ hTrim s (i p)) (fun s p ↦ hTrim₁ s (i p))
    (fun s ↦ (A s).property) (fun s ↦ (hWidth s).comp hI) hLarge hG r
    (continuous_terminalThermalTwoPoint hβlim).measurable hNorm (tendsto_terminalThermalTwoPoint βlim) hDensity hLaw
  exact ⟨Δ, hΔ, fun s ↦ by
    have hS := h s
    rw [hMass] at hS
    change Tendsto _ F _
    rw [← map_comap_of_mem hC, tendsto_map'_iff]
    exact hS⟩

end
end BoseEinstein
