import BoseEinstein.CanonicalAnnularSaturation

/-! # Annular local states along a weak Husimi subsequence -/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

theorem canonicalAnnular_warm_of_weakLowField {I : Type*} {filt : Filter I} [NeBot filt]
    (b : I → Box) (v : I → Interaction) (τ : I → Temperature)
    (hZ : ∀ n, 0 < interactionPartitionFunction (b n) (v n) (τ n))
    {β m r P : I → ℝ} {β₀ βlim ρ C : ℝ} (h₀ : 0 < β₀) (hβlim : 0 < βlim) (hC : 0 ≤ C)
    (hL : Tendsto (fun n ↦ (b n).side.val) filt atTop) (hβ : Tendsto β filt (𝓝 βlim))
    (hβ₀ : ∀ᶠ n in filt, β₀ ≤ β n) (hm : ∀ n, 0 < m n) (hm₀ : Tendsto m filt (𝓝 0))
    (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r filt (𝓝 0)) (hP : Tendsto P filt atTop)
    (hrP : ∀ᶠ n in filt, r n ≤ P n) (hρ : Tendsto (fun n ↦ (b n).density) filt (𝓝 ρ))
    (hBulk : ∀ᶠ n in filt, (2 * canonicalFreeEnergy (b n) (v n) (τ n) -
      canonicalFreeEnergy (b n) (v n) (doubleTemperature (τ n))) / (b n).volume ≤ C)
    (μ : ProbabilityMeasure ℂ) (hμ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (μ : Measure ℂ))
    {a : ℝ} (ha : 0 < a) {J : (n : I) → Finset (Fin (b n).particles) → Type*}
    (B : ∀ n S, HilbertBasis (J n S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b n) S (annularScatteringCutCube a)))) :
    let s (n : I) := canonicalPhysicalSectorTrial (b n) (v n) (τ n) (hZ n)
    Tendsto (fun n ↦ (ENNReal.ofReal ((s n).asFockTrial.idealEntropyDefect
      (idealModeGap (b n).side (β n) (m n)))).toReal / ((b n).volume * r n ^ 2)) filt (𝓝 0) →
    Tendsto (fun n ↦ (s n).husimiLowFieldProbability (weylLowModes (b n).side (r n))
      (thermalAnnulusModes (b n).side (r n) (P n))) filt (𝓝 μ) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ n in filt, (∫ k, numberTail M k ∂canonicalTerminalNumberLaw
      (b n) (v n) (τ n) (localTorusPositionLift (b n).side ⁻¹' annularScatteringCutCube a)) < ε) →
    Tendsto (eventualCanonicalAnnularCut b v τ ha B) filt
      (𝓝 (annularContinuousFieldCoherentMixture a (thermalCoherentAmplitudeLaw hβlim μ))) ∧
      (∫ z : ℂ, ‖z‖ ^ 2 ∂(μ : Measure ℂ)) = ρ - zetaThreeHalves * βlim ^ (-(3 / 2 : ℝ)) := by
  intro s hD hWeak hTail
  let A := annularScatteringCutSide ha
  let Q := {n : I | A.val ≤ (b n).side.val}
  let k : Q → I := Subtype.val
  have hQ : range k ∈ filt := by
    rw [show range k = Q from Subtype.range_coe]
    exact hL.eventually_ge_atTop A.val
  have : NeBot (comap k filt) := (inferInstance : NeBot filt).comap_of_range_mem hQ
  have hK : Tendsto k (comap k filt) filt := tendsto_comap
  have hChunk := canonicalLocalEquilibrium_warm_of_weakLowField A (b ∘ k) (v ∘ k) (τ ∘ k)
      (fun n ↦ localHalfOpenCube_subset_of_le n.property) (fun n ↦ B (k n)) (fun n ↦ hZ (k n))
      h₀ hβlim hC (hL.comp hK) (hβ.comp hK) (hK.eventually hβ₀)
      (fun n ↦ hm (k n)) (hm₀.comp hK) (fun n ↦ hr (k n)) (hr₀.comp hK)
      (hP.comp hK) (hK.eventually hrP) (hρ.comp hK) (hK.eventually hBulk) μ hμ
      (hD.comp hK) (hWeak.comp hK) (fun ε hε ↦ by
        obtain ⟨M, hM⟩ := hTail ε hε
        exact ⟨M, hK.eventually hM⟩)
  exact ⟨tendsto_eventualCanonicalAnnularCut b v τ hL ha B _ hChunk.1, hChunk.2⟩

theorem canonicalAnnular_cold_of_weakLowField {I : Type*} {filt : Filter I} [NeBot filt]
    (b : I → Box) (v : I → Interaction) (τ : I → Temperature)
    (hZ : ∀ n, 0 < interactionPartitionFunction (b n) (v n) (τ n))
    {β m r P : I → ℝ} {ρ C : ℝ} (hC : 0 ≤ C)
    (hL : Tendsto (fun n ↦ (b n).side.val) filt atTop) (hβ : Tendsto β filt atTop)
    (hm : ∀ n, 0 < m n) (hm₀ : Tendsto m filt (𝓝 0))
    (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r filt (𝓝 0)) (hP : Tendsto P filt atTop)
    (hrP : ∀ᶠ n in filt, r n ≤ P n) (hρ : Tendsto (fun n ↦ (b n).density) filt (𝓝 ρ))
    (hBulk : ∀ᶠ n in filt, (2 * canonicalFreeEnergy (b n) (v n) (τ n) -
      canonicalFreeEnergy (b n) (v n) (doubleTemperature (τ n))) / (b n).volume ≤ C)
    (μ : ProbabilityMeasure ℂ) (hμ : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (μ : Measure ℂ))
    {a : ℝ} (ha : 0 < a) {J : (n : I) → Finset (Fin (b n).particles) → Type*}
    (B : ∀ n S, HilbertBasis (J n S) ℂ (Lp ℂ 2 (cutOutsideMeasure (b n) S (annularScatteringCutCube a)))) :
    let s (n : I) := canonicalPhysicalSectorTrial (b n) (v n) (τ n) (hZ n)
    Tendsto (fun n ↦ (ENNReal.ofReal ((s n).asFockTrial.idealEntropyDefect
      (idealModeGap (b n).side (β n) (m n)))).toReal / ((b n).volume * r n ^ 2)) filt (𝓝 0) →
    Tendsto (fun n ↦ (s n).husimiLowFieldProbability (weylLowModes (b n).side (r n))
      (thermalAnnulusModes (b n).side (r n) (P n))) filt (𝓝 μ) →
    (∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ᶠ n in filt, (∫ k, numberTail M k ∂canonicalTerminalNumberLaw
      (b n) (v n) (τ n) (localTorusPositionLift (b n).side ⁻¹' annularScatteringCutCube a)) < ε) →
    Tendsto (eventualCanonicalAnnularCut b v τ ha B) filt
      (𝓝 (annularContinuousFieldCoherentMixture a (coldCoherentAmplitudeLaw μ))) ∧
      (∫ z : ℂ, ‖z‖ ^ 2 ∂(μ : Measure ℂ)) = ρ := by
  intro s hD hWeak hTail
  let A := annularScatteringCutSide ha
  let Q := {n : I | A.val ≤ (b n).side.val}
  let k : Q → I := Subtype.val
  have hQ : range k ∈ filt := by
    rw [show range k = Q from Subtype.range_coe]
    exact hL.eventually_ge_atTop A.val
  have : NeBot (comap k filt) := (inferInstance : NeBot filt).comap_of_range_mem hQ
  have hK : Tendsto k (comap k filt) filt := tendsto_comap
  have hChunk := canonicalLocalEquilibrium_cold_of_weakLowField A (b ∘ k) (v ∘ k) (τ ∘ k)
      (fun n ↦ localHalfOpenCube_subset_of_le n.property) (fun n ↦ B (k n)) (fun n ↦ hZ (k n))
      hC (hL.comp hK) (hβ.comp hK) (fun n ↦ hm (k n)) (hm₀.comp hK)
      (fun n ↦ hr (k n)) (hr₀.comp hK) (hP.comp hK) (hK.eventually hrP)
      (hρ.comp hK) (hK.eventually hBulk) μ hμ (hD.comp hK) (hWeak.comp hK) (fun ε hε ↦ by
        obtain ⟨M, hM⟩ := hTail ε hε
        exact ⟨M, hK.eventually hM⟩)
  exact ⟨tendsto_eventualCanonicalAnnularCut b v τ hL ha B _ hChunk.1, hChunk.2⟩

end
end BoseEinstein
