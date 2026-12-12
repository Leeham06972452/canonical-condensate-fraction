import BoseEinstein.CanonicalAnnularEnergyInputs
import BoseEinstein.CanonicalAnnularPhaseSaturation

/-! # Saturation from the actual physical energy bounds -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology
open private tendsto_volumeThenDilute_fst from BoseEinstein.CanonicalTerminalShortCycleThermodynamic

noncomputable section

theorem canonicalPhysicalQuartic_le_from_original
    {ι I : Type*} {dilute : Filter ι} {filt : Filter I} [NeBot filt]
    (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (T : ι → Temperature)
    (hρ₀ : Tendsto ρ dilute (𝓝 0)) {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in dilute, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * (scaledInverseTemperature (ρ i) (T i)) ^ (-(3 / 2 : ℝ))) dilute (𝓝 b₀))
    (hb₀ : b₀ < 1) (hb₀' : 0 ≤ b₀) (γ : I → ι × Box) (hγ : Tendsto γ filt (volumeThenDilute dilute ρ))
    (ν : Measure (ContinuousMap Position ℂ)) [IsFiniteMeasure ν]
    (hStationary : ∀ y, ν.map (recenterContinuousField y) = ν)
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (hr₁ : ∀ j, r j ≤ 1) (hr₀ : Tendsto r atTop (𝓝 0)) :
    let i (n : I) := (γ n).1
    let B (n : I) := scaledBox (hρ (i n)) (γ n).2
    let w (n : I) := v.densityDilation (hρ (i n))
    let τ (n : I) := densityDilationTemperature (hρ (i n)) (T (i n))
    ∀ (_hZ : ∀ n, 0 < interactionPartitionFunction (B n) (w n) (τ n))
      {J : (j : ℕ) → (n : I) → Finset (Fin (B n).particles) → Type*}
      (basis : ∀ j n S, HilbertBasis (J j n S) ℂ
        (Lp ℂ 2 (cutOutsideMeasure (B n) S (annularScatteringCutCube (r j))))),
    (∀ j, Tendsto (eventualCanonicalAnnularCut B w τ (hr j) (basis j)) filt
      (𝓝 (annularContinuousFieldCoherentMixture (r j) ν))) →
    Integrable (fun ψ : ContinuousMap Position ℂ ↦ ‖ψ 0‖ ^ 4) ν ∧
      (∫ ψ : ContinuousMap Position ℂ, ‖ψ 0‖ ^ 4 ∂ν) ≤ localScatteringPolynomial b₀ 1 := by
  intro i B w τ hZ J basis hs
  let u (n : I) := (ρ (i n)) ^ (1 / 3 : ℝ) * v.scatteringLength
  have hu : Tendsto u filt (𝓝 0) := by
    have hρ' := hρ₀.comp ((tendsto_volumeThenDilute_fst dilute ρ).comp hγ)
    have hPow := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hρ'
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul] using
      hPow.mul_const v.scatteringLength
  have hL : Tendsto (fun j ↦ (B j).side.val) filt atTop :=
    (tendsto_scaledBox_side_volumeThenDilute dilute ρ hρ).comp hγ
  have hU (n : I) : 0 ≤ u n := mul_nonneg (Real.rpow_nonneg (hρ (i n)).le _) v.scatteringLength_pos.le
  refine canonicalPhysicalQuartic_le_of_annular_limits B w τ hZ hL ν hStationary r hr hr₀ basis hs u
    (fun n ↦ canonicalOriginalScatteringExcess v ρ hρ T (γ n)) hu hU
    (localScatteringPolynomial_nonneg_of_thermal_le hb₀' hb₀.le)
    (fun ε hε ↦ hγ.eventually (canonicalNormalizedScatteringExcess_upper_from_original v ρ hρ T
      hρ₀ hβ₀ hβ hb hb₀ ε hε)) ?_
  intro κ hκ hκ₁
  obtain ⟨C, hC, hLower⟩ := canonicalNormalizedScatteringExcess_lower_from_original
    v ρ hρ T hρ₀ hβ₀ hβ hb hb₀ γ hγ hZ κ hκ hκ₁
  exact ⟨C, hC, fun j ↦ hLower (hr j) (hr₁ j)⟩

end
end BoseEinstein
