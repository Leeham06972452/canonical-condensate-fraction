import BoseEinstein.SparseFieldColdUniformSmoothing
import BoseEinstein.SparseFieldWholePeriodUniformSmoothing
import BoseEinstein.SparseFieldSignedCut

/-! # One Gaussian density bound across both healing-clock regimes -/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal
open private continuous_sparseTorusEnvelopeReal_cold from BoseEinstein.SparseFieldBoundedColdUniformSmoothing

noncomputable section

theorem staticFieldSectorWeight_neg_eq_attractive (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (μ : ℝ) :
    staticFieldSectorWeight b v T (fun x ↦ -f x) (-1) μ =
      staticFieldSectorWeight b v T f 1 μ := by
  funext j
  simp only [staticFieldSectorWeight, staticFieldMaxSectorRatio, staticFieldSectorRatio,
    canonicalStaticFieldLoopMeasure_neg_eq_attractive]

set_option maxHeartbeats 2400000 in
/-- The true attractive max-normalized density has a uniform healing-scale
smoothing estimate in either clock regime, with one gain fixed in advance. -/
theorem exists_coldSparseGaussianBound_allRegimes {D : ℝ≥0∞} (hD : D ≠ ∞) {ν M : ℝ}
    (hν : ν < 1) (hM : 0 ≤ M) :
    ∃ gain > (0 : ℝ), ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      ∀ (b : Box) (v : Interaction) (T : Temperature)
        (_hPart : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T)
        {ι : Type*} [Fintype ι] (z : ι → Torus b.side) {r K ε μ : ℝ},
        1 ≤ K → 1 ≤ T.val⁻¹ → 4 * K < b.side.val → 0 < r → r ≤ K →
        0 ≤ ε → ε ≤ gain → 0 ≤ μ → μ * K ^ 2 ≤ M → SparseTorusGrowth b.side z r K D ν →
        let f (x : Torus b.side) := (ε / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
        let q := staticFieldSectorWeight b v T f 1 μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f 1 x
        ∃ t : ℝ, K ^ 2 / 4 ≤ t ∧ t ≤ K ^ 2 ∧
          ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
            ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
              ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side t x y * ρ (bath k) y := by
  obtain ⟨eD, heD, BD, GD, hBD, hGD, hDyadic⟩ := exists_coldGaussianSmoothing_of_sparseEnvelope hD hν hM
  obtain ⟨eW, heW, BW, GW, hBW, hGW, hWhole⟩ := exists_wholePeriodSparseGaussianBound (M := M) hD hν
  refine ⟨min eD eW, lt_min heD heW, max BD BW, max GD GW,
    hBD.trans (le_max_left _ _), hGD.trans (le_max_left _ _), ?_⟩
  intro b v T hPart ι _ z r K ε μ hK hβ hSide hr hrK hε hGain hμ hμK hGrowth f q ρ
  by_cases hClock : K ^ 2 ≤ T.val⁻¹
  · obtain ⟨t, hLo, hHi, hS⟩ := hDyadic b v T hPart z hK hClock hSide hr hrK hε
      (hGain.trans (min_le_left _ _)) hμ hμK hGrowth
    refine ⟨t, hLo, hHi, fun j ↦ ?_⟩
    obtain ⟨bath, hbath⟩ := hS j
    refine ⟨bath, hbath.mono fun x hx ↦ hx.trans ?_⟩
    exact add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  · have hZ : 0 < interactionPartitionFunction b v T := by
      have hSame : b.withParticles b.particles = b := by cases b; rfl
      simpa only [hSame] using hPart b.particles le_rfl
    have hf : Continuous f := (continuous_sparseTorusEnvelopeReal_cold b.side r z).const_mul _
    have hf₀ (x : Torus b.side) : 0 ≤ f x :=
      mul_nonneg (div_nonneg hε (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
    let w (x : Torus b.side) := -f x
    have hw : Measurable w := hf.measurable.neg
    have hwB (x : Torus b.side) : |w x| ≤ (ε / r ^ 2) * sparseTorusEnvelopeReal b.side r z x := by
      change |(-f x)| ≤ f x
      rw [abs_neg, abs_of_nonneg (hf₀ x)]
    obtain ⟨t, hLo, hHi, hS⟩ := hWhole b v T hZ z hβ (le_of_not_ge hClock) hSide hr hrK hε
      (hGain.trans (min_le_right _ _)) hμ hμK hGrowth w hw hwB
    have hWeight : staticFieldSectorWeight b v T w (-1) μ = q :=
      staticFieldSectorWeight_neg_eq_attractive b v T f μ
    have hDensity (j : Fin (b.particles + 1)) :
        canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T w (-1) =
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f 1 :=
      canonicalStaticFieldCutOneBodyDensity_neg_eq_attractive (b.withParticles j) v T f
    refine ⟨t, (by nlinarith only [sq_nonneg K, hLo]), hHi, fun j ↦ ?_⟩
    obtain ⟨bath, hbath⟩ := hS j
    simp only [hWeight, hDensity] at hbath
    refine ⟨bath, hbath.mono fun x hx ↦ hx.trans ?_⟩
    exact add_le_add (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)

end
end BoseEinstein
