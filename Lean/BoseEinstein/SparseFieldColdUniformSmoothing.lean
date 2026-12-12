import BoseEinstein.SparseFieldColdSmoothingUniform
import BoseEinstein.SparseFieldBoundedColdUniformSmoothing

/-! # The dyadic smoothing estimate for both physical interactions -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal
open private continuous_sparseTorusEnvelopeReal_cold from BoseEinstein.SparseFieldBoundedColdUniformSmoothing

noncomputable section

set_option maxHeartbeats 2000000 in
/-- The same gain and smoothing constants work for the two physical
interaction models in the subperiod regime. -/
theorem exists_coldGaussianSmoothing_of_sparseEnvelope {D : ℝ≥0∞} (hD : D ≠ ∞) {ν M : ℝ}
    (hν : ν < 1) (hM : 0 ≤ M) :
    ∃ gain > (0 : ℝ), ∃ B G : ℝ, 0 ≤ B ∧ 0 ≤ G ∧
      ∀ (b : Box) (v : Interaction) (T : Temperature)
        (_hPart : ∀ j ≤ b.particles, 0 < interactionPartitionFunction (b.withParticles j) v T)
        {ι : Type*} [Fintype ι] (z : ι → Torus b.side) {r K ε μ : ℝ},
        1 ≤ K → K ^ 2 ≤ T.val⁻¹ → 4 * K < b.side.val → 0 < r → r ≤ K →
        0 ≤ ε → ε ≤ gain → 0 ≤ μ → μ * K ^ 2 ≤ M → SparseTorusGrowth b.side z r K D ν →
        let f (x : Torus b.side) := (ε / r ^ 2) * sparseTorusEnvelopeReal b.side r z x
        let q := staticFieldSectorWeight b v T f 1 μ
        let ρ (j : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q j) *
          canonicalStaticFieldCutOneBodyDensity (b.withParticles j) v T f 1 x
        ∃ t : ℝ, K ^ 2 / 4 ≤ t ∧ t ≤ K ^ 2 ∧
          ∀ j : Fin (b.particles + 1), ∃ bath : Fin 2 → Fin (b.particles + 1), ∀ᵐ x ∂volume,
            ρ j x ≤ ENNReal.ofReal B + ENNReal.ofReal G *
              ∑ k : Fin 2, ∫⁻ y, freeTorusHeatKernel b.side t x y * ρ (bath k) y := by
  obtain ⟨eH, heH, BH, GH, hBH, hGH, hHard⟩ := exists_hardSphereColdSparseGaussianBound hD hν hM
  obtain ⟨eB, heB, BB, GB, hBB, hGB, hBounded⟩ :=
    exists_boundedColdGaussianSmoothing_of_sparseEnvelope (M := M) hD hν
  refine ⟨min eH eB, lt_min heH heB, max BH BB, max GH GB,
    hBH.trans (le_max_left _ _), hGH.trans (le_max_left _ _), ?_⟩
  intro b v T hPart ι _ z r K ε μ hK hLong hSide hr hrK hε hGain hμ hμK hGrowth f q ρ
  cases v with
  | hardSphere a =>
    have hf : Continuous f := (continuous_sparseTorusEnvelopeReal_cold b.side r z).const_mul _
    have hf₀ (x : Torus b.side) : 0 ≤ f x :=
      mul_nonneg (div_nonneg hε (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
    have hμ' := (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hK))).2 hμK
    obtain ⟨t, hLo, hHi, hS⟩ := hHard b a T hPart z hK hLong hr hrK hSide hε
      (hGain.trans (min_le_left _ _)) hμ' hGrowth hf.measurable
      (Filter.Eventually.of_forall fun _ ↦ hf.continuousAt) hf₀ (fun _ ↦ le_rfl)
    refine ⟨t, hLo, hHi, fun j ↦ ?_⟩
    obtain ⟨bath, hbath⟩ := hS j
    refine ⟨bath, hbath.mono fun x hx ↦ hx.trans ?_⟩
    exact add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  | bounded w =>
    obtain ⟨t, hLo, hHi, hS⟩ := hBounded b w T hK hLong hSide hr hrK hε
      (hGain.trans (min_le_right _ _)) μ hμ hμK z hGrowth
    refine ⟨t, hLo, hHi, fun j ↦ ?_⟩
    obtain ⟨bath, hbath⟩ := hS j
    refine ⟨bath, hbath.mono fun x hx ↦ hx.trans ?_⟩
    exact add_le_add (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)

end
end BoseEinstein
