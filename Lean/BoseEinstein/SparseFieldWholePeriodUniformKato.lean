import BoseEinstein.SparseFieldWholePeriodSmoothing

/-! A uniform signed-field bridge factor on the healing time window. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- A sufficiently small fixed gain gives the same factor two for every
short bridge in a field dominated by the physical sparse envelope. -/
theorem exists_uniform_wholePeriodOneParticleFieldKernel_sparseEnvelope_le_two
    {D : ℝ≥0∞} (hD : D ≠ ∞) {ν : ℝ} (hν : ν < 1) :
    ∃ gain > (0 : ℝ),
      ∀ {ι : Type*} [Fintype ι] (L : SideLength) (z : ι → Torus L) {r K ε : ℝ},
        0 < r → r ≤ K → 4 * K < L.val → 0 ≤ ε → ε ≤ gain →
        SparseTorusGrowth L z r K D ν →
        ∀ (w : Torus L → ℝ), Measurable w →
          (∀ x, |w x| ≤ (ε / r ^ 2) * sparseTorusEnvelopeReal L r z x) →
          ∀ {s : ℝ}, 0 < s → s ≤ 4 * K ^ 2 → ∀ x y,
            wholePeriodOneParticleFieldKernel L s w (x, y) ≤ 2 * freeTorusHeatKernel L s x y := by
  obtain ⟨A, hA, hBound⟩ := exists_uniform_wholePeriodOneParticleFieldKernel_sparseEnvelope_le hD hν
  let gain := (1 / 2 : ℝ) / (1 + A.toReal)
  have hGain : 0 < gain := div_pos (by norm_num) (by positivity)
  refine ⟨gain, hGain, ?_⟩
  intro ι _ L z r K ε hr hrK hSide hε hεGain hGrowth w hw hDom s hs hsK x y
  have hGainHalf : gain * A.toReal ≤ 1 / 2 := by
    dsimp only [gain]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + A.toReal)]
    linarith
  have hHalf : ε * A.toReal ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hεGain ENNReal.toReal_nonneg).trans hGainHalf
  have hFactor : (1 - ENNReal.ofReal ε * A)⁻¹ ≤ (2 : ℝ≥0∞) := by
    rw [← inv_inv (2 : ℝ≥0∞)]
    apply ENNReal.inv_le_inv.mpr
    have hInv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hInv, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (mul_nonneg hε ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hHalf])
  have hDom' (x : Torus L) : ENNReal.ofReal |w x| ≤
      ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope L r z x := by
    rw [sparseTorusEnvelope_eq_ofReal, ← ENNReal.ofReal_mul (div_nonneg hε (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hDom x)
  exact (hBound L z hr hrK hSide hs hsK hε hGrowth w hw hDom' x y).trans
    (mul_le_mul' hFactor le_rfl)

end
end BoseEinstein
