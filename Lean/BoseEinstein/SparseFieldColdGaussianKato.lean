import BoseEinstein.SparseFieldColdGaussianDensity
import BoseEinstein.SparseFieldSignedCut
import BoseEinstein.SparseFieldWholePeriodSmoothing

/-! # Uniform sparse-field control of the centered Gaussian density bound -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- A single positive field strength works for every sparse set with
the given growth constants. The physical centered pairing has a uniform
factor four from the two field-weighted bridges. -/
theorem exists_ae_canonicalStaticFieldCutOneBodyDensity_attractive_le_coldPairing
    {D : ℝ≥0∞} (hD : D ≠ ∞) {ν : ℝ} (hν : ν < 1) :
    ∃ gain > (0 : ℝ),
      ∀ (b : Box) (v : Interaction) (T : Temperature) (_hZ : 0 < interactionPartitionFunction b v T)
      {m : ℕ} (split : Fin m ⊕ Fin 1 ≃ Fin b.particles)
      {ι : Type*} [Fintype ι] (z : ι → Torus b.side) {r K l ε : ℝ},
      0 < r → r ≤ K → 4 * K < b.side.val → 0 < l → l < T.val⁻¹ / 2 → l ≤ 4 * K ^ 2 →
      0 ≤ ε → ε ≤ gain → SparseTorusGrowth b.side z r K D ν →
      ∀ {f : Torus b.side → ℝ}, Measurable f → (∀ x, 0 ≤ f x) →
      (∀ x, f x ≤ (ε / r ^ 2) * sparseTorusEnvelopeReal b.side r z x) →
      let Y := canonicalStaticFieldLoopMeasure b v T f 1 univ
      ∀ᵐ x : Torus b.side ∂volume, canonicalStaticFieldCutOneBodyDensity b v T f 1 x ≤
        (b.particles : ℝ≥0∞) * Y⁻¹ * 4 * staticFieldColdOneBodyPairing b v T split l (fun x ↦ -f x) x := by
  obtain ⟨A, hA, hKato⟩ := exists_uniform_wholePeriodOneParticleFieldKernel_sparseEnvelope_le hD hν
  let gain := (1 / 2 : ℝ) / (1 + A.toReal)
  have hGain : 0 < gain := div_pos (by norm_num) (by positivity)
  refine ⟨gain, hGain, ?_⟩
  intro b v T hZ m split ι hι z r K l ε hr hrK hSide hl hShort hlK hε hεGain hGrowth f hf hf₀ hBound Y
  have hGainHalf : gain * A.toReal ≤ 1 / 2 := by
    dsimp only [gain]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + A.toReal)]
    linarith
  have hHalf : ε * A.toReal ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hεGain ENNReal.toReal_nonneg).trans hGainHalf
  have hKatoFactor : (1 - ENNReal.ofReal ε * A)⁻¹ ≤ (2 : ℝ≥0∞) := by
    rw [← inv_inv (2 : ℝ≥0∞)]
    apply ENNReal.inv_le_inv.mpr
    have hInv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hInv, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (mul_nonneg hε ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hHalf])
  have hDom (x : Torus b.side) : ENNReal.ofReal |(-f x)| ≤
      ENNReal.ofReal (ε / r ^ 2) * sparseTorusEnvelope b.side r z x := by
    rw [abs_neg, abs_of_nonneg (hf₀ x), sparseTorusEnvelope_eq_ofReal,
      ← ENNReal.ofReal_mul (div_nonneg hε (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hBound x)
  have hHeat (x y : Torus b.side) : wholePeriodOneParticleFieldKernel b.side l (fun x ↦ -f x) (x, y) ≤
      (2 : ℝ≥0∞) * freeTorusHeatKernel b.side l x y :=
    (hKato b.side z hr hrK hSide hl hlK hε hGrowth (fun x ↦ -f x) hf.neg hDom x y).trans
      (mul_le_mul' hKatoFactor le_rfl)
  have hAbs (x : Torus b.side) : |(-f x)| ≤ (ε / r ^ 2) * (Fintype.card ι : ℝ) := by
    rw [abs_neg, abs_of_nonneg (hf₀ x)]
    have hEnv : sparseTorusEnvelopeReal b.side r z x ≤ (Fintype.card ι : ℝ) := by
      unfold sparseTorusEnvelopeReal
      calc
        _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hr.le)
        _ = _ := by simp
    exact (hBound x).trans (mul_le_mul_of_nonneg_left hEnv (div_nonneg hε (sq_nonneg _)))
  have h := ae_canonicalStaticFieldCutOneBodyDensity_le_coldPairing b v T hZ split hl hShort hf.neg
    hAbs 2 (by norm_num) hHeat
  rw [show -f = fun x ↦ -f x from rfl] at h
  simpa only [canonicalStaticFieldCutOneBodyDensity_neg_eq_attractive,
    canonicalStaticFieldLoopMeasure_neg_eq_attractive, show (2 : ℝ≥0∞) * 2 = 4 by norm_num, Y] using h

end
end BoseEinstein
