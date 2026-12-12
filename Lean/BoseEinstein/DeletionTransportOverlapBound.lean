import BoseEinstein.DeletionTransportLikelihood

/-!
# The normalization cost in the two-draw overlap bound

Compare the three normalized factors in the overlap integrand after removing
the cross-block exclusions. A shared label can contribute one additional
single-site normalization cost.
-/

namespace BoseEinstein

open Filter MeasureTheory

noncomputable section

/-- The exponential penalty for removing at most two exclusions per
encounter, with three affected normalizations and at most one shared label
per encounter. -/
theorem deletionOverlap_penalty_le {ε G : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (hG : 0 ≤ G) {D k I : ℕ} (hD : D ≤ 2 * I) (hk : k ≤ I) :
    ((1 - ε)⁻¹) ^ (3 * D) * (G / (1 - ε)) ^ k ≤
      Real.exp (14 * ε * (I : ℝ)) * G ^ k := by
  have hCount : 3 * D + k ≤ 7 * I := by omega
  have hCountReal : ((3 * D + k : ℕ) : ℝ) ≤ 7 * (I : ℝ) := by exact_mod_cast hCount
  have hExp : 2 * ε * ((3 * D + k : ℕ) : ℝ) ≤ 14 * ε * (I : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hCountReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε₀)]
  calc
    _ = ((1 - ε)⁻¹) ^ (3 * D + k) * G ^ k := by
      rw [div_eq_mul_inv, mul_pow, pow_add]
      ring
    _ ≤ Real.exp (2 * ε * ((3 * D + k : ℕ) : ℝ)) * G ^ k :=
      mul_le_mul_of_nonneg_right (deletionNormalizer_penalty_le_exp hε₀ hε₁ _) (pow_nonneg hG _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hExp) (pow_nonneg hG _)

/-- Integrate the comparison of the original and edge-deleted overlap
integrands. The three numerators are the reference density and the two
conditional likelihood numerators. Each normalizer is allowed to depend on
the held-fixed positions. The enlarged overlap is the independent-block
bound with one factor per changed shared label. -/
theorem integral_deletionOverlap_le_of_edgeRemoval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {a a' Z Z' : Fin 3 → Ω → ℝ} {ε G : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) (hG : 0 ≤ G)
    {D k I : ℕ} (hD : D ≤ 2 * I) (hk : k ≤ I)
    (hCompare : ∀ᵐ x ∂μ, ∀ j, 0 ≤ a j x ∧ a j x ≤ a' j x ∧
      0 < Z j x ∧ 0 < Z' j x ∧ (1 - ε) ^ D * Z' j x ≤ Z j x)
    (hInt : Integrable (fun x ↦ ∏ j, a j x / Z j x) μ)
    (hInt' : Integrable (fun x ↦ ∏ j, a' j x / Z' j x) μ)
    (hBlocks : (∫ x, ∏ j, a' j x / Z' j x ∂μ) ≤ (G / (1 - ε)) ^ k) :
    (∫ x, ∏ j, a j x / Z j x ∂μ) ≤ Real.exp (14 * ε * (I : ℝ)) * G ^ k := by
  have hε : 0 < 1 - ε := by linarith
  let A := ((1 - ε)⁻¹) ^ (3 * D)
  have hA : 0 ≤ A := pow_nonneg (inv_nonneg.mpr hε.le) _
  have hPoint : ∀ᵐ x ∂μ, (∏ j, a j x / Z j x) ≤ A * (∏ j, a' j x / Z' j x) := by
    filter_upwards [hCompare] with x hx
    have hp := deletionNormalizer_prod_ratio_le (Finset.univ : Finset (Fin 3))
      (a := fun j ↦ a j x) (a' := fun j ↦ a' j x) (Z := fun j ↦ Z j x)
      (Z' := fun j ↦ Z' j x) (θ := fun _ ↦ (1 - ε) ^ D)
      (fun j _ ↦ (hx j).1) (fun j _ ↦ (hx j).2.1)
      (fun j _ ↦ (hx j).2.2.1) (fun j _ ↦ (hx j).2.2.2.1)
      (fun _ _ ↦ pow_pos hε _) (fun j _ ↦ (hx j).2.2.2.2)
    simpa only [A, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul,
      Nat.mul_comm D 3] using hp
  calc
    _ ≤ ∫ x, A * (∏ j, a' j x / Z' j x) ∂μ := integral_mono_ae hInt (hInt'.const_mul A) hPoint
    _ = A * ∫ x, ∏ j, a' j x / Z' j x ∂μ := integral_const_mul _ _
    _ ≤ A * (G / (1 - ε)) ^ k := mul_le_mul_of_nonneg_left hBlocks hA
    _ ≤ _ := deletionOverlap_penalty_le hε₀ hε₁ hG hD hk

end
end BoseEinstein
