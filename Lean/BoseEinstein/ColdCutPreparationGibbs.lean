import BoseEinstein.ColdCutPreparationMatrix
import BoseEinstein.CountableQuantumPOVM
import BoseEinstein.Gibbs

/-! # Spectral Gibbs free energy of the positively tilted cut preparation -/

namespace BoseEinstein

open MeasureTheory Set
open scoped InnerProductSpace
open private hilbertBasis_hasSum_normSq from BoseEinstein.CountableQuantumPOVM

noncomputable section

variable {Ω H I J : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1500000 in
/-- Entropy contraction for normalized columns bounds input-side Gibbs free energy by the
logarithmic preparation cost. -/
theorem preparation_gibbsFreeEnergy_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Ω → H) (hφ : AEStronglyMeasurable φ μ) (hφNorm : ∀ᵐ x ∂μ, ‖φ x‖ ≤ 1)
    (A : Ω → ℝ) (hA : Measurable A) (hAInt : Integrable A μ)
    (e : I → H) (f : HilbertBasis J ℂ H) (he : Orthonormal ℂ e)
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (hR : HasSum r 1)
    (hEntropy : Summable (fun i ↦ r i * Real.log (r i)))
    (T : Temperature) (E : J → ℝ) {Z Z' : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z')
    (hEnergy : Summable (fun p : I × J ↦ r p.1 * Complex.normSq ⟪f p.2, e p.1⟫_ℂ * E p.2))
    (hPrepareP : ∀ V : H →L[ℂ] H,
      Integrable (fun x ↦ (⟪φ x, V (φ x)⟫_ℂ).re) μ ∧
        (∫ x, (⟪φ x, V (φ x)⟫_ℂ).re ∂μ) = ∑' i, r i * (⟪e i, V (e i)⟫_ℂ).re)
    (hPrepareQ : ∀ V : H →L[ℂ] H,
      Integrable (fun x ↦ (Z' * Real.exp (-A x)) * (⟪φ x, V (φ x)⟫_ℂ).re) μ ∧
        (∫ x, (Z' * Real.exp (-A x)) * (⟪φ x, V (φ x)⟫_ℂ).re ∂μ) =
          ∑' j, (boltzmannWeight E T j / Z) * (⟪f j, V (f j)⟫_ℂ).re) :
    (∑' p : I × J, r p.1 * Complex.normSq ⟪f p.2, e p.1⟫_ℂ * E p.2) +
        T.val * (∑' i, r i * Real.log (r i)) + T.val * Real.log Z ≤
      T.val * ((∫ x, A x ∂μ) - Real.log Z') := by
  let a (x : Ω) := Z' * Real.exp (-A x)
  let s (j : J) := boltzmannWeight E T j / Z
  let v (p : I × J) := Complex.normSq ⟪f p.2, e p.1⟫_ℂ
  let w (p : I × J) := r p.1 * v p
  let H₁ (p : I × J) := w p * Real.log (r p.1)
  let H₂ (p : I × J) := w p * E p.2
  have ha : Measurable a := hA.neg.exp.const_mul _
  have ha₀ (x : Ω) : 0 < a x := mul_pos hZ' (Real.exp_pos _)
  have hs (j : J) : 0 < s j := div_pos (boltzmannWeight_pos E T j) hZ
  have hLoga (x : Ω) : Real.log (a x) = Real.log Z' - A x := by
    rw [show a x = Z' * Real.exp (-A x) from rfl, Real.log_mul hZ'.ne' (Real.exp_ne_zero _), Real.log_exp, sub_eq_add_neg]
  have hLogs (j : J) : Real.log (s j) = -(E j / T.val) - Real.log Z := by
    rw [show s j = boltzmannWeight E T j / Z from rfl,
      Real.log_div (boltzmannWeight_pos E T j).ne' hZ.ne', boltzmannWeight, Real.log_exp, neg_div]
  have hV (i : I) : HasSum (fun j ↦ v (i, j)) 1 := by
    simpa only [v, he.norm_eq_one, one_pow] using hilbertBasis_hasSum_normSq f (e i)
  have hRow (i : I) : HasSum (fun j ↦ w (i, j)) (r i) := by
    simpa only [w, mul_one] using (hV i).mul_left (r i)
  have hW : Summable w := (summable_prod_of_nonneg (fun p ↦ mul_nonneg (hr p.1).le (Complex.normSq_nonneg _))).mpr
    ⟨fun i ↦ (hRow i).summable, hR.summable.congr (fun i ↦ (hRow i).tsum_eq.symm)⟩
  have hW₁ : (∑' p, w p) = 1 := by
    rw [hW.tsum_prod, ← hR.tsum_eq]
    exact tsum_congr (fun i ↦ (hRow i).tsum_eq)
  have hH₁Row (i : I) : HasSum (fun j ↦ H₁ (i, j)) (r i * Real.log (r i)) :=
    (hRow i).mul_right _
  have hH₁NormRow (i : I) : HasSum (fun j ↦ ‖H₁ (i, j)‖) ‖r i * Real.log (r i)‖ := by
    have h := (hV i).mul_left ‖r i * Real.log (r i)‖
    rw [mul_one] at h
    refine h.congr_fun (fun j ↦ ?_)
    change ‖r i * v (i, j) * Real.log (r i)‖ = ‖r i * Real.log (r i)‖ * v (i, j)
    rw [mul_right_comm (r i), norm_mul, Real.norm_of_nonneg (Complex.normSq_nonneg _)]
  have hH₁ : Summable H₁ := Summable.of_norm <|
    (summable_prod_of_nonneg (fun p ↦ norm_nonneg (H₁ p))).mpr
      ⟨fun i ↦ (hH₁NormRow i).summable, hEntropy.norm.congr (fun i ↦ (hH₁NormRow i).tsum_eq.symm)⟩
  have hH₁Sum : (∑' p, H₁ p) = ∑' i, r i * Real.log (r i) := by
    rw [hH₁.tsum_prod]
    exact tsum_congr (fun i ↦ (hH₁Row i).tsum_eq)
  have hH₂ : Summable H₂ := hEnergy
  have hL (p : I × J) : w p * (Real.log (r p.1) - Real.log (s p.2)) =
      H₁ p + (H₂ p / T.val + w p * Real.log Z) := by
    rw [hLogs]
    dsimp only [H₁, H₂]
    ring
  have hK : Summable (fun p ↦ H₁ p + (H₂ p / T.val + w p * Real.log Z)) :=
    hH₁.add ((hH₂.div_const _).add (hW.mul_right _))
  have hK' : Summable (fun p : I × J ↦ w p * Real.log (s p.2 / r p.1)) := by
    apply hK.neg.congr
    intro p
    rw [Real.log_div (hs p.2).ne' (hr p.1).ne', ← hL p]
    ring
  have hIntLog : Integrable (fun x ↦ Real.log (a x)) μ := by
    simp_rw [hLoga]
    exact (integrable_const _).sub hAInt
  have hNorm : μ.real univ = ∑' p, w p := by rw [hW₁, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hC := preparation_relativeEntropy_le_of_spectralTraces μ φ hφ hφNorm a ha ha₀ e f he f.orthonormal
    r s hr hs hW hIntLog hK' hNorm hPrepareP hPrepareQ
  change (∑' p : I × J, w p * (Real.log (r p.1) - Real.log (s p.2))) ≤
    -(∫ x, Real.log (a x) ∂μ) at hC
  simp_rw [hL, hLoga] at hC
  rw [hH₁.tsum_add ((hH₂.div_const _).add (hW.mul_right _)),
    (hH₂.div_const _).tsum_add (hW.mul_right _), tsum_div_const, tsum_mul_right, hW₁, one_mul, hH₁Sum,
    integral_sub (integrable_const _) hAInt, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul, neg_sub] at hC
  have h := mul_le_mul_of_nonneg_left hC T.property.le
  rw [mul_add, mul_add, mul_comm T.val ((∑' p, H₂ p) / T.val), div_mul_cancel₀ _ T.property.ne'] at h
  simpa only [H₂, w, v, add_assoc, add_comm, add_left_comm] using h

end
end BoseEinstein
