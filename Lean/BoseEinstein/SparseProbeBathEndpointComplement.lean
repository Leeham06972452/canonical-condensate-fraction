import BoseEinstein.SparseProbeBathEndpointTrace

/-! The exact constant-field change for a normalized physical bath endpoint test. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

private theorem sparseProbeTiltedClosingKernel_attractive_eq_complement (b : Box) (v : Interaction)
    (h : ℝ) {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (p : LabelledEndpoints b) :
    sparseProbeTiltedClosingKernel b v (fun x ↦ -f x) h p =
      ENNReal.ofReal (Real.exp (h * C * b.particles)) *
        sparseProbeTiltedClosingKernel b v (fun x ↦ C - f x) h p := by
  unfold sparseProbeTiltedClosingKernel
  simp_rw [wholePeriodInteractingFieldKernel_neg_eq_attractive,
    wholePeriodInteractingFieldKernel_attractive_eq_complement b v h hf hf₀ hfC]
  rw [← Finset.mul_sum, mul_left_comm]

/-- Passing to the attraction of the complementary field changes the
normalized rank-one mass by exactly the Boltzmann weight of the removed
particle during its window. -/
theorem normalized_sparseProbeTiltedArcRankOneTest_complement (b : Box) (m : ℕ) (v : Interaction)
    (T : Temperature) {s h : ℝ} (hTime : s + h = T.val⁻¹)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (g : Torus b.side → ℝ≥0∞) :
    let B := b.withParticles (m + 1)
    let e : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
    let Y := (canonicalStaticFieldLoopMeasure B v T (fun x ↦ C - f x) (-1) univ)⁻¹
    let Z := (canonicalStaticFieldLoopMeasure B v T f 1 univ)⁻¹
    Y * sparseProbeTiltedArcRankOneTest B m e v (fun x ↦ C - f x) s h g =
      ENNReal.ofReal (Real.exp (C * s)) * (Z * sparseProbeTiltedArcRankOneTest B m e v (fun x ↦ -f x) s h g) := by
  intro B e Y Z
  let A := b.withParticles m
  let E := splitLoopEndpoints B e
  let j := e (.inr 0)
  let w (x : Torus b.side) := C - f x
  let α := ENNReal.ofReal (Real.exp (C * B.particles / T.val))
  let γ := ENNReal.ofReal (Real.exp (C * s))
  let θ := ENNReal.ofReal (Real.exp (s * C * A.particles + h * C * B.particles))
  have hScale : γ * θ = α := by
    dsimp only [γ, θ, α, A, B, Box.withParticles]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    push_cast
    rw [div_eq_mul_inv, ← hTime]
    ring
  have hMass : Z = α⁻¹ * Y := by
    unfold Z Y α
    rw [canonicalStaticFieldLoopMeasure_attractive_eq_complement B v T hf hf₀ hfC,
      Measure.smul_apply, smul_eq_mul, ENNReal.mul_inv]
    · exact Or.inl ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    · exact Or.inl ENNReal.ofReal_ne_top
  have hPair : sparseProbeTiltedArcRankOneTest B m e v (fun x ↦ -f x) s h g =
      θ * sparseProbeTiltedArcRankOneTest B m e v w s h g := by
    unfold sparseProbeTiltedArcRankOneTest
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro p
    rw [wholePeriodInteractingFieldKernel_neg_eq_attractive,
      wholePeriodInteractingFieldKernel_attractive_eq_complement (B.withParticles m) v s hf hf₀ hfC,
      sparseProbeTiltedClosingKernel_attractive_eq_complement B v h hf hf₀ hfC]
    let P := wholePeriodInteractingFieldKernel A v s w (E p).1
    let Q := sparseProbeTiltedClosingKernel B v w h p
    change (ENNReal.ofReal (Real.exp (s * C * A.particles)) * P) *
        (ENNReal.ofReal (Real.exp (h * C * B.particles)) * Q) * g (p.1 j) * g (p.2 j) =
      θ * (P * Q * g (p.1 j) * g (p.2 j))
    have hθ : ENNReal.ofReal (Real.exp (s * C * A.particles)) *
        ENNReal.ofReal (Real.exp (h * C * B.particles)) = θ := by
      unfold θ
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    rw [← hθ]
    ac_rfl
  have hCancel : α * α⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  have hEq : γ * (α⁻¹ * Y * (θ * sparseProbeTiltedArcRankOneTest B m e v w s h g)) =
      (γ * θ) * α⁻¹ * (Y * sparseProbeTiltedArcRankOneTest B m e v w s h g) := by ac_rfl
  rw [hMass, hPair]
  change _ = γ * (α⁻¹ * Y * (θ * sparseProbeTiltedArcRankOneTest B m e v w s h g))
  rw [hEq, hScale, hCancel, one_mul]

end
end BoseEinstein
