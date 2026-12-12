import BoseEinstein.SparseFieldColdGaussianTest
import BoseEinstein.SparseFieldSignedCut
import BoseEinstein.SparseFieldComplementSectorWeights

/-! # Constant compensation for the centered mixed-sector pairing -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1800000 in
private theorem staticFieldColdOneBodyPairing_complement_scale
    (b : Box) (m : ℕ) (v : Interaction) (T : Temperature) (l : ℝ)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (x : Torus b.side) :
    let B := b.withParticles (m + 1)
    let split : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
    staticFieldColdOneBodyPairing B v T split l (fun y ↦ -f y) x =
      ENNReal.ofReal (Real.exp (C * (m + 1 : ℕ) / T.val - C * (l + l))) *
        staticFieldColdOneBodyPairing B v T split l (fun y ↦ C - f y) x := by
  intro B split
  let a := ENNReal.ofReal (Real.exp (C * (m + 1 : ℕ) / T.val - C * (l + l)))
  let A := B.withParticles m
  let E := splitLoopEndpoints B split
  let k := split (.inr 0)
  let t := T.val⁻¹ - 2 * l
  let w (y : Torus b.side) := C - f y
  let F (σ : Equiv.Perm (Fin B.particles)) (e : LabelledEndpoints B) :=
    wholePeriodInteractingFieldKernel A v (l + l) w (E e).1 *
      freeTorusHeatKernel B.side l (e.1 k) x * freeTorusHeatKernel B.side l x (e.2 k) *
      wholePeriodInteractingFieldKernel B v t w (e.1, relabelConfiguration B σ e.2)
  have hScale :
      ENNReal.ofReal (Real.exp ((l + l) * C * A.particles)) *
        ENNReal.ofReal (Real.exp (t * C * B.particles)) = a := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    dsimp only [A, B, t, a, Box.withParticles]
    push_cast
    ring
  unfold staticFieldColdOneBodyPairing
  let M := ENNReal.ofReal ((B.particles.factorial : ℝ)⁻¹)
  change _ = a * (M *
    ∑ σ : Equiv.Perm (Fin B.particles), ∫⁻ e, F σ e ∂EndpointVolume B)
  rw [mul_left_comm a M]
  change M * _ = M * _
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro e
  rw [wholePeriodInteractingFieldKernel_neg_eq_attractive, wholePeriodInteractingFieldKernel_neg_eq_attractive,
    wholePeriodInteractingFieldKernel_attractive_eq_complement A v (l + l) hf hf₀ hfC,
    wholePeriodInteractingFieldKernel_attractive_eq_complement B v t hf hf₀ hfC]
  change _ = a * F σ e
  rw [← hScale]
  dsimp only [F, w, E, k]
  ac_rfl

/-- The constant change in the normalized pairing is exactly its
short-window factor, which can cancel the shift of fugacity. -/
theorem normalized_staticFieldColdOneBodyPairing_complement (b : Box) (m : ℕ)
    (v : Interaction) (T : Temperature) (l : ℝ)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (x : Torus b.side) :
    let B := b.withParticles (m + 1)
    let split : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
    (canonicalStaticFieldLoopMeasure B v T f 1 univ)⁻¹ *
      staticFieldColdOneBodyPairing B v T split l (fun y ↦ -f y) x =
    ENNReal.ofReal (Real.exp (-C * (l + l))) *
      ((canonicalStaticFieldLoopMeasure B v T (fun y ↦ C - f y) (-1) univ)⁻¹ *
        staticFieldColdOneBodyPairing B v T split l (fun y ↦ C - f y) x) := by
  intro B split
  let z := C * B.particles / T.val
  let Y := canonicalStaticFieldLoopMeasure B v T (fun y ↦ C - f y) (-1) univ
  let P := staticFieldColdOneBodyPairing B v T split l (fun y ↦ C - f y) x
  have hY : canonicalStaticFieldLoopMeasure B v T f 1 univ = ENNReal.ofReal (Real.exp z) * Y := by
    rw [canonicalStaticFieldLoopMeasure_attractive_eq_complement B v T hf hf₀ hfC, Measure.smul_apply, smul_eq_mul]
  rw [hY, staticFieldColdOneBodyPairing_complement_scale b m v T l hf hf₀ hfC x,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos z)).ne') (Or.inl ENNReal.ofReal_ne_top)]
  have hExp : (ENNReal.ofReal (Real.exp z))⁻¹ *
      ENNReal.ofReal (Real.exp (z - C * (l + l))) = ENNReal.ofReal (Real.exp (-C * (l + l))) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos z), ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_nonneg z)),
      ← Real.exp_neg, ← Real.exp_add]
    congr 2
    ring
  change _ * Y⁻¹ * (_ * P) = _ * (Y⁻¹ * P)
  rw [← hExp]
  ac_rfl

end
end BoseEinstein
