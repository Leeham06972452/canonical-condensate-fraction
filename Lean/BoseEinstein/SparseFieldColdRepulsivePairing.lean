import BoseEinstein.SparseFieldColdGaussianDensity
import BoseEinstein.SparseFieldColdComplementPairing

/-! # The centered Gaussian bound in a repulsive field -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

theorem wholePeriodOneParticleFieldKernel_le_free_of_nonneg (L : SideLength)
    {l : ℝ} (hl : 0 ≤ l) {w : Torus L → ℝ} (hw₀ : ∀ x, 0 ≤ w x) (x y : Torus L) :
    wholePeriodOneParticleFieldKernel L l w (x, y) ≤ freeTorusHeatKernel L l x y := by
  rw [wholePeriodOneParticleFieldKernel_eq_action]
  calc
    _ ≤ bridgeEndpointKernel ⟨1, L⟩ l (fun _ ↦ 1) (fun _ ↦ x, fun _ ↦ y) := by
      apply bridgeEndpointKernel_mono_weight
      intro ω
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hl (integral_nonneg fun u ↦ hw₀ (ω u 0)))))
    _ = _ := by rw [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one]

/-- For a bounded nonnegative potential, both physical free bridge
weights are bounded by one. -/
theorem ae_canonicalStaticFieldCutOneBodyDensity_repulsive_le_coldPairing
    (b : Box) (m : ℕ) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) v T)
    {l : ℝ} (hl : 0 < l) (hShort : l < T.val⁻¹ / 2) {w : Torus b.side → ℝ}
    (hw : Measurable w) {C : ℝ} (hw₀ : ∀ x, 0 ≤ w x) (hwC : ∀ x, w x ≤ C) :
    let B := b.withParticles (m + 1)
    let split : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
    let Y := canonicalStaticFieldLoopMeasure B v T w (-1) univ
    ∀ᵐ x : Torus b.side ∂volume, canonicalStaticFieldCutOneBodyDensity B v T w (-1) x ≤
      (B.particles : ℝ≥0∞) * Y⁻¹ * staticFieldColdOneBodyPairing B v T split l w x := by
  intro B split Y
  have hAbs (x : Torus b.side) : |w x| ≤ C := by rw [abs_of_nonneg (hw₀ x)]; exact hwC x
  have hHeat (x y : Torus B.side) : wholePeriodOneParticleFieldKernel B.side l w (x, y) ≤
      1 * freeTorusHeatKernel B.side l x y := by
    simpa only [one_mul] using wholePeriodOneParticleFieldKernel_le_free_of_nonneg B.side hl.le hw₀ x y
  have h := ae_canonicalStaticFieldCutOneBodyDensity_le_coldPairing B v T hZ split hl hShort hw hAbs
    1 (by norm_num) hHeat
  simpa only [one_mul, mul_one, Y] using h

end
end BoseEinstein
