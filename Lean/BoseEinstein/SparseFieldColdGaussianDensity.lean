import BoseEinstein.SparseFieldColdGaussianTest

/-! # The centered Gaussian comparison for the actual cut density -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- The tilted one-body density is bounded almost everywhere by the
centered mixed-sector Gaussian pairing of the actual physical kernels. -/
theorem ae_canonicalStaticFieldCutOneBodyDensity_le_coldPairing
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {m : ℕ} (split : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    {l : ℝ} (hl : 0 < l) (hShort : l < T.val⁻¹ / 2) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hHeat : ∀ x y, wholePeriodOneParticleFieldKernel b.side l w (x, y) ≤
      c * freeTorusHeatKernel b.side l x y) :
    let Y := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    ∀ᵐ x : Torus b.side ∂volume, canonicalStaticFieldCutOneBodyDensity b v T w (-1) x ≤
      (b.particles : ℝ≥0∞) * Y⁻¹ * (c * c) * staticFieldColdOneBodyPairing b v T split l w x := by
  intro Y
  let n := canonicalStaticFieldCutOneBodyDensity b v T w (-1)
  let G (x : Torus b.side) := (b.particles : ℝ≥0∞) * Y⁻¹ * (c * c) *
    staticFieldColdOneBodyPairing b v T split l w x
  have hn : Measurable n := Finset.measurable_fun_sum _ fun j _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity b v T hw (-1)).comp
      (splitRootConfiguration b j).symm.measurable).lintegral_prod_right'
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hn (g := G) fun U hU _ ↦ ?_
  let f := U.indicator (fun _ : Torus b.side ↦ (1 : ℝ≥0∞))
  have h := lintegral_canonicalStaticFieldCutOneBodyDensity_le_coldPairing b v T hZ split hl hShort
    hw hC c hc hHeat (measurable_const.indicator hU : Measurable f)
  have hInd (H : Torus b.side → ℝ≥0∞) : (fun x ↦ f x * H x) = U.indicator H := by
    funext x
    by_cases hx : x ∈ U <;> simp [f, hx]
  change (∫⁻ x, f x * n x) ≤ ∫⁻ x, f x * G x at h
  rwa [hInd, hInd, lintegral_indicator hU, lintegral_indicator hU] at h

end
end BoseEinstein
