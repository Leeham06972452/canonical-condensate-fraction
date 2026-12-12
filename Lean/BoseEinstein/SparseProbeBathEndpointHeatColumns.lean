import BoseEinstein.SparseProbeBathEndpointPairing

/-! The two physical heat columns bounding the removed bath arc. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

private theorem sparseProbe_singletonFreeEndpointKernel (b : Box) (δ : ℝ)
    (p : LabelledEndpoints (b.withParticles 1)) :
    bridgeEndpointKernel (b.withParticles 1) δ (fun _ ↦ 1) p =
      freeTorusHeatKernel b.side δ (p.1 0) (p.2 0) := by
  rw [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one]

private theorem measurable_sparseProbe_freeHeatColumnSum (L : SideLength) (δ : ℝ) (x y : Torus L) :
    Measurable (fun z ↦ freeTorusHeatKernel L δ x z + freeTorusHeatKernel L δ y z) :=
  (measurable_freeTorusHeatKernel_right L δ x).add (measurable_freeTorusHeatKernel_right L δ y)

/-- The two-sided buffered multiplier is bounded by the rank-one test
using the sum of its heat columns as the common packet. -/
theorem sparseProbeFreeRightLeftBuffer_removedArc_le_rankOne (b : Box) (m : ℕ)
    (e : Fin m ⊕ Fin 1 ≃ Fin b.particles) (v : Interaction) {w : Torus b.side → ℝ}
    (hw : Measurable w) (t h δ : ℝ) (p : LabelledEndpoints (b.withParticles 1)) :
    let G (x : Torus b.side) := freeTorusHeatKernel b.side δ (p.1 0) x + freeTorusHeatKernel b.side δ (p.2 0) x
    sparseProbeFreeRightBuffer (b.withParticles 1) δ (sparseProbeFreeLeftBuffer (b.withParticles 1) δ
      (sparseProbeTiltedRemovedArcKernel b m e v w t h)) p ≤ sparseProbeTiltedArcRankOneTest b m e v w t h G := by
  intro G
  let B := b.withParticles 1
  let K := sparseProbeTiltedRemovedArcKernel b m e v w t h
  let H (q : Configuration B) := bridgeEndpointKernel B δ (fun _ ↦ 1) (p.1, q) +
    bridgeEndpointKernel B δ (fun _ ↦ 1) (p.2, q)
  have hH : H = fun q ↦ G (q 0) := by
    funext q
    exact congrArg₂ (· + ·) (sparseProbe_singletonFreeEndpointKernel b δ (p.1, q))
      (sparseProbe_singletonFreeEndpointKernel b δ (p.2, q))
  have h₁ : sparseProbeFreeRightBuffer B δ (sparseProbeFreeLeftBuffer B δ K) p ≤
      ∫⁻ y, H y * ∫⁻ x, H x * K (x, y) :=
    sparseProbeFreeRightLeftBuffer_le_sumColumn B δ K p
  have h₂ : (∫⁻ y : Configuration B, G (y 0) * ∫⁻ x : Configuration B, G (x 0) * K (x, y)) =
      sparseProbeTiltedArcRankOneTest b m e v w t h G :=
    lintegral_sparseProbeTiltedRemovedArcKernel_rankOne_eq b m e v hw t h
       (measurable_sparseProbe_freeHeatColumnSum b.side δ (p.1 0) (p.2 0))
  rw [hH] at h₁
  exact h₁.trans_eq h₂

end
end BoseEinstein
