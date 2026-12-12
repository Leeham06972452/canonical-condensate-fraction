import BoseEinstein.WarmTransportVisitorLegKernel
import BoseEinstein.SparseFieldSmoothingGaussian

/-! The free mass of a tested half leg, with open or coincident endpoints. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

private theorem volume_singleTorus_config (L : SideLength) :
    MeasurePreserving (fun x : Torus L ↦ fun _ : Fin 1 ↦ x) volume (volume : Measure (Configuration ⟨1, L⟩)) :=
  (volume_preserving_funUnique (Fin 1) (Torus L)).symm (MeasurableEquiv.funUnique (Fin 1) (Torus L))

private theorem lintegral_bridgeEndpointKernel_eq_freePathLaw (b : Box) {t : ℝ} (ht : 0 < t)
    {g : ConfigurationPath b.particles b.side → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ X : Configuration b, ∫⁻ Y : Configuration b, bridgeEndpointKernel b t g (X, Y)) =
      ∫⁻ ω, g ω ∂freePathLaw b.particles b.side t := by
  let W := CoordinatePaths b.particles
  let F (p : W × Configuration b) := g (freeTrajectory b.particles b.side t p.1 p.2)
  have hF : Measurable F := hg.comp (freeTrajectory_continuous b.particles b.side t).measurable
  simp_rw [lintegral_bridgeEndpointKernel_row_eq_fixedStart b ht hg]
  unfold freePathLaw
  rw [lintegral_map hg (freeTrajectory_continuous b.particles b.side t).measurable]
  exact (lintegral_prod_symm' F hF).symm

set_option maxHeartbeats 1450000 in
theorem lintegral_warmVisitorLegKernel_eq_freePathLaw (L : SideLength) {t : ℝ}
    (ht : 0 < t) {g : ConfigurationPath 1 L → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : Torus L, ∫⁻ y : Torus L, warmVisitorLegKernel L t g x y) =
      ∫⁻ ω, g ω ∂freePathLaw 1 L t := by
  let B : Box := ⟨1, L⟩
  let K := bridgeEndpointKernel B t g
  let H := bridgeEndpointKernel B t (fun _ ↦ 1)
  let E (x : Torus L) : Configuration B := fun _ ↦ x
  have hE : MeasurePreserving E volume volume := volume_singleTorus_config L
  have hK : Measurable K := measurable_bridgeEndpointKernel B t hg
  have hH : Measurable H := measurable_bridgeEndpointKernel B t measurable_const
  have hRow (Z : Configuration B) : (∫⁻ y, H (Z, E y)) = 1 := by
    have hZ : Measurable (fun y : Configuration B ↦ H (Z, y)) := hH.comp measurable_prodMk_left
    exact (hE.lintegral_comp hZ).trans
      ((lintegral_bridgeEndpointKernel_row_eq_fixedStart B ht measurable_const Z).trans (by simp))
  have hSwap (x : Torus L) : (∫⁻ y, warmVisitorLegKernel L t g x y) =
      ∫⁻ Z : Configuration B, K (Z, E x) := by
    let F (p : Torus L × Configuration B) := K (p.2, E x) * H (p.2, E p.1)
    have hF : Measurable F := (hK.comp (measurable_snd.prodMk measurable_const)).mul
      (hH.comp (measurable_snd.prodMk (hE.measurable.comp measurable_fst)))
    change (∫⁻ y, ∫⁻ Z, F (y, Z)) = _
    rw [lintegral_lintegral_swap hF.aemeasurable]
    apply lintegral_congr
    intro Z
    change (∫⁻ y, K (Z, E x) * H (Z, E y)) = _
    have hZ : Measurable (fun y : Torus L ↦ H (Z, E y)) :=
      hH.comp (measurable_const.prodMk hE.measurable)
    rw [lintegral_const_mul _ hZ, hRow, mul_one]
  simp_rw [hSwap]
  let F (p : Torus L × Configuration B) := K (p.2, E p.1)
  have hF : Measurable F := hK.comp (measurable_snd.prodMk (hE.measurable.comp measurable_fst))
  change (∫⁻ x, ∫⁻ Z, F (x, Z)) = _
  rw [lintegral_lintegral_swap hF.aemeasurable]
  refine (lintegral_congr fun Z ↦ hE.lintegral_comp (hK.comp measurable_prodMk_left)).trans ?_
  exact lintegral_bridgeEndpointKernel_eq_freePathLaw B ht hg

set_option maxHeartbeats 1450000 in
theorem lintegral_warmVisitorLegKernel_diagonal_le_freePathLaw (L : SideLength) {t : ℝ}
    (ht : 0 < t) {g : ConfigurationPath 1 L → ℝ≥0∞} (hg : Measurable g) {C : ℝ≥0∞}
    (hHeat : ∀ x y : Torus L, freeTorusHeatKernel L t x y ≤ C) :
    (∫⁻ x : Torus L, warmVisitorLegKernel L t g x x) ≤
      C * ∫⁻ ω, g ω ∂freePathLaw 1 L t := by
  let B : Box := ⟨1, L⟩
  let K := bridgeEndpointKernel B t g
  let E (x : Torus L) : Configuration B := fun _ ↦ x
  have hE : MeasurePreserving E volume volume := volume_singleTorus_config L
  have hK : Measurable K := measurable_bridgeEndpointKernel B t hg
  let F (p : Torus L × Configuration B) := K (p.2, E p.1)
  have hF : Measurable F := hK.comp (measurable_snd.prodMk (hE.measurable.comp measurable_fst))
  calc
    _ ≤ ∫⁻ x : Torus L, ∫⁻ Z : Configuration B, C * F (x, Z) := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro Z
      change K (Z, E x) * bridgeEndpointKernel B t (fun _ ↦ 1) (Z, E x) ≤ C * K (Z, E x)
      rw [mul_comm C]
      apply mul_le_mul' le_rfl
      rw [bridgeEndpointKernel_const_one_eq_prod, Fin.prod_univ_one]
      exact hHeat (Z 0) x
    _ = C * ∫⁻ x : Torus L, ∫⁻ Z : Configuration B, F (x, Z) := by
      have hSec (x : Torus L) : Measurable (fun Z : Configuration B ↦ F (x, Z)) :=
        hF.comp measurable_prodMk_left
      simp_rw [lintegral_const_mul _ (hSec _)]
      exact lintegral_const_mul _ hF.lintegral_prod_right'
    _ = _ := by
      congr 1
      rw [lintegral_lintegral_swap hF.aemeasurable]
      refine (lintegral_congr fun Z ↦ hE.lintegral_comp (hK.comp measurable_prodMk_left)).trans ?_
      exact lintegral_bridgeEndpointKernel_eq_freePathLaw B ht hg

end
end BoseEinstein
