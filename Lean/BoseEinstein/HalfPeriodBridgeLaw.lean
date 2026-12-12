import BoseEinstein.HalfPeriodBranchMarginal

/-!
# Unfolding the canonical half-period

A torus endpoint and winding give the Euclidean endpoint displacement.
The first branch is thereby represented in the coordinates of the free
bridge disintegration, retaining its independent pinned bridge variable.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- Recover the unfolded displacement from the winding of a bridge. -/
def branchToBridgeSample (b : Box) (p : BranchedEndpoints b) : BridgeSample b :=
  ((windingDisplacement b p.1 p.2.1, p.2.2), p.1.1)

theorem measurable_branchToBridgeSample (b : Box) : Measurable (branchToBridgeSample b) := by
  have hW : Measurable (fun q : BranchedEndpoints b ↦ windingDisplacement b q.1 q.2.1) := by
    apply measurable_pi_iff.mpr
    intro i
    have hX := (measurable_liftedCoordinate b.side).comp ((measurable_pi_apply i).comp
      ((configurationFlat b).measurable.comp
        (measurable_fst.snd.sub measurable_fst.fst : Measurable (fun q : BranchedEndpoints b ↦ q.1.2 - q.1.1))))
    have hn : Measurable (fun q : BranchedEndpoints b ↦ (q.2.1 i : ℝ) * b.side.val) :=
      ((measurable_of_countable (fun n : ℤ ↦ (n : ℝ))).comp
        ((measurable_pi_apply i).comp measurable_snd.fst)).mul_const _
    exact hX.add hn
  exact (hW.prodMk measurable_snd.snd).prodMk measurable_fst.fst

/-- The torus endpoints of the unfolded half sample. -/
def bridgeSampleEndpoints (b : Box) (p : BridgeSample b) : LabelledEndpoints b :=
  (p.2, displaceConfiguration b p.2 p.1.1)

theorem measurable_bridgeSampleEndpoints (b : Box) : Measurable (bridgeSampleEndpoints b) := by
  apply Continuous.measurable
  unfold bridgeSampleEndpoints displaceConfiguration
  fun_prop

@[simp] theorem bridgeSampleEndpoints_branchToBridgeSample (b : Box) (p : BranchedEndpoints b) :
    bridgeSampleEndpoints b (branchToBridgeSample b p) = p.1 := by
  change (p.1.1, displaceConfiguration b p.1.1 (windingDisplacement b p.1 p.2.1)) = p.1
  rw [displaceConfiguration_windingDisplacement]

private def windingPDF (b : Box) (t : ℝ) (p : BranchedEndpoints b) : ℝ≥0∞ :=
  displacementPDF b t (windingDisplacement b p.1 p.2.1)

private theorem measurable_windingPDF (b : Box) (t : ℝ) : Measurable (windingPDF b t) :=
  (measurable_displacementPDF b t).comp (measurable_branchToBridgeSample b).fst.fst

set_option maxHeartbeats 450000 in
private theorem lintegral_displacement_windings (b : Box) {t : ℝ} (ht : 0 < t)
    (X : Configuration b) {f : ConfigurationDisplacement b → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂displacementLaw b t) =
      ∫⁻ Y : Configuration b, ∫⁻ n : Direction b → ℤ,
        displacementPDF b t (windingDisplacement b (X, Y) n) * f (windingDisplacement b (X, Y) n)
          ∂Measure.count := by
  have hF : Measurable (fun z ↦ displacementPDF b t z * f z) :=
    (measurable_displacementPDF b t).mul hf
  rw [displacementLaw_eq_withDensity b ht,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_displacementPDF b t) hf]
  simp only [Pi.mul_apply]
  rw [lintegral_eq_tsum_winding_pi b.side hF]
  let P (Y : Configuration b) := configurationFlat b (Y - X)
  have hP : MeasurePreserving P volume volume :=
    (configurationFlat_preserving b).comp (measurePreserving_configuration_sub b X)
  let L (n : Direction b → ℤ) (y : Direction b → AddCircle b.side.val) :=
    fun i ↦ liftedCoordinate b.side (y i) + (n i : ℝ) * b.side.val
  have hL (n : Direction b → ℤ) : Measurable (L n) := measurable_pi_iff.mpr (fun i ↦
    ((measurable_liftedCoordinate b.side).comp (measurable_pi_apply i)).add measurable_const)
  let H (n : Direction b → ℤ) (Y : Configuration b) :=
    displacementPDF b t (L n (P Y)) * f (L n (P Y))
  have hH (n : Direction b → ℤ) : Measurable (H n) :=
    hF.comp ((hL n).comp hP.measurable)
  calc
    _ = ∑' n, ∫⁻ Y, H n Y := by
      apply tsum_congr
      intro n
      exact (hP.lintegral_comp (hF.comp (hL n))).symm
    _ = ∫⁻ Y : Configuration b, ∑' n, H n Y := (lintegral_tsum fun n ↦ (hH n).aemeasurable).symm
    _ = _ := lintegral_congr fun Y ↦ (lintegral_count fun n ↦ H n Y).symm

set_option maxHeartbeats 600000 in
private theorem measurePreserving_branchToBridgeSample (b : Box) {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (branchToBridgeSample b)
      ((branchedEndpointVolume b).withDensity (windingPDF b t)) (bridgeSampleMeasure b t) := by
  let U := branchToBridgeSample b
  have hU := measurable_branchToBridgeSample b
  refine ⟨hU, Measure.ext_of_lintegral _ (fun F hF ↦ ?_)⟩
  rw [lintegral_map hF hU]
  have hFU : Measurable (fun p ↦ F (U p)) := hF.comp hU
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_windingPDF b t) hFU]
  let G (p : BranchedEndpoints b) := windingPDF b t p * F (U p)
  have hG : Measurable G := (measurable_windingPDF b t).mul (hF.comp hU)
  change (∫⁻ p, G p ∂branchedEndpointVolume b) = ∫⁻ p, F p ∂bridgeSampleMeasure b t
  rw [lintegral_prod _ hG.aemeasurable, lintegral_prod_symm' _ hF]
  have hA : Measurable (fun p : LabelledEndpoints b ↦ ∫⁻ r, G (p, r) ∂loopBranchReference b) :=
    hG.lintegral_prod_right'
  rw [lintegral_prod _ hA.aemeasurable]
  apply lintegral_congr
  intro X
  let H (z : ConfigurationDisplacement b) := ∫⁻ β, F ((z, β), X) ∂coordinateBridge b.particles
  have hFX : Measurable (fun p : ConfigurationDisplacement b × CoordinatePaths b.particles ↦ F (p, X)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hH : Measurable H := hFX.lintegral_prod_right'
  rw [lintegral_prod _ hFX.aemeasurable, lintegral_displacement_windings b ht X hH]
  apply lintegral_congr
  intro Y
  have hGXY : Measurable (fun r : LoopBranch b ↦ G ((X, Y), r)) :=
    hG.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hGXY.aemeasurable]
  apply lintegral_congr
  intro n
  let z := windingDisplacement b (X, Y) n
  have hz : Measurable (fun β : CoordinatePaths b.particles ↦ F ((z, β), X)) :=
    hF.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  change (∫⁻ β : CoordinatePaths b.particles, displacementPDF b t z * F ((z, β), X)
    ∂coordinateBridge b.particles) = displacementPDF b t z * H z
  exact lintegral_const_mul _ hz

/-- Both endpoints of a free bridge sample have a joint density relative
to product volume. -/
theorem bridgeSampleEndpoints_absolutelyContinuous (b : Box) {t : ℝ} (ht : 0 < t) :
    (bridgeSampleMeasure b t).map (bridgeSampleEndpoints b) ≪ EndpointVolume b := by
  let μ := branchedEndpointVolume b
  have hU := measurePreserving_branchToBridgeSample b ht
  have hF := Measure.quasiMeasurePreserving_fst (μ := EndpointVolume b) (ν := loopBranchReference b)
  rw [← hU.map_eq, Measure.map_map (measurable_bridgeSampleEndpoints b) hU.measurable,
    show bridgeSampleEndpoints b ∘ branchToBridgeSample b = Prod.fst from
      funext (bridgeSampleEndpoints_branchToBridgeSample b)]
  exact ((withDensity_absolutelyContinuous μ (windingPDF b t)).map measurable_fst).trans hF.absolutelyContinuous

/-- First branch in the bridge representation, keeping the start position
separate from both independent variables of the free motion. -/
def canonicalHalfMeasure (b : Box) (v : Interaction) (T : Temperature) : Measure (BridgeSample b) :=
  (canonicalLoopMeasure b v T).map (branchToBridgeSample b ∘ firstBranch b)

theorem isProbabilityMeasure_canonicalHalfMeasure (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) :
    IsProbabilityMeasure (canonicalHalfMeasure b v T) := by
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  unfold canonicalHalfMeasure
  have hm := (measurable_branchToBridgeSample b).comp (measurable_firstBranch b)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Density of the canonical half with respect to the free bridge sample
with volume as the initial law. -/
def canonicalHalfDensity (b : Box) (v : Interaction) (T : Temperature) (p : BridgeSample b) : ℝ≥0∞ :=
  (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
    (interactionPathWeight b v (T.val⁻¹ / 2) (bridgeTrajectory b (T.val⁻¹ / 2) p) *
      ENNReal.ofReal (symmetrizedHeatKernel b v (T.val⁻¹ / 2) (bridgeSampleEndpoints b p)))

theorem measurable_canonicalHalfDensity (b : Box) (v : Interaction) (T : Temperature) :
    Measurable (canonicalHalfDensity b v T) :=
  (((measurable_interactionPathWeight b v _).comp (continuous_bridgeTrajectory b _).measurable).mul
    ((measurable_symmetrizedHeatKernel b v _).ennreal_ofReal.comp (measurable_bridgeSampleEndpoints b))).const_mul _

theorem canonicalHalfMeasure_eq_withDensity (b : Box) (v : Interaction) (T : Temperature) :
    canonicalHalfMeasure b v T =
      (bridgeSampleMeasure b (T.val⁻¹ / 2)).withDensity (canonicalHalfDensity b v T) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  unfold canonicalHalfMeasure
  rw [← Measure.map_map (measurable_branchToBridgeSample b) (measurable_firstBranch b),
    map_canonicalLoopMeasure_firstBranch]
  rw [← map_withDensity_comp_of_preserving (measurePreserving_branchToBridgeSample b ht)
    (measurable_canonicalHalfDensity b v T)]
  congr 1
  rw [← withDensity_mul _ (measurable_windingPDF b t)
    ((measurable_canonicalHalfDensity b v T).comp (measurable_branchToBridgeSample b))]
  apply withDensity_congr_ae
  refine Eventually.of_forall (fun p ↦ ?_)
  simp only [firstBranchDensity, Pi.mul_apply, windingPDF, Function.comp_apply, canonicalHalfDensity,
    bridgeSampleEndpoints_branchToBridgeSample, loopBranchWeight, loopBranchPath]
  ac_rfl

end
end BoseEinstein
