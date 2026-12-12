import BoseEinstein.ConfigurationDensities
import BoseEinstein.TorusGaussian

/-!
# Weighted endpoint kernels

The joint endpoint measure of a weighted labelled path has a density.
For each winding, this density is the unfolded Gaussian density times
the expected weight under the corresponding pinned bridge.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal NNReal

noncomputable section

abbrev LabelledEndpoints (b : Box) := Configuration b × Configuration b
abbrev EndpointVolume (b : Box) : Measure (LabelledEndpoints b) := volume.prod volume

def pathEndpoints (b : Box) (ω : ConfigurationPath b.particles b.side) : LabelledEndpoints b :=
  (ω 0, ω 1)

theorem measurable_pathEndpoints (b : Box) : Measurable (pathEndpoints b) :=
  ((continuous_eval_const (0 : Time)).prodMk (continuous_eval_const (1 : Time))).measurable

def windingDisplacement (b : Box) (p : LabelledEndpoints b) (n : Direction b → ℤ) :
    ConfigurationDisplacement b :=
  fun i ↦ liftedCoordinate b.side (configurationFlat b (p.2 - p.1) i) + (n i : ℝ) * b.side.val

theorem measurable_windingDisplacement (b : Box) (n : Direction b → ℤ) :
    Measurable (fun p : LabelledEndpoints b ↦ windingDisplacement b p n) := by
  apply measurable_pi_iff.mpr
  intro i
  exact ((measurable_liftedCoordinate b.side).comp
    ((measurable_pi_apply i).comp ((configurationFlat b).measurable.comp
      (measurable_snd.sub measurable_fst)))).add measurable_const

theorem displaceConfiguration_windingDisplacement (b : Box) (p : LabelledEndpoints b) (n : Direction b → ℤ) :
    displaceConfiguration b p.1 (windingDisplacement b p n) = p.2 := by
  ext i j
  let x := (p.2 - p.1) i j
  have hlift : (liftedCoordinate b.side x : AddCircle b.side.val) = x :=
    (AddCircle.equivIco b.side.val 0).symm_apply_apply x
  change p.1 i j + ((liftedCoordinate b.side x + (n (i, j) : ℝ) * b.side.val : ℝ) :
    AddCircle b.side.val) = p.2 i j
  rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero, hlift]
  change p.1 i j + (p.2 i j - p.1 i j) = p.2 i j
  abel

def bridgeWeightAverage (b : Box) (t : ℝ) (w : ConfigurationPath b.particles b.side → ℝ≥0∞)
    (X : Configuration b) (z : ConfigurationDisplacement b) : ℝ≥0∞ :=
  ∫⁻ β, w (bridgeTrajectory b t ((z, β), X)) ∂coordinateBridge b.particles

private theorem measurable_bridgeWeightAverage (b : Box) (t : ℝ)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun p : Configuration b × ConfigurationDisplacement b ↦ bridgeWeightAverage b t w p.1 p.2) := by
  have hm : Measurable (fun q : (Configuration b × ConfigurationDisplacement b) × CoordinatePaths b.particles ↦
      ((q.1.2, q.2), q.1.1)) := (measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst
  exact (hw.comp ((continuous_bridgeTrajectory b t).measurable.comp hm)).lintegral_prod_right'

/-- The density of weighted paths with their initial and final labelled configurations. -/
def bridgeEndpointKernel (b : Box) (t : ℝ) (w : ConfigurationPath b.particles b.side → ℝ≥0∞)
    (p : LabelledEndpoints b) : ℝ≥0∞ :=
  ∑' n : Direction b → ℤ, displacementPDF b t (windingDisplacement b p n) *
    bridgeWeightAverage b t w p.1 (windingDisplacement b p n)

private theorem measurable_bridgeEndpointKernel_term (b : Box) (t : ℝ)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) (n : Direction b → ℤ) :
    Measurable (fun p : LabelledEndpoints b ↦ displacementPDF b t (windingDisplacement b p n) *
      bridgeWeightAverage b t w p.1 (windingDisplacement b p n)) :=
  ((measurable_displacementPDF b t).comp (measurable_windingDisplacement b n)).mul
    ((measurable_bridgeWeightAverage b t hw).comp (measurable_fst.prodMk (measurable_windingDisplacement b n)))

theorem measurable_bridgeEndpointKernel (b : Box) (t : ℝ)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) :
    Measurable (bridgeEndpointKernel b t w) :=
  Measurable.tsum (measurable_bridgeEndpointKernel_term b t hw)

theorem bridgeEndpointKernel_bounded (b : Box) {t : ℝ} (ht : 0 < t)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : ∀ ω, w ω ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ p, bridgeEndpointKernel b t w p ≤ C := by
  let v := (2 * t).toNNReal
  have hv : 0 < v := Real.toNNReal_pos.mpr (by positivity)
  obtain ⟨C, _, hC⟩ := wrappedGaussianPDF_bounded b.side hv
  refine ⟨(ENNReal.ofReal C) ^ Fintype.card (Direction b), ENNReal.pow_ne_top ENNReal.ofReal_ne_top, ?_⟩
  intro p
  have h₁ (n : Direction b → ℤ) : bridgeWeightAverage b t w p.1 (windingDisplacement b p n) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : CoordinatePaths b.particles, (1 : ℝ≥0∞) ∂coordinateBridge b.particles :=
        lintegral_mono (fun β ↦ hw (bridgeTrajectory b t ((windingDisplacement b p n, β), p.1)))
      _ = _ := by simp
  have hsum : (∑' n : Direction b → ℤ, displacementPDF b t (windingDisplacement b p n)) =
      ∏ i : Direction b, wrappedGaussianPDF b.side v (configurationFlat b (p.2 - p.1) i) := by
    exact tsum_fintype_prod_ennreal
      (fun i (n : ℤ) ↦ gaussianPDF 0 v
        (liftedCoordinate b.side (configurationFlat b (p.2 - p.1) i) + (n : ℝ) * b.side.val))
      (fun _ ↦ measurable_of_countable _)
  calc
    _ ≤ ∑' n : Direction b → ℤ, displacementPDF b t (windingDisplacement b p n) :=
      ENNReal.tsum_le_tsum (fun n ↦ by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (h₁ n) (show 0 ≤ displacementPDF b t (windingDisplacement b p n) from zero_le))
    _ = _ := hsum
    _ ≤ _ := by
      rw [← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun i _ ↦ hC (configurationFlat b (p.2 - p.1) i))

private theorem continuous_displaceConfiguration (b : Box) :
    Continuous (fun p : Configuration b × ConfigurationDisplacement b ↦ displaceConfiguration b p.1 p.2) := by
  unfold displaceConfiguration
  fun_prop

set_option maxHeartbeats 550000 in
private theorem lintegral_displacement_bridge (b : Box) {t : ℝ} (ht : 0 < t)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w)
    {f : LabelledEndpoints b → ℝ≥0∞} (hf : Measurable f) (X : Configuration b) :
    (∫⁻ z, bridgeWeightAverage b t w X z * f (X, displaceConfiguration b X z) ∂displacementLaw b t) =
      ∫⁻ Y, bridgeEndpointKernel b t w (X, Y) * f (X, Y) := by
  let G (z : ConfigurationDisplacement b) :=
    bridgeWeightAverage b t w X z * f (X, displaceConfiguration b X z)
  have hg : Measurable G := by
    have ha : Measurable (fun z : ConfigurationDisplacement b ↦ bridgeWeightAverage b t w X z) :=
      (measurable_bridgeWeightAverage b t hw).comp (measurable_const.prodMk measurable_id)
    have hb : Measurable (displaceConfiguration b X) :=
      (continuous_displaceConfiguration b).measurable.comp (measurable_const.prodMk measurable_id)
    exact ha.mul (hf.comp (measurable_const.prodMk hb))
  have hFG : Measurable (fun z : ConfigurationDisplacement b ↦ displacementPDF b t z * G z) :=
    (measurable_displacementPDF b t).mul hg
  change (∫⁻ z, G z ∂displacementLaw b t) = _
  rw [displacementLaw_eq_withDensity b ht,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_displacementPDF b t) hg]
  simp only [Pi.mul_apply]
  rw [lintegral_eq_tsum_winding_pi b.side hFG]
  let P (Y : Configuration b) := configurationFlat b (Y - X)
  have hP : MeasurePreserving P volume volume :=
    (configurationFlat_preserving b).comp (measurePreserving_configuration_sub b X)
  let H (n : Direction b → ℤ) (Y : Configuration b) :=
    displacementPDF b t (windingDisplacement b (X, Y) n) *
      bridgeWeightAverage b t w X (windingDisplacement b (X, Y) n) * f (X, Y)
  have hH (n : Direction b → ℤ) : Measurable (H n) :=
    ((measurable_bridgeEndpointKernel_term b t hw n).mul hf).comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∑' n : Direction b → ℤ, ∫⁻ Y, H n Y := by
      apply tsum_congr
      intro n
      let L (y : Direction b → AddCircle b.side.val) :=
        fun i ↦ liftedCoordinate b.side (y i) + (n i : ℝ) * b.side.val
      have hL : Measurable L := measurable_pi_iff.mpr (fun i ↦
        ((measurable_liftedCoordinate b.side).comp (measurable_pi_apply i)).add measurable_const)
      change (∫⁻ y : Direction b → AddCircle b.side.val, displacementPDF b t (L y) * G (L y)) =
        ∫⁻ Y, H n Y
      have hS : Measurable (fun y : Direction b → AddCircle b.side.val ↦ displacementPDF b t (L y) * G (L y)) :=
        hFG.comp hL
      rw [← hP.lintegral_comp hS]
      apply lintegral_congr
      intro Y
      change displacementPDF b t (windingDisplacement b (X, Y) n) *
        G (windingDisplacement b (X, Y) n) = H n Y
      dsimp only [G, H]
      rw [displaceConfiguration_windingDisplacement b (X, Y) n, mul_assoc]
    _ = ∫⁻ Y, ∑' n : Direction b → ℤ, H n Y := (lintegral_tsum (fun n ↦ (hH n).aemeasurable)).symm
    _ = _ := by
      apply lintegral_congr
      intro Y
      change (∑' n : Direction b → ℤ, (_ * _) * f (X, Y)) = _
      rw [ENNReal.tsum_mul_right]
      rfl

set_option maxHeartbeats 450000 in
theorem lintegral_freePath_weightedEndpoints (b : Box) {t : ℝ} (ht : 0 < t)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w)
    {f : LabelledEndpoints b → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, w ω * f (pathEndpoints b ω) ∂freePathLaw b.particles b.side t) =
      ∫⁻ p, bridgeEndpointKernel b t w p * f p ∂EndpointVolume b := by
  let Q (p : BridgeSample b) := w (bridgeTrajectory b t p) *
    f (p.2, displaceConfiguration b p.2 p.1.1)
  have hQ : Measurable Q :=
    (hw.comp (continuous_bridgeTrajectory b t).measurable).mul
      (hf.comp (measurable_snd.prodMk ((continuous_displaceConfiguration b).measurable.comp
        (measurable_snd.prodMk measurable_fst.fst))))
  have hM : Measurable (fun ω ↦ w ω * f (pathEndpoints b ω)) :=
    hw.mul (hf.comp (measurable_pathEndpoints b))
  have h := bridgeTrajectory_preserving b ht.le
  calc
    _ = ∫⁻ p, Q p ∂bridgeSampleMeasure b t := by
      rw [← h.lintegral_comp hM]
      apply lintegral_congr_ae
      filter_upwards [bridgeTrajectory_endpoints_ae b t] with p hp
      simp only [pathEndpoints, Q, hp.1, hp.2]
    _ = ∫⁻ X : Configuration b, ∫⁻ r, Q (r, X) ∂(displacementLaw b t).prod (coordinateBridge b.particles) :=
      lintegral_prod_symm' Q hQ
    _ = ∫⁻ X, ∫⁻ z, bridgeWeightAverage b t w X z * f (X, displaceConfiguration b X z) ∂displacementLaw b t := by
      apply lintegral_congr
      intro X
      have hQX : Measurable (fun r : ConfigurationDisplacement b × CoordinatePaths b.particles ↦ Q (r, X)) :=
        hQ.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_prod _ hQX.aemeasurable]
      apply lintegral_congr
      intro z
      have hm : Measurable (fun β ↦ w (bridgeTrajectory b t ((z, β), X))) :=
        hw.comp ((continuous_bridgeTrajectory b t).measurable.comp
          ((measurable_const.prodMk measurable_id).prodMk measurable_const))
      change (∫⁻ β, w (bridgeTrajectory b t ((z, β), X)) * f (X, displaceConfiguration b X z)
          ∂coordinateBridge b.particles) = _
      exact lintegral_mul_const (f (X, displaceConfiguration b X z)) hm
    _ = ∫⁻ X, ∫⁻ Y, bridgeEndpointKernel b t w (X, Y) * f (X, Y) :=
      lintegral_congr (lintegral_displacement_bridge b ht hw hf)
    _ = _ := (lintegral_prod _ ((measurable_bridgeEndpointKernel b t hw).mul hf).aemeasurable).symm

theorem weightedEndpointLaw_eq_withDensity (b : Box) {t : ℝ} (ht : 0 < t)
    {w : ConfigurationPath b.particles b.side → ℝ≥0∞} (hw : Measurable w) :
    ((freePathLaw b.particles b.side t).withDensity w).map (pathEndpoints b) =
      (EndpointVolume b).withDensity (bridgeEndpointKernel b t w) := by
  ext S hS
  rw [Measure.map_apply (measurable_pathEndpoints b) hS, withDensity_apply _ ((measurable_pathEndpoints b) hS),
    withDensity_apply _ hS, ← lintegral_indicator ((measurable_pathEndpoints b) hS), ← lintegral_indicator hS]
  let f : LabelledEndpoints b → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hS
  calc
    _ = ∫⁻ ω, w ω * f (pathEndpoints b ω) ∂freePathLaw b.particles b.side t := by
      apply lintegral_congr
      intro ω
      by_cases h : pathEndpoints b ω ∈ S
      · simp only [f, indicator_of_mem h, indicator_of_mem (mem_preimage.2 h), mul_one]
      · simp only [f, indicator_of_notMem h, indicator_of_notMem (show ω ∉ pathEndpoints b ⁻¹' S from h), mul_zero]
    _ = ∫⁻ p, bridgeEndpointKernel b t w p * f p ∂EndpointVolume b :=
      lintegral_freePath_weightedEndpoints b ht hw hf
    _ = _ := by
      apply lintegral_congr
      intro p
      by_cases h : p ∈ S <;> simp [f, h]

end
end BoseEinstein
