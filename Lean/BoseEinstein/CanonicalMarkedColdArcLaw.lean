import BoseEinstein.CanonicalMarkedColdPrefix
import BoseEinstein.HardSphereBufferComposition

/-! # Exact canonical law of a short arc with the complementary kernel -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private hardSpherePathWeight_splitTime from BoseEinstein.HardSphereBufferComposition

noncomputable section

private theorem map_freePathLaw_split_repack (b : Box) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (freePathLaw b.particles b.side (s + t)).map
      (fun ω ↦ (configurationPrefix b.particles b.side (splitTime s t hs ht) ω,
        configurationSuffix b.particles b.side (splitTime s t hs ht) ω)) =
      ((freePathLaw b.particles b.side s).prod (coordinateWiener b.particles)).map
        (fun p ↦ (p.1, freeTrajectory b.particles b.side t p.2 (p.1 1))) := by
  let W := coordinateWiener b.particles
  let μ := (volume : Measure (Configuration b))
  let G (p : (CoordinatePaths b.particles × CoordinatePaths b.particles) × Configuration b) :=
    ((p.1.1, p.2), p.1.2)
  let T₁ (p : CoordinatePaths b.particles × Configuration b) := freeTrajectory b.particles b.side s p.1 p.2
  let T₂ (p : ConfigurationPath b.particles b.side × CoordinatePaths b.particles) :=
    (p.1, freeTrajectory b.particles b.side t p.2 (p.1 1))
  have hG : MeasurePreserving G ((W.prod W).prod μ) ((W.prod μ).prod W) :=
    ((measurePreserving_prodAssoc W μ W).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id W).prod (Measure.measurePreserving_swap (μ := W) (ν := μ))).comp
        (measurePreserving_prodAssoc W W μ))
  have h₁ : MeasurePreserving T₁ (W.prod μ) (freePathLaw b.particles b.side s) :=
    ⟨(freeTrajectory_continuous b.particles b.side s).measurable, rfl⟩
  have h₂ : Measurable T₂ := measurable_fst.prodMk ((freeTrajectory_continuous b.particles b.side t).measurable.comp
    (measurable_snd.prodMk ((continuous_eval_const (1 : Time)).measurable.comp measurable_fst)))
  have h := (h₁.prod (MeasurePreserving.id W)).comp hG
  rw [split_freePathLaw b.particles b.side s t hs ht]
  change ((W.prod W).prod μ).map (T₂ ∘ (Prod.map T₁ id ∘ G)) = _
  rw [← Measure.map_map h₂ h.measurable, h.map_eq]

set_option maxHeartbeats 1200000 in
private theorem lintegral_freePathLaw_prefix_complement (b : Box) (a : {a : ℝ // 0 < a}) {s t h : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) {f : ConfigurationPath b.particles b.side → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ ω, interactionPathWeight b (.hardSphere a) (s + t) ω *
        (ENNReal.ofReal (symmetrizedHeatKernel b (.hardSphere a) h (pathEndpoints b ω)) *
          f (configurationPrefix b.particles b.side (splitTime s t hs ht) ω))
        ∂freePathLaw b.particles b.side (s + t)) =
      ∫⁻ ω, interactionPathWeight b (.hardSphere a) s ω *
        (ENNReal.ofReal (symmetrizedHeatKernel b (.hardSphere a) (t + h) (ω 1, ω 0)) * f ω)
        ∂freePathLaw b.particles b.side s := by
  let v := Interaction.hardSphere a
  let P := ConfigurationPath b.particles b.side
  let u := splitTime s t hs ht
  let W := coordinateWiener b.particles
  let μ := (volume : Measure (Configuration b))
  let w (d : ℝ) := interactionPathWeight b v d
  let K := hardSphereBridgeKernel b a t
  let B (d : ℝ) (p : LabelledEndpoints b) := ENNReal.ofReal (symmetrizedHeatKernel b v d p)
  let D (p : LabelledEndpoints b) := freeWienerEndpointAverage b t (w t) (fun q ↦ B h (p.1, q.2)) p.2
  let M (p : LabelledEndpoints b) := ∫⁻ Z, K (p.2, Z) * B h (p.1, Z)
  let R (ω : P) := pathEndpoints b ω
  let F (p : P × P) := (w s p.1 * f p.1) * (w t p.2 * B h (p.1 0, p.2 1))
  let G (p : P × CoordinatePaths b.particles) := (p.1, freeTrajectory b.particles b.side t p.2 (p.1 1))
  have hw (d : ℝ) : Measurable (w d) := measurable_interactionPathWeight b v d
  have hB (d : ℝ) : Measurable (B d) := (measurable_symmetrizedHeatKernel b v d).ennreal_ofReal
  have hK : Measurable K := measurable_bridgeEndpointKernel b t (hw t)
  have hv (i : Time) : Measurable (fun ω : P ↦ ω i) := (continuous_eval_const i).measurable
  have hR : Measurable R := measurable_pathEndpoints b
  have hF : Measurable F := ((hw s).mul hf).comp measurable_fst |>.mul
    (((hw t).comp measurable_snd).mul ((hB h).comp ((hv 0).comp measurable_fst |>.prodMk ((hv 1).comp measurable_snd))))
  have hG : Measurable G := measurable_fst.prodMk ((freeTrajectory_continuous b.particles b.side t).measurable.comp
    (measurable_snd.prodMk ((hv 1).comp measurable_fst)))
  have hMeasD : Measurable D := by
    let S (p : LabelledEndpoints b × CoordinatePaths b.particles) := freeTrajectory b.particles b.side t p.2 p.1.2
    have hS : Measurable S := (freeTrajectory_continuous b.particles b.side t).measurable.comp
      (measurable_snd.prodMk measurable_fst.snd)
    exact ((hw t).comp hS |>.mul ((hB h).comp (measurable_fst.fst.prodMk ((hv 1).comp hS)))).lintegral_prod_right'
  have hMeasM : Measurable M :=
    ((hK.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      ((hB h).comp (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'
  have hDM : D =ᵐ[EndpointVolume b] M := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hMeasD hMeasM)).mpr
    exact Eventually.of_forall (fun X ↦ freeWienerEndpointAverage_eq_kernelRow_ae b ht (hw t)
      ((hB h).comp (measurable_const.prodMk measurable_snd) : Measurable (fun q : LabelledEndpoints b ↦ B h (X, q.2))))
  have hMB : M =ᵐ[EndpointVolume b] fun p ↦ B (t + h) (p.2, p.1) := by
    have hSwap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
    filter_upwards [hSwap.ae (ofReal_symmetrizedHeatKernel_add_ae_labelled_left b v ht hh)] with p hp
    exact hp.symm
  have hEnd : (freePathLaw b.particles b.side s).map R ≪ EndpointVolume b := by
    have he := weightedEndpointLaw_eq_withDensity b hs (w := fun _ ↦ 1) measurable_const
    rw [withDensity_const, one_smul] at he
    rw [show R = pathEndpoints b from rfl, he]
    exact withDensity_absolutelyContinuous _ _
  have hPull := ae_of_ae_map hR.aemeasurable (hEnd.ae_le (hDM.trans hMB))
  let split := fun ω ↦ (configurationPrefix b.particles b.side u ω, configurationSuffix b.particles b.side u ω)
  have hSplit : Measurable split := ((configurationPrefix_continuous b.particles b.side u).prodMk
    (configurationSuffix_continuous b.particles b.side u)).measurable
  calc
    _ = ∫⁻ ω, F (split ω) ∂freePathLaw b.particles b.side (s + t) := by
      apply lintegral_congr
      intro ω
      have h₀ : (split ω).1 0 = ω 0 := by simp [split, configurationPrefix]
      have h₁ : (split ω).2 1 = ω 1 := by simp [split, configurationSuffix]
      change w (s + t) ω * (B h (R ω) * f (split ω).1) = _
      have hWeight : w (s + t) ω = w s (split ω).1 * w t (split ω).2 :=
        congrFun (hardSpherePathWeight_splitTime b a hs ht) ω
      rw [hWeight]
      dsimp only [F, R, pathEndpoints]
      rw [h₀, h₁]
      ac_rfl
    _ = ∫⁻ p, F (G p) ∂(freePathLaw b.particles b.side s).prod W := by
      rw [← lintegral_map hF hSplit, show (freePathLaw b.particles b.side (s + t)).map split =
        ((freePathLaw b.particles b.side s).prod W).map G from map_freePathLaw_split_repack b hs ht, lintegral_map hF hG]
    _ = ∫⁻ ω, (w s ω * f ω) * D (R ω) ∂freePathLaw b.particles b.side s := by
      have hProd := lintegral_prod (μ := freePathLaw b.particles b.side s) (ν := W) (fun p ↦ F (G p))
        (show AEMeasurable (fun p ↦ F (G p)) _ from (hF.comp hG).aemeasurable)
      rw [hProd]
      apply lintegral_congr
      intro ω
      let V := fun p ↦ freeTrajectory b.particles b.side t p (ω 1)
      have hV : Measurable V := (freeTrajectory_continuous b.particles b.side t).measurable.comp
        (measurable_id.prodMk measurable_const)
      have hQV : Measurable (fun p ↦ w t (V p) * B h (ω 0, V p 1)) :=
        ((hw t).comp hV).mul ((hB h).comp (measurable_const.prodMk ((hv 1).comp hV)))
      exact lintegral_const_mul (μ := W) (w s ω * f ω) hQV
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hPull] with ω hω
      rw [hω]
      change (w s ω * f ω) * B (t + h) (ω 1, ω 0) = w s ω * (B (t + h) (ω 1, ω 0) * f ω)
      ac_rfl

/-- The exact canonical density of a short arm. Its remaining interaction
occurs during the arm itself and its complementary factor is the bosonic
heat kernel for the rest of the period. -/
def canonicalColdArcDensity (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (s : ℝ)
    (ω : ConfigurationPath b.particles b.side) : ℝ≥0∞ :=
  (ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T))⁻¹ *
    (interactionPathWeight b (.hardSphere a) s ω *
      ENNReal.ofReal (symmetrizedHeatKernel b (.hardSphere a) (T.val⁻¹ - s) (ω 1, ω 0)))

theorem measurable_canonicalColdArcDensity (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) (s : ℝ) :
    Measurable (canonicalColdArcDensity b a T s) :=
  ((measurable_interactionPathWeight b (.hardSphere a) s).mul
    ((measurable_symmetrizedHeatKernel b (.hardSphere a) (T.val⁻¹ - s)).ennreal_ofReal.comp
      ((continuous_eval_const (1 : Time)).measurable.prodMk (continuous_eval_const (0 : Time)).measurable))).const_mul _

theorem map_canonicalHalfPathMeasure_coldPrefix_eq_withDensity (b : Box) (a : {a : ℝ // 0 < a})
    (T : Temperature) (s : ℝ) (hs : 0 < s) (hShort : s < T.val⁻¹ / 2) :
    (canonicalHalfPathMeasure b (.hardSphere a) T).map
      (configurationPrefix b.particles b.side (canonicalColdArmClock T s hs hShort)) =
      (freePathLaw b.particles b.side s).withDensity (canonicalColdArcDensity b a T s) := by
  refine Measure.ext_of_lintegral _ (fun f hf ↦ ?_)
  let h := T.val⁻¹ / 2
  let t := h - s
  have hh : 0 < h := hs.trans hShort
  have ht : 0 < t := sub_pos.mpr hShort
  let u := canonicalColdArmClock T s hs hShort
  let P := configurationPrefix b.particles b.side u
  let z := (ENNReal.ofReal (interactionPartitionFunction b (.hardSphere a) T))⁻¹
  have hTime : s + t = h := by dsimp only [t]; ring
  have hRest : t + h = T.val⁻¹ - s := by dsimp only [t, h]; ring
  have hPrefix := (configurationPrefix_continuous b.particles b.side u).measurable
  have hDensity : Measurable (canonicalHalfPathDensity b (.hardSphere a) T) :=
    ((measurable_interactionPathWeight b (.hardSphere a) h).mul
      ((measurable_symmetrizedHeatKernel b (.hardSphere a) h).ennreal_ofReal.comp (measurable_pathEndpoints b))).const_mul _
  change (∫⁻ ω, f ω ∂(canonicalHalfPathMeasure b (.hardSphere a) T).map P) =
    ∫⁻ ω, f ω ∂(freePathLaw b.particles b.side s).withDensity (canonicalColdArcDensity b a T s)
  rw [lintegral_map hf hPrefix, canonicalHalfPathMeasure_eq_withDensity]
  have hfP : Measurable (fun ω ↦ f (P ω)) := hf.comp hPrefix
  rw [lintegral_withDensity_eq_lintegral_mul _ hDensity hfP,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_canonicalColdArcDensity b a T s) hf]
  have hEq := lintegral_freePathLaw_prefix_complement b a hs ht hh hf
  change (∫⁻ ω, interactionPathWeight b (.hardSphere a) (s + t) ω *
      (ENNReal.ofReal (symmetrizedHeatKernel b (.hardSphere a) h (pathEndpoints b ω)) * f (P ω))
      ∂freePathLaw b.particles b.side (s + t)) = _ at hEq
  rw [hTime, hRest] at hEq
  simp only [Pi.mul_apply, canonicalHalfPathDensity, canonicalColdArcDensity, mul_assoc]
  change (∫⁻ ω, z * (interactionPathWeight b (.hardSphere a) h ω *
      (ENNReal.ofReal (symmetrizedHeatKernel b (.hardSphere a) h (pathEndpoints b ω)) * f (P ω)))
      ∂freePathLaw b.particles b.side h) = _
  have hRight : Measurable (fun ω ↦ interactionPathWeight b (.hardSphere a) s ω *
      (ENNReal.ofReal (symmetrizedHeatKernel b (.hardSphere a) (T.val⁻¹ - s) (ω 1, ω 0)) * f ω)) :=
    (measurable_interactionPathWeight b (.hardSphere a) s).mul
      (((measurable_symmetrizedHeatKernel b (.hardSphere a) _).ennreal_ofReal.comp
        ((continuous_eval_const (1 : Time)).measurable.prodMk (continuous_eval_const (0 : Time)).measurable)).mul hf)
  have hLeft : Measurable (fun ω ↦ interactionPathWeight b (.hardSphere a) h ω *
      (ENNReal.ofReal (symmetrizedHeatKernel b (.hardSphere a) h (pathEndpoints b ω)) * f (P ω))) :=
    (measurable_interactionPathWeight b (.hardSphere a) h).mul
      (((measurable_symmetrizedHeatKernel b (.hardSphere a) h).ennreal_ofReal.comp
        (measurable_pathEndpoints b)).mul (hf.comp hPrefix))
  rw [lintegral_const_mul _ hLeft, lintegral_const_mul _ hRight, hEq]

end
end BoseEinstein
