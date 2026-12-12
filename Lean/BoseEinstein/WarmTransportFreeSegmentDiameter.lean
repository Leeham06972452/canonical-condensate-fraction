import BoseEinstein.CanonicalWholePeriodMarkDiameterTail
import BoseEinstein.CanonicalColdBridgeOscillation

/-! Free two-anchor mass for a whole-period segment with a marked midpoint. -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped Classical ENNReal

open private freeEndpoint_mul_lintegral_pinned_eq_weighted from BoseEinstein.CanonicalColdWeightedBridgeSplit
open private bridgeEndpointKernel_add_weight from BoseEinstein.CanonicalColdMeshBridgeMoment
open private coldArcProjectedOscillation_reverse from BoseEinstein.CanonicalColdBridgeOscillation

noncomputable section

private theorem bridgeEndpointKernel_midpointProduct (b : Box) {t : ℝ} (ht : 0 < t)
    (e : LabelledEndpoints b) (g : Configuration b → ℝ≥0∞)
    (f₁ f₂ : ConfigurationPath b.particles b.side → ℝ≥0∞)
    (hg : Measurable g) (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    let u := subperiodCutTime t t ht ht
    bridgeEndpointKernel b (t + t) (fun ω ↦ g (ω u) *
      (f₁ (configurationPrefix b.particles b.side u ω) *
        f₂ (configurationSuffix b.particles b.side u ω))) e =
      ∫⁻ x, g x * (bridgeEndpointKernel b t f₁ (e.1, x) *
        bridgeEndpointKernel b t f₂ (x, e.2)) := by
  intro u
  let F (p : SubperiodCutPaths b) := g p.1 * (f₁ p.2.1 * f₂ p.2.2)
  have hF : Measurable F := (hg.comp measurable_fst).mul ((h₁.comp measurable_snd.fst).mul
    (h₂.comp measurable_snd.snd))
  have hComp : Measurable (fun ω ↦ F (subperiodCutPaths b u ω)) :=
    hF.comp (measurable_subperiodCutPaths b u)
  have hCut := freePinnedPathLaw_subperiodCut b ht ht e hF
  dsimp only at hCut
  rw [freeEndpoint_mul_lintegral_pinned_eq_weighted b (add_pos ht ht) e hComp] at hCut
  refine hCut.trans ?_
  apply lintegral_congr
  intro x
  let μ₁ := freePinnedPathLaw b t (e.1, x)
  let μ₂ := freePinnedPathLaw b t (x, e.2)
  let k₁ := bridgeEndpointKernel b t (fun _ ↦ 1) (e.1, x)
  let k₂ := bridgeEndpointKernel b t (fun _ ↦ 1) (x, e.2)
  have _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_freePinnedPathLaw b ht _
  have h12 : Measurable (fun p : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side ↦
      f₁ p.1 * f₂ p.2) := (h₁.comp measurable_fst).mul (h₂.comp measurable_snd)
  change (k₁ * k₂) * (∫⁻ p, g x * (f₁ p.1 * f₂ p.2) ∂μ₁.prod μ₂) = _
  rw [lintegral_const_mul (g x) h12, lintegral_prod_mul h₁.aemeasurable h₂.aemeasurable]
  calc
    _ = g x * ((k₁ * ∫⁻ p, f₁ p ∂μ₁) * (k₂ * ∫⁻ p, f₂ p ∂μ₂)) := by ac_rfl
    _ = _ := by
      rw [freeEndpoint_mul_lintegral_pinned_eq_weighted b ht _ h₁,
        freeEndpoint_mul_lintegral_pinned_eq_weighted b ht _ h₂]

set_option maxHeartbeats 1500000 in
private theorem lintegral_endpointVolume_midpointProduct (b : Box) {t : ℝ} (ht : 0 < t)
    (g : Configuration b → ℝ≥0∞) (f₁ f₂ : ConfigurationPath b.particles b.side → ℝ≥0∞)
    (hg : Measurable g) (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    let u := subperiodCutTime t t ht ht
    (∫⁻ e, bridgeEndpointKernel b (t + t) (fun ω ↦ g (ω u) *
      (f₁ (configurationPrefix b.particles b.side u ω) *
        f₂ (configurationSuffix b.particles b.side u ω))) e ∂EndpointVolume b) =
      ∫⁻ x, g x * ((∫⁻ y, bridgeEndpointKernel b t f₁ (y, x)) *
        (∫⁻ z, bridgeEndpointKernel b t f₂ (x, z))) := by
  intro u
  let F (p : LabelledEndpoints b × Configuration b) :=
    g p.2 * (bridgeEndpointKernel b t f₁ (p.1.1, p.2) * bridgeEndpointKernel b t f₂ (p.2, p.1.2))
  have hF : Measurable F := (hg.comp measurable_snd).mul
    (((measurable_bridgeEndpointKernel b t h₁).comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((measurable_bridgeEndpointKernel b t h₂).comp (measurable_snd.prodMk measurable_fst.snd)))
  trans ∫⁻ e, ∫⁻ x, F (e, x) ∂volume ∂EndpointVolume b
  · exact lintegral_congr fun e ↦ bridgeEndpointKernel_midpointProduct b ht e g f₁ f₂ hg h₁ h₂
  rw [lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr
  intro x
  change (∫⁻ e, g x * (bridgeEndpointKernel b t f₁ (e.1, x) * bridgeEndpointKernel b t f₂ (x, e.2))
      ∂EndpointVolume b) = _
  have hA : Measurable (fun y : Configuration b ↦ bridgeEndpointKernel b t f₁ (y, x)) :=
    (measurable_bridgeEndpointKernel b t h₁).comp (measurable_id.prodMk measurable_const)
  have hB : Measurable (fun z : Configuration b ↦ bridgeEndpointKernel b t f₂ (x, z)) :=
    (measurable_bridgeEndpointKernel b t h₂).comp (measurable_const.prodMk measurable_id)
  have hAB : Measurable (fun e : LabelledEndpoints b ↦
      bridgeEndpointKernel b t f₁ (e.1, x) * bridgeEndpointKernel b t f₂ (x, e.2)) :=
    (hA.comp measurable_fst).mul (hB.comp measurable_snd)
  rw [lintegral_const_mul (g x) hAB, lintegral_prod_mul hA.aemeasurable hB.aemeasurable]

private theorem torusDistance_freeTrajectory_le_liftedSeparation (L : SideLength) (t : ℝ)
    (X : Configuration ⟨1, L⟩) (β : CoordinatePaths 1) (u v : Time) :
    torusDistance L (freeTrajectory 1 L t β X u 0) (freeTrajectory 1 L t β X v 0) ≤
      liftedSeparation (scaledWienerPath t β) u v := by
  refine le_trans ?_ (liftedEuclideanSeparation_le _ _ _)
  unfold torusDistance liftedEuclideanSeparation
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  rw [← sq_abs (scaledWienerPath t β (0, j) u - scaledWienerPath t β (0, j) v)]
  apply pow_le_pow_left₀ dist_nonneg _ 2
  let a := scaledWienerPath t β (0, j) u
  let b := scaledWienerPath t β (0, j) v
  change dist (X 0 j + (a : AddCircle L.val)) (X 0 j + (b : AddCircle L.val)) ≤ |a - b|
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

set_option maxHeartbeats 3500000 in
/-- Integrating out both free segment anchors gives a Gaussian diameter
bound weighted by the exact volume of the central marked region. -/
theorem exists_lintegral_wholePeriodMarkPinnedChainMass_le :
    ∃ (c : ℝ) (C : ℝ≥0∞), 0 < c ∧ C < ∞ ∧
      ∀ (L : SideLength) (T : Temperature) (k : ℕ) {A : Set (Torus L)}, MeasurableSet A →
        ∀ {R : ℝ}, 0 ≤ R → ∀ (α : Icc (0 : ℝ) 1),
        (∫⁻ e, wholePeriodMarkPinnedChainMass L T k A R α e ∂EndpointVolume ⟨1, L⟩) ≤
          (unitInterval.toNNReal α : ℝ≥0∞) * (volume : Measure (Torus L)) A *
            (C * ENNReal.ofReal (Real.exp (-c * R ^ 2 / wholePeriodSegmentDuration T k))) := by
  obtain ⟨c, C, hc, hC, hTail⟩ := exists_wiener_liftedDiameter_tail
  refine ⟨c / 2, C + C, by positivity, ENNReal.add_lt_top.mpr ⟨hC, hC⟩, ?_⟩
  intro L T k A hA R hR α
  let b : Box := ⟨1, L⟩
  let t := wholePeriodSegmentDuration T k / 2
  have ht : 0 < t := div_pos (wholePeriodSegmentDuration_pos T k) (by norm_num)
  have hTime : t + t = wholePeriodSegmentDuration T k := by unfold t; ring
  let u := subperiodCutTime t t ht ht
  have hu : u = wholePeriodMidpoint := by
    apply Subtype.ext
    change t / (t + t) = 1 / 2
    field_simp
    ring
  let E := coldArcProjectedOscillation L t (t + t) (R / 2)
  let α₀ : ℝ≥0∞ := unitInterval.toNNReal α
  let B : Set (Configuration b) := (fun x : Configuration b ↦ x 0) ⁻¹' A
  let g : Configuration b → ℝ≥0∞ := B.indicator (fun _ ↦ α₀)
  let f : ConfigurationPath 1 L → ℝ≥0∞ := E.indicator 1
  let F (ω : ConfigurationPath 1 L) := g (ω u) * f (configurationPrefix 1 L u ω)
  let G (ω : ConfigurationPath 1 L) := g (ω u) * f (configurationSuffix 1 L u ω)
  let M := ENNReal.ofReal (Real.exp (-c * (R / 2) ^ 2 / t))
  have hB : MeasurableSet B := measurable_pi_apply 0 hA
  have hg : Measurable g := measurable_const.indicator hB
  have hE : MeasurableSet E := (isOpen_coldArcProjectedOscillation L t (t + t) (R / 2)).measurableSet
  have hf : Measurable f := measurable_const.indicator hE
  have hF : Measurable F := (hg.comp (continuous_eval_const u).measurable).mul
    (hf.comp (configurationPrefix_continuous 1 L u).measurable)
  have hG : Measurable G := (hg.comp (continuous_eval_const u).measurable).mul
    (hf.comp (configurationSuffix_continuous 1 L u).measurable)
  have hPoint (ω : ConfigurationPath 1 L) : wholePeriodMarkDiameterWeight L A R α ω ≤ F ω + G ω := by
    by_cases h : ω ∈ wholePeriodMarkDiameterEvent L A R
    · rw [wholePeriodMarkDiameterWeight, indicator_of_mem h]
      have hRoot : ω u ∈ B := by rw [hu]; exact h.1
      obtain ⟨s, q, hdist⟩ := h.2
      have hSpan : (t + t) * |(s : ℝ) - (q : ℝ)| ≤ t + t := by
        have hAbs : |(s : ℝ) - (q : ℝ)| ≤ 1 := abs_le.mpr
          ⟨by linarith only [s.property.1, q.property.2], by linarith only [s.property.2, q.property.1]⟩
        exact mul_le_of_le_one_right (by positivity) hAbs
      rcases coldArcProjectedOscillation_split L ht (t + t) R ω ⟨s, q, hSpan, hdist⟩ with hLeft | hRight
      · have hIn : configurationPrefix 1 L u ω ∈ E := hLeft
        unfold F g f
        rw [indicator_of_mem hRoot, indicator_of_mem hIn]
        simp only [Pi.one_apply, mul_one]
        exact le_self_add
      · have hIn : configurationSuffix 1 L u ω ∈ E := hRight
        unfold G g f
        rw [indicator_of_mem hRoot, indicator_of_mem hIn]
        simp only [Pi.one_apply, mul_one]
        exact le_add_self
    · rw [wholePeriodMarkDiameterWeight, indicator_of_notMem h]
      exact zero_le
  have hRow (x : Configuration b) : (∫⁻ y, bridgeEndpointKernel b t f (x, y)) ≤ C * M := by
    rw [lintegral_bridgeEndpointKernel_row_eq_fixedStart b ht hf]
    have hMeas : Measurable (fun p : CoordinatePaths 1 ↦ freeTrajectory 1 L t p x) :=
      (freeTrajectory_continuous 1 L t).measurable.comp (measurable_id.prodMk measurable_const)
    let D : Set (CoordinatePaths 1) := {p | freeTrajectory 1 L t p x ∈ E}
    have hD : MeasurableSet D := hMeas hE
    change (∫⁻ p, D.indicator 1 p ∂coordinateWiener 1) ≤ _
    rw [lintegral_indicator_one hD]
    refine (measure_mono (t := {p | ∃ s q : Time, R / 2 <
      liftedSeparation (scaledWienerPath t p) s q}) ?_).trans (hTail ht (by positivity))
    rintro p ⟨s, q, _, hdist⟩
    exact ⟨s, q, hdist.trans_le (torusDistance_freeTrajectory_le_liftedSeparation L t x p s q)⟩
  have hCol (x : Configuration b) : (∫⁻ y, bridgeEndpointKernel b t f (y, x)) ≤ C * M := by
    have hRev : f ∘ reverseConfigurationPath 1 L = f := by
      funext ω
      simp only [f, E, Function.comp_apply, indicator, coldArcProjectedOscillation_reverse, Pi.one_apply]
    have hSwap (y : Configuration b) : bridgeEndpointKernel b t f (y, x) = bridgeEndpointKernel b t f (x, y) := by
      have h := bridgeEndpointKernel_comp_reverse b t (y, x) hf
      rwa [hRev] at h
    simp_rw [hSwap]
    exact hRow x
  have hRowOne (x : Configuration b) : (∫⁻ y, bridgeEndpointKernel b t (fun _ ↦ 1) (x, y)) = 1 := by
    rw [lintegral_bridgeEndpointKernel_row_eq_fixedStart b ht measurable_const]
    simp
  have hColOne (x : Configuration b) : (∫⁻ y, bridgeEndpointKernel b t (fun _ ↦ 1) (y, x)) = 1 := by
    have hSwap (y : Configuration b) :
        bridgeEndpointKernel b t (fun _ ↦ 1) (y, x) = bridgeEndpointKernel b t (fun _ ↦ 1) (x, y) :=
      bridgeEndpointKernel_comp_reverse b t (y, x) measurable_const
    simp_rw [hSwap]
    exact hRowOne x
  have hVol : (volume : Measure (Configuration b)) B = (volume : Measure (Torus L)) A :=
    (measurePreserving_singletonConfiguration_apply b).measure_preimage hA.nullMeasurableSet
  have hLeft : (∫⁻ e, bridgeEndpointKernel b (t + t) F e ∂EndpointVolume b) ≤
      α₀ * (volume : Measure (Torus L)) A * (C * M) := by
    have h := lintegral_endpointVolume_midpointProduct b ht g f (fun _ ↦ 1) hg hf measurable_const
    dsimp only at h
    simp only [mul_one, hRowOne] at h
    rw [show (∫⁻ e, bridgeEndpointKernel b (t + t) F e ∂EndpointVolume b) = _ from h]
    refine (lintegral_mono fun x ↦ mul_le_mul' le_rfl (hCol x)).trans_eq ?_
    rw [lintegral_mul_const _ hg, lintegral_indicator_const hB, hVol]
  have hRight : (∫⁻ e, bridgeEndpointKernel b (t + t) G e ∂EndpointVolume b) ≤
      α₀ * (volume : Measure (Torus L)) A * (C * M) := by
    have h := lintegral_endpointVolume_midpointProduct b ht g (fun _ ↦ 1) f hg measurable_const hf
    dsimp only at h
    simp only [one_mul, hColOne] at h
    rw [show (∫⁻ e, bridgeEndpointKernel b (t + t) G e ∂EndpointVolume b) = _ from h]
    refine (lintegral_mono fun x ↦ mul_le_mul' le_rfl (hRow x)).trans_eq ?_
    rw [lintegral_mul_const _ hg, lintegral_indicator_const hB, hVol]
  have hDom (e : LabelledEndpoints b) :
      wholePeriodMarkPinnedChainMass L T k A R α e ≤
        bridgeEndpointKernel b (t + t) F e + bridgeEndpointKernel b (t + t) G e := by
    rw [lintegral_wholePeriodMarkPieceWeight_eq_bridgeEndpointKernel L T k hA R α e, ← hTime,
      ← bridgeEndpointKernel_add_weight b (add_pos ht ht) e hF hG]
    exact bridgeEndpointKernel_mono_weight b (t + t) e hPoint
  refine (lintegral_mono hDom).trans ?_
  rw [lintegral_add_left (measurable_bridgeEndpointKernel b (t + t) hF)]
  refine (add_le_add hLeft hRight).trans_eq ?_
  have hExp : -c * (R / 2) ^ 2 / t = -(c / 2) * R ^ 2 / wholePeriodSegmentDuration T k := by
    dsimp only [t]
    ring
  rw [← hExp, add_mul, mul_add]

end
end BoseEinstein.MarkedSegment
