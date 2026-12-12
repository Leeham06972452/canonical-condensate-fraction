import BoseEinstein.SparseProbeTiltedBathArc
import BoseEinstein.CanonicalMarkedColdArcLaw

/-! # Recutting the physical tilted bath path at an arbitrary short interval -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private measurable_staticInteractionWeight measurable_wholePeriodInteractingFieldKernel
  staticInteractionWeight_splitTime wholePeriodInteractingFieldKernel_swap_relabel
  from BoseEinstein.SparseFieldTiltedStationarity
open private map_freePathLaw_split_repack from BoseEinstein.CanonicalMarkedColdArcLaw
open private interactionPathWeight_reverse_wholePeriod from BoseEinstein.OpenArmWholePeriodElementaryLaw

noncomputable section

/-- Observe duration `s` and retain the complementary interaction for
duration `h`, with the normalization of the original tilted sector. -/
def sparseProbeTiltedArcDensity (b : Box) (v : Interaction) (T : Temperature)
    (w : Torus b.side → ℝ) (s h : ℝ) (ω : ConfigurationPath b.particles b.side) : ℝ≥0∞ :=
  (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹ *
    staticInteractionWeight b v w s ω *
    sparseProbeTiltedClosingKernel b v w h (pathEndpoints b ω)

theorem measurable_sparseProbeTiltedArcDensity (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) (s h : ℝ) :
    Measurable (sparseProbeTiltedArcDensity b v T w s h) :=
  ((measurable_staticInteractionWeight b v hw s).const_mul _).mul
    ((measurable_sparseProbeTiltedClosingKernel b v hw h).comp (measurable_pathEndpoints b))

private theorem sparseProbeTiltedClosingKernel_symm (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (s : ℝ) (e : LabelledEndpoints b) :
    sparseProbeTiltedClosingKernel b v w s e.swap = sparseProbeTiltedClosingKernel b v w s e := by
  unfold sparseProbeTiltedClosingKernel
  congr 1
  let P := Equiv.Perm (Fin b.particles)
  let K := wholePeriodInteractingFieldKernel b v s w
  calc
    _ = ∑ σ : P, K (e.1, relabelConfiguration b σ.symm e.2) :=
      Finset.sum_congr rfl (fun σ _ ↦ wholePeriodInteractingFieldKernel_swap_relabel b v s hw σ e.2 e.1)
    _ = _ := Equiv.sum_comp (Equiv.inv P) (fun σ ↦ K (e.1, relabelConfiguration b σ e.2))

set_option maxHeartbeats 1000000 in
private theorem sparseProbeTiltedClosingKernel_integral_add_ae (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {t h : ℝ} (ht : 0 < t) (hh : 0 < h) :
    (fun p : LabelledEndpoints b ↦ ∫⁻ Y, wholePeriodInteractingFieldKernel b v t w (p.2, Y) *
      sparseProbeTiltedClosingKernel b v w h (p.1, Y)) =ᵐ[EndpointVolume b]
      sparseProbeTiltedClosingKernel b v w (t + h) := by
  let K (d : ℝ) := wholePeriodInteractingFieldKernel b v d w
  let V : Measure (Configuration b) := volume
  let P := Equiv.Perm (Fin b.particles)
  let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  have hK (d : ℝ) : Measurable (K d) := measurable_wholePeriodInteractingFieldKernel b v hw d
  have hCompose (σ : P) : ∀ᵐ p ∂EndpointVolume b,
      K (t + h) (p.2, relabelConfiguration b σ p.1) =
        ∫⁻ Y, K t (p.2, Y) * K h (Y, relabelConfiguration b σ p.1) ∂V := by
    have hPres := ((MeasurePreserving.id V).prod (measurePreserving_relabelConfiguration b σ)).comp
      (Measure.measurePreserving_swap (μ := V) (ν := V))
    exact hPres.quasiMeasurePreserving.ae (wholePeriodInteractingFieldKernel_add_ae b v ht hh hw hC)
  have hAll := ae_all_iff.mpr hCompose
  filter_upwards [hAll] with p hp
  rw [← sparseProbeTiltedClosingKernel_symm b v hw (t + h) p]
  have hMeas (σ : P) : Measurable (fun Y ↦ K t (p.2, Y) * K h (Y, relabelConfiguration b σ p.1)) :=
    ((hK t).comp (measurable_const.prodMk measurable_id)).mul
      ((hK h).comp (measurable_id.prodMk measurable_const))
  calc
    _ = ∫⁻ Y, c * ∑ σ : P, K t (p.2, Y) * K h (Y, relabelConfiguration b σ p.1) := by
      apply lintegral_congr
      intro Y
      rw [sparseProbeTiltedClosingKernel, mul_left_comm, Finset.mul_sum]
      congr 1
      calc
        _ = ∑ σ : P, K t (p.2, Y) * K h (Y, relabelConfiguration b σ.symm p.1) :=
          Finset.sum_congr rfl (fun σ _ ↦ congrArg (K t (p.2, Y) * ·)
            (wholePeriodInteractingFieldKernel_swap_relabel b v h hw σ p.1 Y))
        _ = _ := Equiv.sum_comp (Equiv.inv P)
          (fun σ ↦ K t (p.2, Y) * K h (Y, relabelConfiguration b σ p.1))
    _ = _ := by
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun σ _ ↦ hMeas σ)),
        lintegral_finsetSum _ (fun σ _ ↦ hMeas σ)]
      unfold sparseProbeTiltedClosingKernel
      exact congrArg (c * ·) (Finset.sum_congr rfl (fun σ _ ↦ (hp σ).symm))

set_option maxHeartbeats 1300000 in
private theorem lintegral_sparseProbeTiltedArc_prefix (b : Box) (v : Interaction)
    (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {s t h : ℝ} (hs : 0 < s) (ht : 0 < t) (hh : 0 < h)
    {g : ConfigurationPath b.particles b.side → ℝ≥0∞} (hg : Measurable g) :
    let U := configurationPrefix b.particles b.side (splitTime s t hs ht)
    (∫⁻ ω, g (U ω) ∂(freePathLaw b.particles b.side (s + t)).withDensity
      (sparseProbeTiltedArcDensity b v T w (s + t) h)) =
      ∫⁻ ω, g ω ∂(freePathLaw b.particles b.side s).withDensity
        (sparseProbeTiltedArcDensity b v T w s (t + h)) := by
  intro U
  let V := configurationSuffix b.particles b.side (splitTime s t hs ht)
  let W := staticInteractionWeight b v w
  let K := sparseProbeTiltedClosingKernel b v w
  let z := (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹
  let P := ConfigurationPath b.particles b.side
  let S (ω : P) := (U ω, V ω)
  let F (p : P × P) := (z * W s p.1 * g p.1) * (W t p.2 * K h (p.1 0, p.2 1))
  let G (p : P × CoordinatePaths b.particles) := (p.1, freeTrajectory b.particles b.side t p.2 (p.1 1))
  let B (e : LabelledEndpoints b) := freeWienerEndpointAverage b t (W t) (fun q ↦ K h (e.1, q.2)) e.2
  let J (e : LabelledEndpoints b) :=
    ∫⁻ Y, wholePeriodInteractingFieldKernel b v t w (e.2, Y) * K h (e.1, Y)
  have hW (d : ℝ) := measurable_staticInteractionWeight b v hw d
  have hK (d : ℝ) := measurable_sparseProbeTiltedClosingKernel b v hw d
  have hEval (u : Time) : Measurable (fun ω : P ↦ ω u) := (continuous_eval_const u).measurable
  have hU : Measurable U := (configurationPrefix_continuous _ _ _).measurable
  have hS : Measurable S := hU.prodMk (configurationSuffix_continuous _ _ _).measurable
  have hF : Measurable F := (((hW s).const_mul z).mul hg |>.comp measurable_fst).mul
    (((hW t).comp measurable_snd).mul ((hK h).comp
      (((hEval 0).comp measurable_fst).prodMk ((hEval 1).comp measurable_snd))))
  have hG : Measurable G := measurable_fst.prodMk ((freeTrajectory_continuous b.particles b.side t).measurable.comp
    (measurable_snd.prodMk ((hEval 1).comp measurable_fst)))
  have hB : Measurable B := by
    let A (p : LabelledEndpoints b × CoordinatePaths b.particles) := freeTrajectory b.particles b.side t p.2 p.1.2
    have hA : Measurable A := (freeTrajectory_continuous b.particles b.side t).measurable.comp
      (measurable_snd.prodMk measurable_fst.snd)
    exact (((hW t).comp hA).mul
      ((hK h).comp (measurable_fst.fst.prodMk ((hEval 1).comp hA)))).lintegral_prod_right'
  have hJ : Measurable J :=
    (((measurable_wholePeriodInteractingFieldKernel b v hw t).comp (measurable_fst.snd.prodMk measurable_snd)).mul
      ((hK h).comp (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'
  have hBJ : B =ᵐ[EndpointVolume b] J := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hB hJ)).mpr
    exact Eventually.of_forall (fun x ↦ freeWienerEndpointAverage_eq_kernelRow_ae b ht (hW t)
      ((hK h).comp (measurable_const.prodMk measurable_snd) : Measurable (fun q : LabelledEndpoints b ↦ K h (x, q.2))))
  have hEnd : (freePathLaw b.particles b.side s).map (pathEndpoints b) ≪ EndpointVolume b := by
    have he := weightedEndpointLaw_eq_withDensity b hs (w := fun _ ↦ 1) measurable_const
    rw [withDensity_const, one_smul] at he
    rw [he]
    exact withDensity_absolutelyContinuous _ _
  have hPull := ae_of_ae_map (measurable_pathEndpoints b).aemeasurable
    (hEnd.ae_le (hBJ.trans (sparseProbeTiltedClosingKernel_integral_add_ae b v hw hC ht hh)))
  have hTest : Measurable (fun ω ↦ g (U ω)) := hg.comp hU
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_sparseProbeTiltedArcDensity b v T hw _ _) hTest,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_sparseProbeTiltedArcDensity b v T hw _ _) hg]
  calc
    _ = ∫⁻ ω, F (S ω) ∂freePathLaw b.particles b.side (s + t) := by
      apply lintegral_congr
      intro ω
      have h₀ : U ω 0 = ω 0 := by simp [U, configurationPrefix]
      have h₁ : V ω 1 = ω 1 := by simp [V, configurationSuffix]
      have hWeight : W (s + t) ω = W s (U ω) * W t (V ω) :=
        staticInteractionWeight_splitTime b v hs ht hw hC ω
      change (z * W (s + t) ω * K h (ω 0, ω 1)) * g (U ω) =
        (z * W s (U ω) * g (U ω)) * (W t (V ω) * K h (U ω 0, V ω 1))
      rw [h₀, h₁, hWeight]
      ac_rfl
    _ = ∫⁻ p, F (G p) ∂(freePathLaw b.particles b.side s).prod (coordinateWiener b.particles) := by
      rw [← lintegral_map hF hS, show (freePathLaw b.particles b.side (s + t)).map S =
        ((freePathLaw b.particles b.side s).prod (coordinateWiener b.particles)).map G from
        map_freePathLaw_split_repack b hs ht, lintegral_map hF hG]
    _ = ∫⁻ ω, (z * W s ω * g ω) * B (pathEndpoints b ω) ∂freePathLaw b.particles b.side s := by
      have hFG : Measurable (fun p ↦ F (G p)) := hF.comp hG
      rw [lintegral_prod _ hFG.aemeasurable]
      apply lintegral_congr
      intro ω
      let A := fun f ↦ freeTrajectory b.particles b.side t f (ω 1)
      have hA : Measurable A := (freeTrajectory_continuous b.particles b.side t).measurable.comp
        (measurable_id.prodMk measurable_const)
      have hSection : Measurable (fun f ↦ W t (A f) * K h (ω 0, A f 1)) :=
        ((hW t).comp hA).mul ((hK h).comp (measurable_const.prodMk ((hEval 1).comp hA)))
      exact lintegral_const_mul (z * W s ω * g ω) hSection
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hPull] with ω hω
      rw [hω]
      change (z * W s ω * g ω) * K (t + h) (pathEndpoints b ω) =
        (z * W s ω * K (t + h) (pathEndpoints b ω)) * g ω
      ac_rfl

theorem map_sparseProbeTiltedArc_prefix (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {s t h : ℝ} (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) :
    ((freePathLaw b.particles b.side (s + t)).withDensity (sparseProbeTiltedArcDensity b v T w (s + t) h)).map
      (configurationPrefix b.particles b.side (splitTime s t hs ht)) =
      (freePathLaw b.particles b.side s).withDensity (sparseProbeTiltedArcDensity b v T w s (t + h)) := by
  refine Measure.ext_of_lintegral _ (fun g hg ↦ ?_)
  rw [lintegral_map hg (configurationPrefix_continuous _ _ _).measurable]
  exact lintegral_sparseProbeTiltedArc_prefix b v T hw hC hs ht hh hg

private theorem sparseProbeTiltedArcDensity_reverse (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) (t h : ℝ) (ω : ConfigurationPath b.particles b.side) :
    sparseProbeTiltedArcDensity b v T w t h (reverseConfigurationPath b.particles b.side ω) =
      sparseProbeTiltedArcDensity b v T w t h ω := by
  have hWeight : staticInteractionWeight b v w t (reverseConfigurationPath b.particles b.side ω) =
      staticInteractionWeight b v w t ω := by
    unfold staticInteractionWeight
    rw [interactionPathWeight_reverse_wholePeriod]
    congr 1
    apply congrArg (fun A : ℝ ↦ ENNReal.ofReal (Real.exp (-t * A)))
    exact unitInterval.measurePreserving_symm.integral_comp unitInterval.symmMeasurableEquiv.measurableEmbedding
      (fun u ↦ ∑ i : Fin b.particles, w (ω u i))
  have hEnds : pathEndpoints b (reverseConfigurationPath b.particles b.side ω) = (pathEndpoints b ω).swap := by
    change (ω (reverseTime 0), ω (reverseTime 1)) = (ω 1, ω 0)
    rw [reverseTime_zero, reverseTime_one]
  unfold sparseProbeTiltedArcDensity
  rw [hWeight, hEnds, sparseProbeTiltedClosingKernel_symm b v hw]

private theorem measurePreserving_reverse_sparseProbeTiltedArc (b : Box) (v : Interaction)
    (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w) (t h : ℝ) :
    let μ := (freePathLaw b.particles b.side t).withDensity (sparseProbeTiltedArcDensity b v T w t h)
    MeasurePreserving (reverseConfigurationPath b.particles b.side) μ μ := by
  intro μ
  let W := sparseProbeTiltedArcDensity b v T w t h
  have hEq : W ∘ reverseConfigurationPath b.particles b.side = W :=
    funext (sparseProbeTiltedArcDensity_reverse b v T hw t h)
  let hP := reverse_freePath_preserving b.particles b.side t
  refine ⟨hP.measurable, ?_⟩
  have h := map_withDensity_comp_of_preserving hP (measurable_sparseProbeTiltedArcDensity b v T hw t h)
  change ((freePathLaw b.particles b.side t).withDensity
    (W ∘ reverseConfigurationPath b.particles b.side)).map _ = μ at h
  rwa [hEq] at h

theorem map_sparseProbeTiltedArc_suffix (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {s t h : ℝ} (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) :
    ((freePathLaw b.particles b.side (s + t)).withDensity (sparseProbeTiltedArcDensity b v T w (s + t) h)).map
      (configurationSuffix b.particles b.side (splitTime s t hs ht)) =
      (freePathLaw b.particles b.side t).withDensity (sparseProbeTiltedArcDensity b v T w t (s + h)) := by
  let R := reverseConfigurationPath b.particles b.side
  let U := configurationPrefix b.particles b.side (splitTime t s ht hs)
  let V := configurationSuffix b.particles b.side (splitTime s t hs ht)
  have hF : V = R ∘ U ∘ R := by
    funext ω
    apply ContinuousMap.ext
    intro u
    change ω (suffixTime (splitTime s t hs ht) u) =
      ω (reverseTime (prefixTime (splitTime t s ht hs) (reverseTime u)))
    congr 1
    apply Subtype.ext
    change s / (s + t) + (1 - s / (s + t)) * (u : ℝ) =
      1 - t / (t + s) * (1 - (u : ℝ))
    rw [add_comm t s]
    field_simp [(add_pos hs ht).ne']
    ring
  have hR := measurePreserving_reverse_sparseProbeTiltedArc b v T hw (s + t) h
  have hR' := measurePreserving_reverse_sparseProbeTiltedArc b v T hw t (s + h)
  have hU : Measurable U := (configurationPrefix_continuous _ _ _).measurable
  change ((freePathLaw b.particles b.side (s + t)).withDensity
    (sparseProbeTiltedArcDensity b v T w (s + t) h)).map V = _
  rw [hF, ← Measure.map_map hR.measurable (hU.comp hR.measurable),
    ← Measure.map_map hU hR.measurable, hR.map_eq, add_comm s t,
    map_sparseProbeTiltedArc_prefix b v T hw hC ht hs hh, hR'.map_eq]

/-- The actual FK marginal on a bin strictly inside either canonical half.
Its complementary arc retains the physical interaction and static field. -/
theorem map_canonicalStaticFieldTiltedLaw_bin_eq_density (b : Box) (v : Interaction)
    (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (hZ : 0 < interactionPartitionFunction b v T) (branch : Bool) (a d : Time)
    (ha₀ : 0 < (a : ℝ)) (ha₁ : (a : ℝ) < 1) (hd₀ : 0 < (d : ℝ)) (hd₁ : (d : ℝ) < 1) :
    let s := sparseProbeBathBinDuration T a d
    (canonicalStaticFieldTiltedLaw b v T w (-1)).map (fun p ↦ configurationPrefix b.particles b.side d
      (configurationSuffix b.particles b.side a (canonicalLoopHalfPath b T branch p))) =
      (freePathLaw b.particles b.side s).withDensity (sparseProbeTiltedArcDensity b v T w s (T.val⁻¹ - s)) := by
  intro s
  let t := T.val⁻¹ / 2
  let l := t * (a : ℝ)
  let r := t * (1 - (a : ℝ)) * (1 - (d : ℝ))
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hl : 0 < l := mul_pos ht ha₀
  have hs : 0 < s := mul_pos (mul_pos ht (sub_pos.mpr ha₁)) hd₀
  have hr : 0 < r := mul_pos (mul_pos ht (sub_pos.mpr ha₁)) (sub_pos.mpr hd₁)
  have hTime : l + (s + r) = t := by dsimp only [l, s, r, sparseProbeBathBinDuration, t]; ring
  have hLeft : splitTime l (s + r) hl (add_pos hs hr) = a := by
    apply Subtype.ext
    change l / (l + (s + r)) = (a : ℝ)
    rw [hTime]
    exact (div_eq_iff ht.ne').mpr (mul_comm _ _)
  have hRight : splitTime s r hs hr = d := by
    apply Subtype.ext
    change s / (s + r) = (d : ℝ)
    apply (div_eq_iff (add_pos hs hr).ne').mpr
    dsimp only [s, r, sparseProbeBathBinDuration, t]
    ring
  have hRest : r + (l + t) = T.val⁻¹ - s := by dsimp only [t] at hTime ⊢; linarith only [hTime]
  let U := configurationPrefix b.particles b.side d
  let V := configurationSuffix b.particles b.side a
  have hU : Measurable U := (configurationPrefix_continuous _ _ _).measurable
  have hV : Measurable V := (configurationSuffix_continuous _ _ _).measurable
  change (canonicalStaticFieldTiltedLaw b v T w (-1)).map (U ∘ V ∘ canonicalLoopHalfPath b T branch) = _
  rw [← Measure.map_map hU (hV.comp (measurable_canonicalLoopHalfPath b T branch)),
    ← Measure.map_map hV (measurable_canonicalLoopHalfPath b T branch),
    map_canonicalStaticFieldTiltedLaw_halfPath_eq_density b v T hw hC hZ branch]
  change (((freePathLaw b.particles b.side t).withDensity (sparseProbeTiltedArcDensity b v T w t t)).map V).map U = _
  have hFirst := map_sparseProbeTiltedArc_suffix b v T hw hC hl (add_pos hs hr) ht
  rw [hTime, hLeft] at hFirst
  have hSecond := map_sparseProbeTiltedArc_prefix b v T hw hC hs hr (add_pos hl ht)
  rw [hRight, hRest] at hSecond
  exact (congrArg (fun μ ↦ μ.map U) hFirst).trans hSecond

end
end BoseEinstein
