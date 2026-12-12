import BoseEinstein.OpenArmCanonicalSubperiodProjectedDiameter
import BoseEinstein.CanonicalMarkedColdArcLaw
import BoseEinstein.OpenArmWholePeriodElementaryLaw

/-! # Exact short-arc marginals of the physical terminal lift -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped ENNReal

open private interactionPathWeight_reverse_wholePeriod from BoseEinstein.OpenArmWholePeriodElementaryLaw
open private map_canonicalSubperiodLiftedBranchMeasure from BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss
open private lintegral_canonicalLoopMeasure_eq_twoCut_average
  map_canonicalLoopMeasure_halfTrajectory singletonPartPath subperiodSingleSeg_comm from BoseEinstein.OpenArmCanonicalSubperiodProjectedDiameter

noncomputable section

set_option synthInstance.maxSize 512

set_option maxHeartbeats 1400000 in
/-- Reversing a canonical half preserves the whole labelled law. -/
theorem map_canonicalHalfPathMeasure_reverse (b : Box) (v : Interaction) (T : Temperature) :
    (canonicalHalfPathMeasure b v T).map (reverseConfigurationPath b.particles b.side) =
      canonicalHalfPathMeasure b v T := by
  let t := T.val⁻¹ / 2
  let μ := freePathLaw b.particles b.side t
  let R := reverseConfigurationPath b.particles b.side
  let d := canonicalHalfPathDensity b v T
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hd : Measurable d := ((measurable_interactionPathWeight b v t).mul
    ((measurable_symmetrizedHeatKernel b v t).ennreal_ofReal.comp (measurable_pathEndpoints b))).const_mul _
  have hE : μ.map (pathEndpoints b) ≪ EndpointVolume b := by
    have h := weightedEndpointLaw_eq_withDensity b ht (w := fun _ ↦ 1) measurable_const
    rw [withDensity_const, one_smul] at h
    change (freePathLaw b.particles b.side t).map (pathEndpoints b) ≪ _
    rw [h]
    exact withDensity_absolutelyContinuous _ _
  have hSym := ae_of_ae_map (measurable_pathEndpoints b).aemeasurable
    (hE.ae_le (symmetrizedHeatKernel_symmetric_ae b v ht))
  have hRev : d =ᵐ[μ] d ∘ R := by
    filter_upwards [hSym] with ω hω
    have hP : pathEndpoints b (R ω) = (pathEndpoints b ω).swap := by
      change (ω (reverseTime 0), ω (reverseTime 1)) = (ω 1, ω 0)
      rw [reverseTime_zero, reverseTime_one]
    unfold d canonicalHalfPathDensity
    rw [Function.comp_apply, interactionPathWeight_reverse_wholePeriod, hP, hω]
    rfl
  rw [canonicalHalfPathMeasure_eq_withDensity]
  change (μ.withDensity d).map R = μ.withDensity d
  conv_lhs => rw [withDensity_congr_ae hRev]
  exact map_withDensity_comp_of_preserving (reverse_freePath_preserving b.particles b.side t) hd

theorem canonicalSubperiod_outwardClock (T : Temperature) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ht : l + r = T.val⁻¹ / 2) (hrβ : r < T.val⁻¹ / 2) (s : Time) :
    suffixTime (subperiodCutTime l r hl hr) (reverseTime s) =
      reverseTime (prefixTime (canonicalColdArmClock T r hr hrβ) s) := by
  apply Subtype.ext
  change l / (l + r) + (1 - l / (l + r)) * (1 - (s : ℝ)) =
    1 - (r / (r + (T.val⁻¹ / 2 - r))) * (s : ℝ)
  rw [← ht, show r + (l + r - r) = l + r by ring]
  field_simp [(add_pos hl hr).ne']
  ring

/-- Read both marked cut phases with the same convention as the short-arc
law. Each anchor-to-mark pin is reversed to start at the mark. -/
def canonicalSubperiodOutwardArmPath (b : Box) (r : ℝ) (s : Fin 2) (p : CanonicalSubperiodArmArray b) :
    ConfigurationPath b.particles b.side :=
  reverseConfigurationPath b.particles b.side
    ((openArmSingletonPathEquiv b).symm (fun i ↦ openArmPinnedSamplePath b.side r (p.2 (i, s)).2))

theorem measurable_canonicalSubperiodOutwardArmPath (b : Box) (r : ℝ) (s : Fin 2) :
    Measurable (canonicalSubperiodOutwardArmPath b r s) :=
  (reverseConfigurationPath_continuous b.particles b.side).measurable.comp
    ((openArmSingletonPathEquiv b).symm.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (measurable_openArmPinnedSamplePath b.side r).comp
        ((measurable_pi_apply (i, s)).comp measurable_snd).snd))

theorem canonicalSubperiod_outwardReadout_apply (b : Box) (r : ℝ) (s : Fin 2)
    (p : CanonicalSubperiodArmArray b) (q : Time) (i : Fin b.particles) :
    canonicalSubperiodOutwardArmPath b r s p q i =
      openArmPinnedSamplePath b.side r (p.2 (i, s)).2 (reverseTime q) 0 := rfl

set_option maxHeartbeats 2500000 in
/-- On each side the physical lifted sample has the canonical short-arc
marginal for every permutation-invariant test. The two-cut assignment only
renames labels in this comparison. -/
theorem lintegral_canonicalSubperiodLiftedMeasure_outwardArmPath
    (b : Box) (v : Interaction) (T : Temperature)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) (s : Fin 2)
    {f : ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f)
    (hSym : ∀ σ ω, f (relabelPath b σ ω) = f ω) :
    let hrβ : r < T.val⁻¹ / 2 := ht ▸ lt_add_of_pos_left r hl
    (∫⁻ p, f (canonicalSubperiodOutwardArmPath b r s p) ∂canonicalSubperiodLiftedMeasure b v T l hr) =
      ∫⁻ ω, f (configurationPrefix b.particles b.side (canonicalColdArmClock T r hr hrβ) ω)
        ∂canonicalHalfPathMeasure b v T := by
  intro hrβ
  let P := Equiv.Perm (Fin b.particles)
  let J := Fin b.particles × Fin 2
  let X := ConfigurationPath b.particles b.side
  let Lift := CanonicalSubperiodArmArray b
  let u := subperiodCutTime l r hl hr
  let c := canonicalColdArmClock T r hr hrβ
  let R := reverseConfigurationPath b.particles b.side
  let cut (ω : X) := R (configurationSuffix b.particles b.side u ω)
  let read (p : CanonicalLoopSample b) := subperiodHalfAt (singletonBathBranches b (T.val⁻¹ / 2) p) s
  let G (p : CanonicalLoopSample b) := f (cut (read p))
  have hcut : Measurable cut := (reverseConfigurationPath_continuous b.particles b.side).measurable.comp
    (configurationSuffix_continuous b.particles b.side u).measurable
  have hread : Measurable read := (measurable_subperiodHalfAt s).comp (measurable_singletonBathBranches b _)
  have hG : Measurable G := hf.comp (hcut.comp hread)
  have hBranch (τ σ : P) :
      (∫⁻ p : Lift, f (canonicalSubperiodOutwardArmPath b r s p)
        ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) =
        ∫⁻ p, G (τ.symm * σ, loopSampleRelabelSecondCut b τ p) ∂fixedTwoCutLoopMeasure b v (l + r) τ σ := by
    let assign := subperiodCanonicalAssignment τ σ
    let V := SubperiodOuterRecord b × (J → ConfigurationPath 1 b.side)
    let F (p : V) := f (R ((openArmSingletonPathEquiv b).symm (fun i ↦ p.2 (i, s))))
    let proj : Lift → V := Prod.map id (openArmProjectTaggedArmArray b.side r)
    have hF : Measurable F := hf.comp ((reverseConfigurationPath_continuous b.particles b.side).measurable.comp
      ((openArmSingletonPathEquiv b).symm.measurable.comp
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (i, s)).comp measurable_snd)))
    have hp : Measurable proj := measurable_id.prodMap (measurable_openArmProjectTaggedArmArray b.side r)
    change (∫⁻ p, F (proj p) ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ) = _
    rw [← lintegral_map hF hp, show (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ).map proj = _ from
      map_canonicalSubperiodLiftedBranchMeasure b v hl hr τ σ,
      lintegral_map hF (measurable_fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign)]
    apply lintegral_congr
    intro p
    let h := subperiodHalfAt (fixedTwoCutBranchPaths b (l + r) τ σ p) s
    have hArm (i : Fin b.particles) : (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign p).2 (i, s) =
        (singletonPartPath h ((assign s).symm i)).comp (suffixTime u) := by
      fin_cases s <;> exact subperiodSingleSeg_comm b (suffixTime u) _ _
    have hEq : R ((openArmSingletonPathEquiv b).symm (fun i ↦
        (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign p).2 (i, s))) =
          relabelPath b (assign s).symm (cut h) := by
      apply ContinuousMap.ext
      intro q
      funext i
      rw [relabelPath_apply, relabelConfiguration_apply]
      change (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign p).2 (i, s) (reverseTime q) 0 =
        h (suffixTime u (reverseTime q)) ((assign s).symm i)
      rw [hArm]
      rfl
    rw [show F (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign p) =
      f (R ((openArmSingletonPathEquiv b).symm (fun i ↦
        (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign p).2 (i, s)))) from rfl, hEq, hSym]
    change f (cut (subperiodHalfAt (singletonBathBranches b (l + r)
      (τ.symm * σ, loopSampleRelabelSecondCut b τ p)) s)) = f (cut (read _))
    rw [ht]
  have hAvg : (∫⁻ p, f (canonicalSubperiodOutwardArmPath b r s p) ∂canonicalSubperiodLiftedMeasure b v T l hr) =
      ∫⁻ p, G p ∂canonicalLoopMeasure b v T := by
    rw [lintegral_canonicalLoopMeasure_eq_twoCut_average b v T hG ht]
    simp only [canonicalSubperiodLiftedMeasure, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]
    apply congrArg (canonicalSubperiodLiftedNormalization b v T * ·)
    exact Finset.sum_congr rfl (fun τ _ ↦ Finset.sum_congr rfl (fun σ _ ↦ hBranch τ σ))
  rw [hAvg]
  change (∫⁻ p, f (cut (read p)) ∂canonicalLoopMeasure b v T) = _
  have hTest : Measurable (fun ω : X ↦ f (cut ω)) := hf.comp hcut
  rw [← lintegral_map hTest hread, show (canonicalLoopMeasure b v T).map read = _ from
    map_canonicalLoopMeasure_halfTrajectory b v T s]
  have hc : cut = configurationPrefix b.particles b.side c ∘ R := by
    funext ω
    apply ContinuousMap.ext
    intro q
    funext i
    change ω (suffixTime u (reverseTime q)) i = ω (reverseTime (prefixTime c q)) i
    rw [canonicalSubperiod_outwardClock T hl hr ht hrβ]
  rw [hc]
  have hP : Measurable (fun ω ↦ f (configurationPrefix b.particles b.side c ω)) :=
    hf.comp (configurationPrefix_continuous b.particles b.side c).measurable
  have hR : Measurable R := (reverseConfigurationPath_continuous b.particles b.side).measurable
  rw [show (∫⁻ ω, f ((configurationPrefix b.particles b.side c ∘ R) ω) ∂canonicalHalfPathMeasure b v T) =
    ∫⁻ ω, f (configurationPrefix b.particles b.side c ω) ∂(canonicalHalfPathMeasure b v T).map R from
    (lintegral_map hP hR).symm, map_canonicalHalfPathMeasure_reverse]

/-- The complementary heat-kernel representation of the exact symmetric
one-side marginal under the normalized terminal lift. -/
theorem lintegral_canonicalSubperiodLiftedMeasure_outwardArmPath_eq_coldArcDensity
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) (s : Fin 2)
    {f : ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f)
    (hSym : ∀ σ ω, f (relabelPath b σ ω) = f ω) :
    (∫⁻ p, f (canonicalSubperiodOutwardArmPath b r s p)
      ∂canonicalSubperiodLiftedMeasure b (.hardSphere a) T l hr) =
      ∫⁻ ω, f ω ∂(freePathLaw b.particles b.side r).withDensity (canonicalColdArcDensity b a T r) := by
  have hShort : r < T.val⁻¹ / 2 := by linarith
  have hP := (configurationPrefix_continuous b.particles b.side (canonicalColdArmClock T r hr hShort)).measurable
  rw [lintegral_canonicalSubperiodLiftedMeasure_outwardArmPath b (.hardSphere a) T hl hr ht s hf hSym,
    ← lintegral_map hf hP, map_canonicalHalfPathMeasure_coldPrefix_eq_withDensity]

end
end BoseEinstein
