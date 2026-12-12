import BoseEinstein.SparseProbeQuarterPhysicalDiscard
import BoseEinstein.CanonicalSubperiodColdArcReadout
import BoseEinstein.SparseProbeBufferedBathIntensity

/-! Read an actual cold quarter reach test on each tilted physical suffix. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped Classical ENNReal
open private singletonPartPath subperiodSingleSeg_comm from BoseEinstein.OpenArmCanonicalSubperiodProjectedDiameter
open private canonicalLoopBranch from BoseEinstein.CanonicalVacancyHalves
open private liftFitsAt measurableSet_liftFitsAt liftFitsAt_ae from BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss

noncomputable section

/-- Each labelled incoming arm runs from the recorded anchor to the common mark. -/
def sparseProbeQuarterSubperiodIncomingPath (b : Box) (r : ℝ) (d : Fin 2) (p : CanonicalSubperiodArmArray b) :
    ConfigurationPath b.particles b.side :=
  (openArmSingletonPathEquiv b).symm (fun i ↦ openArmPinnedSamplePath b.side r (p.2 (i, d)).2)

theorem measurable_sparseProbeQuarterSubperiodIncomingPath (b : Box) (r : ℝ) (d : Fin 2) :
    Measurable (sparseProbeQuarterSubperiodIncomingPath b r d) :=
  (openArmSingletonPathEquiv b).symm.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_openArmPinnedSamplePath b.side r).comp
      ((measurable_pi_apply (i, d)).comp measurable_snd).snd)

set_option maxHeartbeats 2200000 in
/-- A symmetric test on one lifted incoming arm has the exact original
tilted half-path suffix law. Neither the tilt nor the interaction is discarded. -/
theorem lintegral_staticProbeQuarterSubperiodIncomingPath_eq_suffix
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (hClock : l + r = T.val⁻¹ / 2)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    (d : Fin 2) {f : ConfigurationPath b.particles b.side → ℝ≥0∞} (hf : Measurable f)
    (hSym : ∀ σ ω, f (relabelPath b σ ω) = f ω) :
    let a := subperiodCutTime l r hl hr
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    (Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      ∫⁻ p, f (sparseProbeQuarterSubperiodIncomingPath b r d p)
        ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w =
    ∫⁻ p, f (configurationSuffix b.particles b.side a (canonicalLoopHalfPath b T (d = 1) p))
      ∂canonicalStaticFieldTiltedLaw b v T w (-1) := by
  intro a Z c
  let cut := configurationSuffix b.particles b.side a
  let read := canonicalLoopHalfPath b T (d = 1)
  let G (p : CanonicalLoopSample b) := f (cut (read p))
  have hG : Measurable G := hf.comp ((configurationSuffix_continuous b.particles b.side a).measurable.comp
    (measurable_canonicalLoopHalfPath b T _))
  change _ = ∫⁻ p, G p ∂canonicalStaticFieldTiltedLaw b v T w (-1)
  rw [lintegral_staticProbeTiltedLaw_eq_subperiodTwoCutSum b v T hZ hl hr hClock hw hC hG]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  let assign := subperiodCanonicalAssignment τ σ
  let P := SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side)
  let F (p : P) := f ((openArmSingletonPathEquiv b).symm (fun i ↦ p.2 (i, d)))
  have hF : Measurable F := hf.comp ((openArmSingletonPathEquiv b).symm.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (i, d)).comp measurable_snd))
  change (∫⁻ p, F ((Prod.map id (openArmProjectTaggedArmArray b.side r)) p)
    ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w) = _
  rw [lintegral_staticProbeSubperiodLiftedBranch_project b v hl hr τ σ hw hF]
  apply lintegral_congr
  intro p
  let h := subperiodHalfAt (fixedTwoCutBranchPaths b (l + r) τ σ p) d
  let q := fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ assign p
  have hArm (i : Fin b.particles) : q.2 (i, d) =
      (singletonPartPath h ((assign d).symm i)).comp (suffixTime a) := by
    fin_cases d <;> exact subperiodSingleSeg_comm b (suffixTime a) _ _
  have hEq : (openArmSingletonPathEquiv b).symm (fun i ↦ q.2 (i, d)) =
      relabelPath b (assign d).symm (cut h) := by
    apply ContinuousMap.ext
    intro u
    funext i
    rw [relabelPath_apply, relabelConfiguration_apply]
    change q.2 (i, d) u 0 = h (suffixTime a u) ((assign d).symm i)
    rw [hArm]
    rfl
  have hRead : h = read (τ.symm * σ, loopSampleRelabelSecondCut b τ p) := by
    dsimp only [h, fixedTwoCutBranchPaths, read]
    rw [hClock]
    fin_cases d <;> rfl
  change _ * f ((openArmSingletonPathEquiv b).symm (fun i ↦ q.2 (i, d))) = _ * G _
  rw [hEq, hSym, hRead]

set_option maxHeartbeats 1600000 in
/-- The reconstructed incoming endpoints are precisely the recorded anchor
and common mark almost everywhere under the physical tilted branch. -/
theorem sparseProbeQuarterSubperiodIncomingPath_pins_ae (b : Box) (v : Interaction) (l : ℝ)
    {r : ℝ} (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) (w : Torus b.side → ℝ) :
    ∀ᵐ p ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w, ∀ (j : Fin b.particles) (d : Fin 2),
      sparseProbeQuarterSubperiodIncomingPath b r d p 0 j =
        staticProbeRootAnchor b τ σ j (p.1.1.1, p.1.2) d ∧
      sparseProbeQuarterSubperiodIncomingPath b r d p 1 j = p.1.1.2 j := by
  let ν := subperiodOuterRecordLaw b l
  let K := openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ)
  have hGood : ∀ᵐ p : CanonicalSubperiodArmArray b ∂ν ⊗ₘ K,
      ∀ j, liftFitsAt b τ σ j (p.1, p.2 j) := by
    apply Measure.ae_compProd_of_ae_ae
    · simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun j ↦ ?_
      let read (p : CanonicalSubperiodArmArray b) := (p.1, p.2 j)
      have hm : Measurable read := measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
      exact hm (measurableSet_liftFitsAt b τ σ j)
    · filter_upwards with z
      rw [ae_all_iff]
      intro j
      change ∀ᵐ a ∂Measure.pi (fun j ↦ canonicalSubperiodLiftKernel b hr τ σ j z), liftFitsAt b τ σ j (z, a j)
      exact (measurePreserving_eval (fun j ↦ canonicalSubperiodLiftKernel b hr τ σ j z) j).quasiMeasurePreserving.ae
        (liftFitsAt_ae b hr τ σ j z)
  have hAC : staticProbeSubperiodLiftedBranch b v l hr τ σ w ≪ ν ⊗ₘ K :=
    (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)
  filter_upwards [hAC.ae_le hGood] with p hp
  intro j d
  obtain ⟨_, hStart, hEnd, hNoise⟩ := hp (j, d)
  rw [subperiodOuterArmEndpoint_canonical] at hStart hEnd
  let a := (p.2 (j, d)).2
  have hLeg₀ : leg r a.1 a.2.1 a.2.2 0 = a.1 := by
    funext k
    simp [leg, mean, (hNoise k).1, a]
  have hLeg₁ : leg r a.1 a.2.1 a.2.2 1 = a.2.1 := by
    funext k
    simp [leg, mean, (hNoise k).2, a]
  change openArmPinnedSamplePath b.side r a 0 0 = _ ∧ openArmPinnedSamplePath b.side r a 1 0 = _
  rw [openArmPinnedSamplePath_apply, openArmPinnedSamplePath_apply, hLeg₀, hLeg₁]
  exact ⟨hStart, hEnd⟩

end
end BoseEinstein
