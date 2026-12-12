import BoseEinstein.StaticProbeSubperiodDisintegration
import BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss

/-! The actual tilted field law on the independently lifted cold subperiod arms. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped ENNReal




noncomputable section

private abbrev Projected (b : Box) := SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side)

/-- The physical field reads the same exterior paths and restored half configurations as the interaction. -/
def staticProbeSubperiodArrayFieldWeight (b : Box) (l r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (w : Torus b.side → ℝ) (p : Projected b) : ℝ≥0∞ :=
  let A (d : Fin 2) := subperiodArmConfiguration d (subperiodCanonicalAssignment τ σ d) (fun _ _ a ↦ a) p
  subperiodTwoHalfFieldWeight b l r w (p.1.2, (A 0, A 1))

theorem measurable_staticProbeSubperiodArrayFieldWeight (b : Box) (l r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) {w : Torus b.side → ℝ} (hw : Measurable w) :
    Measurable (staticProbeSubperiodArrayFieldWeight b l r τ σ w) := by
  let hA (d : Fin 2) : Measurable (fun p : Projected b ↦
      subperiodArmConfiguration d (subperiodCanonicalAssignment τ σ d) (fun _ _ a ↦ a) p) :=
    measurable_subperiodArmConfiguration d
    (subperiodCanonicalAssignment τ σ d) (fun _ _ a ↦ a) (fun _ ↦ measurable_snd)
  exact (measurable_subperiodTwoHalfFieldWeight b l r hw).comp
    (measurable_fst.snd.prodMk ((hA 0).prodMk (hA 1)))

/-- Add the external field to the exact physical lifted branch. -/
def staticProbeSubperiodLiftedBranch (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (w : Torus b.side → ℝ) : Measure (CanonicalSubperiodArmArray b) :=
  (canonicalSubperiodLiftedBranchMeasure b v l hr τ σ).withDensity
    (staticProbeSubperiodArrayFieldWeight b l r τ σ w ∘
      Prod.map id (openArmProjectTaggedArmArray b.side r))

private theorem staticProbeSubperiodArrayFieldWeight_fixedTwoCut (b : Box) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) (w : Torus b.side → ℝ)
    (p : LoopPathSample b) :
    staticProbeSubperiodArrayFieldWeight b l r τ σ w
        (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (subperiodCanonicalAssignment τ σ) p) =
      subperiodTwoHalfFieldWeight b l r w (fixedTwoCutSubperiodHalfCut b hl hr τ σ p).2 := by
  let q := fixedTwoCutSubperiodHalfCut b hl hr τ σ p
  let a := subperiodCanonicalAssignment τ σ
  have hArm (d : Fin 2) : subperiodArmConfiguration d (a d) (fun _ _ s ↦ s)
      ((q.1, q.2.1), subperiodPinnedArmArray b a q.2.2) = subperiodHalfAt q.2.2 d := by
    unfold subperiodArmConfiguration subperiodPinnedArmArray
    simp only [Equiv.symm_apply_apply, MeasurableEquiv.symm_apply_apply]
  change subperiodTwoHalfFieldWeight b l r w (q.2.1,
    (subperiodArmConfiguration 0 (a 0) (fun _ _ s ↦ s) ((q.1, q.2.1), subperiodPinnedArmArray b a q.2.2),
      subperiodArmConfiguration 1 (a 1) (fun _ _ s ↦ s) ((q.1, q.2.1), subperiodPinnedArmArray b a q.2.2))) = _
  rw [hArm, hArm]
  rfl

set_option synthInstance.maxSize 512 in
/-- Projecting the tilted lifted branch keeps the true two-cut field weight and all physical paths. -/
theorem lintegral_staticProbeSubperiodLiftedBranch_project (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    {w : Torus b.side → ℝ} (hw : Measurable w) {F : Projected b → ℝ≥0∞} (hF : Measurable F) :
    let project := Prod.map id (openArmProjectTaggedArmArray b.side r)
    (∫⁻ p, F (project p) ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w) =
      ∫⁻ p, subperiodTwoHalfFieldWeight b l r w (fixedTwoCutSubperiodHalfCut b hl hr τ σ p).2 *
        F (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (subperiodCanonicalAssignment τ σ) p)
        ∂fixedTwoCutLoopMeasure b v (l + r) τ σ := by
  intro project
  let μ := canonicalSubperiodLiftedBranchMeasure b v l hr τ σ
  let W := staticProbeSubperiodArrayFieldWeight b l r τ σ w
  have hp : Measurable project := measurable_id.prodMap (measurable_openArmProjectTaggedArmArray b.side r)
  have hc := measurable_fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (subperiodCanonicalAssignment τ σ)
  have hW : Measurable W := measurable_staticProbeSubperiodArrayFieldWeight b l r τ σ hw
  have hm : μ.map project = (fixedTwoCutLoopMeasure b v (l + r) τ σ).map
      (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (subperiodCanonicalAssignment τ σ)) :=
    map_canonicalSubperiodLiftedLaw b v hl hr τ σ
  change (∫⁻ p, (F ∘ project) p ∂μ.withDensity (W ∘ project)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hW.comp hp) (hF.comp hp)]
  change (∫⁻ p, (W * F) (project p) ∂μ) = _
  rw [← lintegral_map (hW.mul hF) hp, hm, lintegral_map (hW.mul hF) hc]
  apply lintegral_congr
  intro p
  rw [Pi.mul_apply]
  dsimp only [W]
  rw [staticProbeSubperiodArrayFieldWeight_fixedTwoCut]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1800000 in
/-- The actual tilted mark law is the sum of lifted cold branches with their field weights. -/
theorem lintegral_staticProbeTiltedMark_eq_liftedBranchSum (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ht : l + r = T.val⁻¹ / 2) {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ}
    (hwC : ∀ x, |w x| ≤ C) {F : Configuration b → ℝ≥0∞} (hF : Measurable F)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, F (relabelConfiguration b σ X) = F X) :
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) Set.univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    (∫⁻ p, F p.2.1.1 ∂canonicalStaticFieldTiltedLaw b v T w (-1)) =
      (Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
        ∫⁻ p, F p.1.1.2 ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w := by
  intro Z c
  let ν := canonicalStaticFieldTiltedLaw b v T w (-1)
  have hRecut := map_canonicalStaticFieldTiltedLaw_phase_eq_cut b v T hw hwC hZ (-1) false (1 : Time)
  have hPhase : (∫⁻ p, F p.2.1.2 ∂ν) = ∫⁻ p, F p.2.1.1 ∂ν := by
    have hEnd := canonicalLoopHalfPath_endpoints_ae b v T false
    simp only [Bool.false_eq_true, ite_false] at hEnd
    have hEnd0 : ∀ᵐ p ∂ν, pathEndpoints b (canonicalLoopHalfPath b T false p) = (p.2.1.1, p.2.1.2) :=
      (withDensity_absolutelyContinuous _ _).ae_le hEnd
    have hEnd' : ∀ᵐ p ∂ν, canonicalLoopHalfPath b T false p 1 = p.2.1.2 :=
      hEnd0.mono (fun _ hp ↦ congrArg Prod.snd hp)
    calc
      _ = ∫⁻ p, F (canonicalLoopHalfPath b T false p 1) ∂ν :=
        lintegral_congr_ae (hEnd'.mono (fun p h ↦ (congrArg F h).symm))
      _ = ∫⁻ X, F X ∂ν.map (fun p ↦ canonicalLoopHalfPath b T false p 1) :=
        (lintegral_map hF ((continuous_eval_const (1 : Time)).measurable.comp (measurable_canonicalLoopHalfPath b T false))).symm
      _ = _ := by rw [hRecut, lintegral_map hF measurable_snd.fst.fst]
  have h := lintegral_staticProbeTiltedLaw_eq_subperiodTwoCutSum b v T hZ hl hr ht hw hwC
    (hF.comp (measurable_snd.fst.snd : Measurable (fun p : CanonicalLoopSample b ↦ p.2.1.2)))
  change (∫⁻ p, F p.2.1.2 ∂ν) = _ at h
  rw [← hPhase, h]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  let G (p : Projected b) := F p.1.1.2
  have hG : Measurable G := hF.comp measurable_fst.fst.snd
  refine Eq.trans ?_ (lintegral_staticProbeSubperiodLiftedBranch_project b v hl hr τ σ hw hG).symm
  apply lintegral_congr
  intro p
  change _ * F (relabelConfiguration b τ p.1.2) = _ * F p.1.2
  rw [hSym τ]

end
end BoseEinstein
