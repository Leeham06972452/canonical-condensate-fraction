import BoseEinstein.SparseFieldActiveGibbsState
import BoseEinstein.OpenArmSubperiodPinnedPrior

/-! The actual repulsive tilted canonical law cut at both cold subperiod arms. -/

namespace BoseEinstein

open Filter Set MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The field contribution to the two exterior trajectories and two local arms. -/
def subperiodTwoHalfFieldWeight (b : Box) (l r : ℝ) (w : Torus b.side → ℝ) (q : SubperiodTwoHalfSample b) : ℝ≥0∞ :=
  (wholePeriodFieldWeight b l w q.1.1.2 * wholePeriodFieldWeight b l w q.1.2.2) *
    (wholePeriodFieldWeight b r w q.2.1 * wholePeriodFieldWeight b r w q.2.2)

theorem measurable_subperiodTwoHalfFieldWeight (b : Box) (l r : ℝ) {w : Torus b.side → ℝ}
    (hw : Measurable w) : Measurable (subperiodTwoHalfFieldWeight b l r w) :=
  (((measurable_staticFieldHalfWeight b hw (-l)).comp measurable_fst.fst.snd).mul
    ((measurable_staticFieldHalfWeight b hw (-l)).comp measurable_fst.snd.snd)).mul
    (((measurable_staticFieldHalfWeight b hw (-r)).comp measurable_snd.fst).mul
    ((measurable_staticFieldHalfWeight b hw (-r)).comp measurable_snd.snd))

private theorem subperiodTwoHalfFieldWeight_cut (b : Box) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) (p : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) :
    subperiodTwoHalfFieldWeight b l r w (subperiodTwoHalfCut b hl hr p) =
      wholePeriodFieldWeight b (l + r) w p.1 * wholePeriodFieldWeight b (l + r) w p.2 := by
  have h₁ := congrFun (wholePeriodFieldWeight_splitTime b hl hr hw hwC) p.1
  have h₂ := congrFun (wholePeriodFieldWeight_splitTime b hl hr hw hwC) p.2
  rw [h₁, h₂]
  let u := subperiodCutTime l r hl hr
  change (wholePeriodFieldWeight b l w (configurationPrefix b.particles b.side u p.1) *
    wholePeriodFieldWeight b l w (configurationPrefix b.particles b.side u p.2)) *
    (wholePeriodFieldWeight b r w (configurationSuffix b.particles b.side u p.1) *
    wholePeriodFieldWeight b r w (configurationSuffix b.particles b.side u p.2)) = _
  ac_rfl

private theorem fixedTwoCutSubperiodFieldWeight_eq_canonical (b : Box) (T : Temperature) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hwC : ∀ x, |w x| ≤ C) (τ σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) :
    subperiodTwoHalfFieldWeight b l r w (fixedTwoCutSubperiodHalfCut b hl hr τ σ p).2 =
      ENNReal.ofReal (Real.exp (((-1 : ℝ) / T.val) *
        canonicalStaticFieldOccupation b T w (τ.symm * σ, loopSampleRelabelSecondCut b τ p))) := by
  change subperiodTwoHalfFieldWeight b l r w (subperiodTwoHalfCut b hl hr (fixedTwoCutBranchPaths b (l + r) τ σ p)) = _
  rw [subperiodTwoHalfFieldWeight_cut b hl hr hw hwC, ht]
  let A := staticFieldHalfOccupation b w
  let q : CanonicalLoopSample b := (τ.symm * σ, loopSampleRelabelSecondCut b τ p)
  change ENNReal.ofReal (Real.exp (-(T.val⁻¹ / 2) * A (canonicalLoopHalfPath b T false q))) *
    ENNReal.ofReal (Real.exp (-(T.val⁻¹ / 2) * A (canonicalLoopHalfPath b T true q))) = _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  unfold canonicalStaticFieldOccupation
  change _ = (-1 : ℝ) / T.val * ((A (canonicalLoopHalfPath b T false q) + A (canonicalLoopHalfPath b T true q)) / 2)
  ring

set_option maxHeartbeats 950000 in
/-- The normalized tilted law is an exact mixture of fixed two-cut laws
with the repulsive field factored over the four physical path pieces. -/
theorem lintegral_staticProbeTiltedLaw_eq_subperiodTwoCutSum (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ht : l + r = T.val⁻¹ / 2) {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {F : CanonicalLoopSample b → ℝ≥0∞} (hF : Measurable F) :
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    (∫⁻ p, F p ∂canonicalStaticFieldTiltedLaw b v T w (-1)) =
      (Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
        ∫⁻ p, subperiodTwoHalfFieldWeight b l r w (fixedTwoCutSubperiodHalfCut b hl hr τ σ p).2 *
          F (τ.symm * σ, loopSampleRelabelSecondCut b τ p) ∂fixedTwoCutLoopMeasure b v (l + r) τ σ := by
  intro Z c
  let W (p : CanonicalLoopSample b) := ENNReal.ofReal (Real.exp (((-1 : ℝ) / T.val) * canonicalStaticFieldOccupation b T w p))
  let μ := permutationLoopMeasure b v (T.val⁻¹ / 2)
  have hW : Measurable W := ((measurable_canonicalStaticFieldOccupation b T hw).const_mul _).exp.ennreal_ofReal
  have hCanonical := canonicalLoopMeasure_eq_twoCutSum b v T
  dsimp only at hCanonical
  rw [← ht] at hCanonical
  have hRaw : μ = c • c • ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
      (fixedTwoCutLoopMeasure b v (l + r) τ σ).map (fun p ↦ (τ.symm * σ, loopSampleRelabelSecondCut b τ p)) := by
    have h := congrArg (fun ν : Measure (CanonicalLoopSample b) ↦
      ENNReal.ofReal (interactionPartitionFunction b v T) • ν) hCanonical
    have hz : ENNReal.ofReal (interactionPartitionFunction b v T) *
        (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top
    simpa only [canonicalLoopMeasure, smul_smul, ← mul_assoc, hz, one_mul, one_smul] using h
  rw [canonicalStaticFieldTiltedLaw_eq_normalize b v T hw hwC hZ, lintegral_smul_measure, smul_eq_mul]
  change Z⁻¹ * ∫⁻ p, F p ∂μ.withDensity W = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hF, hRaw, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_finsetSum_measure]
  simp only [smul_eq_mul, ← mul_assoc, ← pow_two]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro σ _
  rw [lintegral_map (hW.mul hF) (measurable_const.prodMk (loopSampleRelabelSecondCut b τ).measurable)]
  apply lintegral_congr
  intro p
  rw [fixedTwoCutSubperiodFieldWeight_eq_canonical b T hl hr ht hw hwC τ σ p]
  rfl

set_option maxHeartbeats 1150000 in
/-- Every symmetric mark test in the actual tilted cut has the independent
pinned-arm integral with both the interaction and the repulsive field kept
on all four path pieces. -/
theorem lintegral_staticProbeTiltedMark_eq_subperiodPinned
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {F : Configuration b → ℝ≥0∞} (hF : Measurable F)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, F (relabelConfiguration b σ X) = F X) :
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    let P := Equiv.Perm (Fin b.particles)
    let eOf (σ : P) (e : LabelledEndpoints b) := (e.1, relabelConfiguration b σ e.2)
    (∫⁻ p, F p.2.1.1 ∂canonicalStaticFieldTiltedLaw b v T w (-1)) =
      (Z⁻¹ * c ^ 2) * ∑ τ : P, ∑ σ : P,
        ∫⁻ e, ∫⁻ q, subperiodTwoHalfWeight b v l r q * subperiodTwoHalfFieldWeight b l r w q * F e.2
          ∂subperiodTwoHalfRecordLaw b l r (eOf τ e) (eOf σ e) ⊗ₘ subperiodTwoHalfArmKernel b r (eOf τ e) (eOf σ e)
          ∂EndpointVolume b := by
  intro Z c P eOf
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
  rw [← hPhase]
  have h := lintegral_staticProbeTiltedLaw_eq_subperiodTwoCutSum b v T hZ hl hr ht hw hwC
    (hF.comp (measurable_snd.fst.snd : Measurable (fun p : CanonicalLoopSample b ↦ p.2.1.2)))
  change (∫⁻ p, F p.2.1.2 ∂ν) = _ at h
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  let G (p : LabelledEndpoints b × SubperiodTwoHalfSample b) := subperiodTwoHalfFieldWeight b l r w p.2 * F p.1.2
  have hG : Measurable G := ((measurable_subperiodTwoHalfFieldWeight b l r hw).comp measurable_snd).mul
    (hF.comp measurable_fst.snd)
  have hCut := lintegral_fixedTwoCutLoopMeasure_subperiodHalves b v hl hr τ σ hG
  calc
    _ = ∫⁻ p, G (fixedTwoCutSubperiodHalfCut b hl hr τ σ p) ∂fixedTwoCutLoopMeasure b v (l + r) τ σ := by
      apply lintegral_congr
      intro p
      change _ * F (relabelConfiguration b τ p.1.2) = _ * F p.1.2
      rw [hSym τ]
    _ = _ := by
      refine hCut.trans ?_
      apply lintegral_congr
      intro e
      apply lintegral_congr
      intro q
      unfold G
      ac_rfl

end
end BoseEinstein
