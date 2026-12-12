import BoseEinstein.StaticProbeSubperiodLifted
import BoseEinstein.CanonicalSubperiodActivePhaseLaw

/-! The physical repulsive cut law at the two exterior anchor phases. -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private subperiodOuterPhaseConfiguration subperiodCanonicalPhaseRead measurable_subperiodCanonicalPhaseRead
  fixedTwoCut_phaseRead_mem from BoseEinstein.CanonicalSubperiodActivePhaseLaw

noncomputable section

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1800000 in
/-- Every symmetric configuration test at either actual anchor phase has
the same integral as the stationary cut of the repulsively tilted law. -/
theorem lintegral_staticProbeTiltedPhase_eq_liftedBranchSum (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ht : l + r = T.val⁻¹ / 2) {w : Torus b.side → ℝ} (hw : Measurable w) {C : ℝ}
    (hwC : ∀ x, |w x| ≤ C) (phase : Fin 3) {F : Configuration b → ℝ≥0∞} (hF : Measurable F)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, F (relabelConfiguration b σ X) = F X) :
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) Set.univ
    let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    (∫⁻ p, F p.2.1.1 ∂canonicalStaticFieldTiltedLaw b v T w (-1)) =
      (Z⁻¹ * c ^ 2) * ∑ τ : Equiv.Perm (Fin b.particles), ∑ σ : Equiv.Perm (Fin b.particles),
        ∫⁻ p, F (canonicalSubperiodPhaseConfiguration b phase p)
          ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w := by
  by_cases hPhase : phase = 1
  · subst phase
    exact lintegral_staticProbeTiltedMark_eq_liftedBranchSum b v T hZ hl hr ht hw hwC hF hSym
  intro Z c
  let read := subperiodCanonicalPhaseRead b T hl hr phase
  let ν := canonicalStaticFieldTiltedLaw b v T w (-1)
  let eval (p : CanonicalLoopSample b) :=
    canonicalLoopHalfPath b T (decide (phase = 2)) p (canonicalSubperiodPhaseTime hl hr phase)
  have hEval : Measurable eval := (continuous_eval_const _).measurable.comp (measurable_canonicalLoopHalfPath b T _)
  have hread : read = eval := by
    funext p
    simp only [read, subperiodCanonicalPhaseRead, hPhase, ite_false, eval]
  have hStationary : (∫⁻ p, F (read p) ∂ν) = ∫⁻ p, F p.2.1.1 ∂ν := by
    rw [hread, ← lintegral_map hF hEval]
    change (∫⁻ X, F X ∂(canonicalStaticFieldTiltedLaw b v T w (-1)).map
      (fun p ↦ canonicalLoopHalfPath b T (decide (phase = 2)) p (canonicalSubperiodPhaseTime hl hr phase))) = _
    rw [map_canonicalStaticFieldTiltedLaw_phase_eq_cut b v T hw hwC hZ, lintegral_map hF measurable_snd.fst.fst]
  rw [← hStationary]
  change (∫⁻ p, (F ∘ subperiodCanonicalPhaseRead b T hl hr phase) p
    ∂canonicalStaticFieldTiltedLaw b v T w (-1)) = _
  rw [lintegral_staticProbeTiltedLaw_eq_subperiodTwoCutSum b v T hZ hl hr ht hw hwC
      (hF.comp (measurable_subperiodCanonicalPhaseRead b T hl hr phase))]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro σ _
  let G (p : SubperiodOuterRecord b × ((Fin b.particles × Fin 2) → ConfigurationPath 1 b.side)) :=
    F (subperiodOuterPhaseConfiguration b phase p.1)
  have hOut : Measurable (subperiodOuterPhaseConfiguration b phase) := by
    fin_cases phase
    · exact measurable_snd.fst.fst
    · exact measurable_fst.snd
    · exact measurable_snd.snd.fst
  have hG : Measurable G := hF.comp (hOut.comp measurable_fst)
  refine Eq.trans ?_ (lintegral_staticProbeSubperiodLiftedBranch_project b v hl hr τ σ hw hG).symm
  apply lintegral_congr
  intro p
  let V := {X | F X = F (read (τ.symm * σ, loopSampleRelabelSecondCut b τ p))}
  have hV (ρ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      relabelConfiguration b ρ X ∈ V ↔ X ∈ V := by
    change (F (relabelConfiguration b ρ X) = _) ↔ (F X = _)
    rw [hSym ρ]
  have h := (fixedTwoCut_phaseRead_mem b T hl hr ht τ σ phase p V hV).mpr rfl
  change F (subperiodOuterPhaseConfiguration b phase
    (fixedTwoCutSubperiodPinnedArmArray b hl hr τ σ (subperiodCanonicalAssignment τ σ) p).1) =
    F (read (τ.symm * σ, loopSampleRelabelSecondCut b τ p)) at h
  change _ * F (read (τ.symm * σ, loopSampleRelabelSecondCut b τ p)) = _ * _
  rw [← h]

end
end BoseEinstein
