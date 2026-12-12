import BoseEinstein.SparseFieldWeightedSector
import BoseEinstein.CanonicalLongProbeLowerTail
import BoseEinstein.CanonicalTerminalCountMean
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local excess in the repulsive canonical field

The unperturbed field occupation bounds the excess in an active sector.
A spatial occupation bound at that excess gives the canonical pressure
estimate used in the long-cycle and eligible-mark lower tails.
-/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
open private loopBranchPath_translate_at from BoseEinstein.ConfinedSingletonTranslation

noncomputable section

private theorem integral_canonicalFirstHalf_indicator (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (u : Time) (i : Fin b.particles) :
    (∫ p, D.indicator (1 : Torus b.side → ℝ) (canonicalLoopHalfPath b T false p u i)
      ∂canonicalLoopMeasure b v T) = (volume : Measure (Torus b.side)).real D / b.side.val ^ 3 := by
  let μ := canonicalLoopMeasure b v T
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let f (p : CanonicalLoopSample b) := canonicalLoopHalfPath b T false p u i
  have hf : Measurable f := ((measurable_pi_apply i).comp (continuous_eval_const u).measurable).comp
    (measurable_canonicalLoopHalfPath b T false)
  let _ := localState_torusVolume_isAddHaarMeasure b.side
  let _ : (μ.map f).IsAddLeftInvariant := isAddLeftInvariant_map_of_equivariant μ f hf
    (translateCanonicalLoopSample b)
    (fun z ↦ (translateCanonicalLoopSample_preserving b v T z).measurable)
    (fun z ↦ (translateCanonicalLoopSample_preserving b v T z).map_eq)
    (fun z p ↦ by
      funext k
      change loopBranchPath b (T.val⁻¹ / 2) (p.2.1.1 + (fun _ ↦ z), p.2.1.2 + (fun _ ↦ z))
        p.2.2.1 u i k = z k + loopBranchPath b (T.val⁻¹ / 2) p.2.1 p.2.2.1 u i k
      rw [loopBranchPath_translate_at b (fun _ ↦ z), add_comm])
    (fun _ ↦ measurable_const.add measurable_id)
  have hV : 0 < (volume : Measure (Torus b.side)).real univ := by
    rw [localState_torusVolumeReal]
    exact pow_pos b.side.property _
  have hI := stationary_measure_real_apply (μ.map f) volume hV D
  rw [localState_torusVolumeReal, show (μ.map f).real univ = 1 by
    rw [measureReal_def, Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]
    exact ENNReal.toReal_one, mul_one] at hI
  have hIndicator : Measurable (D.indicator (1 : Torus b.side → ℝ)) := measurable_const.indicator hD
  rw [← integral_map hf.aemeasurable hIndicator.aestronglyMeasurable, integral_indicator_one hD]
  exact hI

/-- Each instantaneous marginal of the unperturbed loop is stationary in
space. Its period-averaged probe occupation is exactly the volume fraction
times the canonical particle number. -/
theorem integral_canonicalStaticFieldOccupation_indicator (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) :
    (∫ p, canonicalStaticFieldOccupation b T (D.indicator 1) p ∂canonicalLoopMeasure b v T) =
      (b.particles : ℝ) * ((volume : Measure (Torus b.side)).real D / b.side.val ^ 3) := by
  let μ := canonicalLoopMeasure b v T
  let _ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let f := D.indicator (1 : Torus b.side → ℝ)
  have hf : Measurable f := measurable_const.indicator hD
  let F (i : Bool) (p : CanonicalLoopSample b × Time) :=
    ∑ j : Fin b.particles, f (canonicalLoopHalfPath b T i p.1 p.2 j)
  have hF (i : Bool) : Measurable (F i) := by
    have hEval : Continuous (fun p : ConfigurationPath b.particles b.side × Time ↦ p.1 p.2) := by
      fun_prop
    have hp : Measurable (fun p : CanonicalLoopSample b × Time ↦ (canonicalLoopHalfPath b T i p.1, p.2)) :=
      ((measurable_canonicalLoopHalfPath b T i).comp measurable_fst).prodMk measurable_snd
    exact Finset.measurable_sum _ (fun _ _ ↦ hf.comp ((measurable_pi_apply _).comp
      (hEval.measurable.comp hp)))
  have hBound (i : Bool) (p) : ‖F i p‖ ≤ (b.particles : ℝ) := by
    unfold F
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : Fin b.particles, (1 : ℝ) := Finset.sum_le_sum (fun j _ ↦ by
        by_cases hx : canonicalLoopHalfPath b T i p.1 p.2 j ∈ D <;> simp [f, hx])
      _ = _ := by simp
  have hInt (i : Bool) : Integrable (F i) (μ.prod (volume : Measure Time)) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound (hF i).aestronglyMeasurable _
      (Eventually.of_forall (hBound i)))
  have hHalf (i : Bool) : Integrable (fun p ↦ staticFieldHalfOccupation b f
      (canonicalLoopHalfPath b T i p)) μ := (hInt i).integral_prod_left
  have hSame : (∫ p, staticFieldHalfOccupation b f (canonicalLoopHalfPath b T true p) ∂μ) =
      ∫ p, staticFieldHalfOccupation b f (canonicalLoopHalfPath b T false p) ∂μ := by
    rw [← integral_map (measurable_canonicalLoopHalfPath b T true).aemeasurable
      (measurable_staticFieldHalfOccupation b hf).aestronglyMeasurable,
      ← integral_map (measurable_canonicalLoopHalfPath b T false).aemeasurable
        (measurable_staticFieldHalfOccupation b hf).aestronglyMeasurable]
    rw [(measurePreserving_canonicalLoopHalfPath b v T true).map_eq,
      (measurePreserving_canonicalLoopHalfPath b v T false).map_eq]
  change (∫ p, (staticFieldHalfOccupation b f (canonicalLoopHalfPath b T false p) +
    staticFieldHalfOccupation b f (canonicalLoopHalfPath b T true p)) / 2 ∂μ) = _
  rw [integral_div, integral_add (hHalf false) (hHalf true), hSame, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
  change (∫ p, (∫ u : Time, F false (p, u)) ∂μ) = _
  rw [integral_integral_swap (hInt false)]
  have hh (u : Time) : (∫ p, F false (p, u) ∂μ) =
      (b.particles : ℝ) * ((volume : Measure (Torus b.side)).real D / b.side.val ^ 3) := by
    have hEach (j : Fin b.particles) : Integrable
        (fun p ↦ f (canonicalLoopHalfPath b T false p u j)) μ := by
      have hm := hf.comp (((measurable_pi_apply j).comp (continuous_eval_const u).measurable).comp
        (measurable_canonicalLoopHalfPath b T false))
      apply memLp_one_iff_integrable.mp
      exact MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun p ↦ by
        by_cases hx : canonicalLoopHalfPath b T false p u j ∈ D <;> simp [f, hx])
    change (∫ p, ∑ j, f (canonicalLoopHalfPath b T false p u j) ∂μ) = _
    rw [integral_finsetSum _ (fun j _ ↦ hEach j)]
    dsimp only [f, μ]
    simp_rw [integral_canonicalFirstHalf_indicator b v T hZ hD u]
    simp
  simp_rw [hh, integral_const, probReal_univ, one_smul]

/-- In an active sector the excess is bounded by the unperturbed canonical
field work. The logarithmic sector weight has no cost at the maximum. -/
theorem staticFieldSectorExcess_le_of_repulsive_active (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) {s μ : ℝ} (hs : 0 ≤ s) (hf₀ : ∀ x, 0 ≤ f x)
    (hZ : 0 < interactionPartitionFunction b v T) (j : Fin (b.particles + 1))
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T)
    (hActive : staticFieldMaxSectorRatio b v T f (-s) μ = staticFieldSectorRatio b v T f (-s) μ j) :
    staticFieldSectorExcess b v T f (-s) μ j ≤
      s * (∫ p, canonicalStaticFieldOccupation b T f p ∂canonicalLoopMeasure b v T) := by
  rw [staticFieldSectorExcess_eq_log b v T hf hC (-s) μ j hZ hZj,
    staticFieldMaxSectorRatio_mul_weight b v T hf hC (-s) μ j hZ, ← hActive]
  have hLog := neg_log_staticFieldMaxSectorRatio_le_reference b v T hf hC (-s) μ hZ
  have hTilt₀ : 0 ≤ canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f (-s) :=
    integral_nonneg (canonicalStaticFieldOccupation_nonneg (b.withParticles j) T hf₀)
  linarith only [hLog, mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hTilt₀]

/-- The localized occupation estimate is needed only at the excess budget
set by the unperturbed canonical field work. Maximizing over the nonempty
physical sectors supplies the state at which to use that estimate. -/
theorem canonicalRepulsiveFieldPressure_le_of_localExcess (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) {s μ mass : ℝ} (hs : 0 ≤ s) (hf₀ : ∀ x, 0 ≤ f x)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hSupport : ∀ j : Fin (b.particles + 1), 0 < interactionPartitionFunction (b.withParticles j) v T →
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j) ≤
        canonicalFreeEnergy (b.withParticles j) v T)
    (hLocal : ∀ j : Fin (b.particles + 1), 0 < interactionPartitionFunction (b.withParticles j) v T →
      staticFieldSectorExcess b v T f (-s) μ j ≤
        s * (∫ p, canonicalStaticFieldOccupation b T f p ∂canonicalLoopMeasure b v T) →
      mass ≤ canonicalStaticFieldTiltedOccupation (b.withParticles j) v T f (-s)) :
    canonicalStaticFieldPressure b v T f (-s) ≤ -s * mass := by
  obtain ⟨j, hActive⟩ := exists_staticFieldActiveSector b v T f (-s) μ
  have hQ := staticFieldMaxSectorRatio_pos b v T hf hC (-s) μ hZ
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T (f := f)
    (-s) μ j (hActive ▸ hQ)
  have hExcess := staticFieldSectorExcess_le_of_repulsive_active b v T hf hC hs hf₀ hZ j hZj hActive
  have hMean := hLocal j hZj hExcess
  have hWork := mul_le_mul_of_nonpos_left hMean (neg_nonpos.mpr hs)
  have hPressure := staticFieldMaxPressure_le b v T hf hC (-s) μ j hZ hZj hActive
    (hSupport j hZj) hWork
  have hRef := staticFieldSectorRatio_log b v T hf hC (-s) μ b.particles hZ hZ
  change T.val * Real.log (staticFieldSectorRatio b v T f (-s) μ b.particles) =
    canonicalStaticFieldPressure b v T f (-s) - (canonicalFreeEnergy b v T -
      canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - b.particles)) at hRef
  simp only [sub_self, mul_zero, add_zero, sub_zero] at hRef
  rw [← hRef]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (staticFieldSectorRatio_pos b v T hf hC (-s) μ
    b.particles hZ hZ) (staticFieldSectorRatio_le_max b v T f (-s) μ (Fin.last b.particles)))
    T.property.le).trans hPressure

/-- A lower bound on repulsively tilted occupation at the localized excess
budget, together with the thermal short-cycle moment, gives the canonical
long-cycle shortage bound used by the joint eligible-mark estimate. -/
theorem canonicalLoop_real_longCycleProbeCount_lowerTail_of_localExcess (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (Q : ℕ)
    {field fieldShort μ thermal margin scale budget : ℝ} (hfield : 0 ≤ field) (hfieldShort : 0 ≤ fieldShort)
    (hSupport : ∀ j : Fin (b.particles + 1), 0 < interactionPartitionFunction (b.withParticles j) v T →
      canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j) ≤
        canonicalFreeEnergy (b.withParticles j) v T)
    (hBudget : (field * T.val) * ((b.particles : ℝ) *
      ((volume : Measure (Torus b.side)).real D / b.side.val ^ 3)) ≤ budget)
    (hLocal : ∀ j : Fin (b.particles + 1), 0 < interactionPartitionFunction (b.withParticles j) v T →
      staticFieldSectorExcess b v T (D.indicator 1) (-(field * T.val)) μ j ≤ budget →
      (thermal + margin) * scale ≤ canonicalStaticFieldTiltedOccupation (b.withParticles j) v T
        (D.indicator 1) (-(field * T.val)))
    (hShort : mgf (canonicalShortCycleProbeCount b T D Q) (canonicalLoopMeasure b v T) fieldShort ≤
      Real.exp (fieldShort * ((thermal + margin / 8) * scale))) :
    (canonicalLoopMeasure b v T).real {p | canonicalLongCycleProbeCount b T D Q p ≤ (margin / 4) * scale} ≤
      Real.exp (-field * (margin * scale / 2)) + Real.exp (-fieldShort * (margin * scale / 8)) := by
  have hP := canonicalRepulsiveFieldPressure_le_of_localExcess b v T (f := D.indicator 1)
    (measurable_const.indicator hD) (C := 1)
    (fun x ↦ by by_cases hx : x ∈ D <;> simp [hx])
    (mul_nonneg hfield T.property.le) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one)) hZ hSupport
    (fun j hZj hExcess ↦ hLocal j hZj (by
      rw [integral_canonicalStaticFieldOccupation_indicator b v T hZ hD] at hExcess
      exact hExcess.trans hBudget))
  have hPressure : canonicalStaticFieldPressure b v T (D.indicator 1) (-field * T.val) ≤
      T.val * (-field * ((thermal + margin) * scale)) := by
    rw [show -field * T.val = -(field * T.val) by ring,
      show T.val * (-field * ((thermal + margin) * scale)) =
        -(field * T.val) * ((thermal + margin) * scale) by ring]
    exact hP
  exact canonicalLoop_real_longCycleProbeCount_lowerTail_of_pressure b v T hZ hD Q
    hfield hfieldShort hPressure hShort

end
end BoseEinstein
