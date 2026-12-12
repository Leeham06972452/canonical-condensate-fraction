import BoseEinstein.AdjacentFreeEnergyThermodynamic
import BoseEinstein.SparseFieldPressureCanonical

/-!
# Canonical sector competition under a static field

The chemical-potential support line makes every zero-field sector cost
nonnegative. In an active sector the pressure of the field is therefore
bounded by the tilted occupation of its own sector.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The fugacity-weighted perturbed sector partition ratio relative to the
unperturbed reference sector of `b`. -/
def staticFieldSectorRatio (b : Box) (v : Interaction) (T : Temperature)
    (f : Torus b.side → ℝ) (s μ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (μ * ((j : ℝ) - b.particles) / T.val) *
    (canonicalStaticFieldLoopMeasure (b.withParticles j) v T f s univ).toReal /
      interactionPartitionFunction b v T

theorem staticFieldSectorRatio_log (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (s μ : ℝ) (j : ℕ) (hZ : 0 < interactionPartitionFunction b v T)
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T) :
    T.val * Real.log (staticFieldSectorRatio b v T f s μ j) =
      canonicalStaticFieldPressure (b.withParticles j) v T f s -
        (canonicalFreeEnergy (b.withParticles j) v T - canonicalFreeEnergy b v T +
          μ * ((b.particles : ℝ) - j)) := by
  let B := b.withParticles j
  let Z := interactionPartitionFunction b v T
  let Zj := interactionPartitionFunction B v T
  let ν := canonicalLoopMeasure B v T
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
  let R := staticFieldPartitionRatio ν (canonicalStaticFieldOccupation B T f) (s / T.val)
  have hR : 0 < R := staticFieldPartitionRatio_pos ν (measurable_canonicalStaticFieldOccupation B T hf)
    (abs_canonicalStaticFieldOccupation_le B T hC) (s / T.val)
  unfold staticFieldSectorRatio
  rw [canonicalStaticFieldLoopMeasure_univ B v T hf hC hZj, ENNReal.toReal_ofReal (mul_pos hZj hR).le]
  change T.val * Real.log (Real.exp (μ * ((j : ℝ) - b.particles) / T.val) * (Zj * R) / Z) =
    T.val * Real.log R - (_ - _ + _)
  rw [Real.log_div (mul_pos (Real.exp_pos _) (mul_pos hZj hR)).ne' hZ.ne',
    Real.log_mul (Real.exp_ne_zero _) (mul_pos hZj hR).ne',
    Real.log_mul hZj.ne' hR.ne', Real.log_exp]
  unfold canonicalFreeEnergy
  field_simp [T.property.ne']
  ring

/-- At an active sector, the maximal fugacity-weighted pressure is
controlled by the tilted local mass. The last input is any upper bound on
the field work in that sector, for example a weighted maximum over sectors. -/
theorem staticFieldMaxPressure_le (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (s μ : ℝ) {Q M : ℝ} (j : ℕ)
    (hZ : 0 < interactionPartitionFunction b v T)
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) v T)
    (hActive : Q = staticFieldSectorRatio b v T f s μ j)
    (hSupport : canonicalFreeEnergy b v T - μ * ((b.particles : ℝ) - j) ≤
      canonicalFreeEnergy (b.withParticles j) v T)
    (hMass : s * (∫ p, canonicalStaticFieldOccupation (b.withParticles j) T f p ∂staticFieldTiltedLaw
        (canonicalLoopMeasure (b.withParticles j) v T)
        (canonicalStaticFieldOccupation (b.withParticles j) T f) (s / T.val)) ≤ M) :
    T.val * Real.log Q ≤ M := by
  rw [hActive, staticFieldSectorRatio_log b v T hf hC s μ j hZ hZj]
  apply le_trans _ ((canonicalStaticFieldPressure_bounds (b.withParticles j) v T hf hC hZj s).2.trans hMass)
  linarith

end
end BoseEinstein
