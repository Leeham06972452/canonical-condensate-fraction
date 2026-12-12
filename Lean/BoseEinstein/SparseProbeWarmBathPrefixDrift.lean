import BoseEinstein.SparseProbeWarmBathPrefixEscape
import BoseEinstein.SparseProbeWarmInitialProposalDrift
import BoseEinstein.SparseProbeWarmDriftScaling

/-! Uniform initial escape on the physical warm prefix with bounded pin speed. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Set MeasureTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private measurableSet_sparseProbeBathEscapes from BoseEinstein.SparseProbeWarmBathPrefixEscape

noncomputable section

set_option maxHeartbeats 1100000 in
/-- A direct initial prefix staying near its anchor has a cubic
escape estimate in the physical prefix duration. -/
theorem exists_sparseWholePeriodDirectBathPrefix_escape_le_of_pinSpeed :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Subsingleton s.Active]
      (a : s.Active) (z : s.RootRemovedExposed a → Torus b.side) (d : Fin 2)
      (x : Torus b.side) (cutoff : Time) {H radius : ℝ}, 0 < radius → 0 ≤ H →
      H * Real.sqrt (2 * s.armDuration.val) ≤ s.armDuration.val →
      s.halfTime.val * (cutoff : ℝ) ≤ 1 →
      torusDistance b.side (s.sparseWholePeriodAnchor a z (d = 0)) x ≤ H * Real.sqrt (2 * s.armDuration.val) →
      (∫⁻ β, (if ∃ q : Time, radius < torusDistance b.side (s.sparseWholePeriodAnchor a z (d = 0))
          (s.sparseWholePeriodDirectBathPrefix a z (fun e ↦ s.sparseWholePeriodCenteredEnd a z e x) d cutoff β q 0)
          then 1 else 0 : ℝ≥0∞) ∂Bridge.law) ≤
        ENNReal.ofReal (C * (Real.sqrt (2 * s.halfTime.val * (cutoff : ℝ)) / radius) ^ 3) := by
  classical
  obtain ⟨C, hC, hMove⟩ := exists_sparseProbeInitialProposalMove_le_of_prefixDrift
  refine ⟨C, hC, ?_⟩
  intro b k s _ a z d x cutoff H radius hRadius hH hSpeed hTime hPin
  let anchor := s.sparseWholePeriodAnchor a z (d = 0)
  let u := localTorusPositionLift b.side anchor
  let v := s.sparseWholePeriodCenteredEnd a z d x
  let p := sparseProbeWarmAnchorPrefixTime k cutoff
  have hAnchor : (sparseRootArmIndex s a d).2 = decide (d = 0) := by fin_cases d <;> rfl
  have hNorm : ‖u - v‖ ≤ H * Real.sqrt (2 * s.armDuration.val) := by
    have h := s.norm_sparseWholePeriodCenteredEnd_sub_le a z d x
    rw [hAnchor] at h
    exact h.trans hPin
  have hCoord (j : Fin 3) : |v j - u j| ≤ H * Real.sqrt (2 * s.armDuration.val) := by
    rw [abs_sub_comm, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (u - v) j).trans hNorm
  let E := sparseProbeInitialProposalMove b.side s.armDuration.val u v p radius
  let P := s.sparseWholePeriodDirectBathPrefix a z (fun e ↦ s.sparseWholePeriodCenteredEnd a z e x) d cutoff
  have hE : MeasurableSet E := by
    let A := {γ : ConfigurationPath 1 b.side | ∃ q : Time, radius < torusDistance b.side anchor (γ q 0)}
    have hA : MeasurableSet A := measurableSet_sparseProbeBathEscapes b.side anchor radius
    have hEq : E = P ⁻¹' A := by
      ext β
      unfold E sparseProbeInitialProposalMove P A
      rw [localTorusPositionProject_lift]
      rfl
    rw [hEq]
    exact (s.measurable_sparseWholePeriodDirectBathPrefix a z _ d cutoff) hA
  have hScale : 2 * s.armDuration.val * (p : ℝ) = 2 * s.halfTime.val * (cutoff : ℝ) := by
    rw [s.armDuration_val]
    change 2 * ((halfPieces k : ℝ) * s.halfTime.val) * ((cutoff : ℝ) / (halfPieces k : ℝ)) = _
    have hK : (halfPieces k : ℝ) ≠ 0 := by unfold halfPieces; positivity
    field_simp
  have hInt : (∫⁻ β, (if ∃ q : Time, radius < torusDistance b.side anchor (P β q 0)
      then 1 else 0 : ℝ≥0∞) ∂Bridge.law) = Bridge.law E := by
    rw [← lintegral_indicator_one hE]
    refine lintegral_congr fun β ↦ ?_
    have hMem : β ∈ E ↔ ∃ q : Time, radius < torusDistance b.side anchor (P β q 0) := by
      unfold E sparseProbeInitialProposalMove P
      rw [localTorusPositionProject_lift]
      rfl
    by_cases h : β ∈ E
    · rw [indicator_of_mem h, ite_eq_left (hMem.mp h)]
      rfl
    · rw [indicator_of_notMem h, ite_eq_right (hMem.not.mp h)]
  change (∫⁻ β, (if ∃ q : Time, radius < torusDistance b.side anchor (P β q 0)
      then 1 else 0 : ℝ≥0∞) ∂Bridge.law) ≤ _
  rw [hInt, ← hScale]
  have hPhysical : s.armDuration.val * (p : ℝ) ≤ 1 := by linarith only [hScale, hTime]
  have hDrift := sparseProbe_warmNormalizedDrift_le_one s.armDuration.property hH p.property.1 hPhysical hSpeed
  exact hMove b.side s.armDuration.property u v hH hCoord p hDrift hRadius

end
end BoseEinstein.OpenArmWholePeriodStitch
