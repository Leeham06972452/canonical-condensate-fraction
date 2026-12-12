import BoseEinstein.DeletionTransportClosedCutoffMesh
import BoseEinstein.DeletionTransportCanonicalArmTests

/-! # Oscillation support of recorded subperiod survivors -/

namespace BoseEinstein.CanonicalSubperiodPair

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge

noncomputable section

open private torusDistance_deletionTerminalArmAnchor_le from BoseEinstein.DeletionTransportCanonicalArmTests

set_option maxHeartbeats 950000 in
/-- Allowed lifted paths satisfy the projected confinement and both
physical-time oscillation estimates. The assertion uses the actual
regularity test of the recorded subperiod, including its chosen clock. -/
theorem projected_mem_physicalGood_of_allowed {b : Box} {Ω : Type*} [MeasurableSpace Ω]
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (ht : 0 < D.duration)
    (ω : Ω) (frozen : FrozenArm F → CanonicalSubperiodLift b) (j : RemainingArm F)
    (a : CanonicalSubperiodLift b) (hFit : FitsAnchor D τ σ F ω j a)
    (hAllowed : a ∈ (D.dynamicGeometry baseline).allowedArms Finset.univ F D.markPosition fill (ω, frozen) j)
    (p : LabelledEndpoints ⟨1, b.side⟩) :
    (p, openArmPinnedSamplePath b.side D.duration a.2) ∈
      deletionArmPhysicalGood b.side (observedAnchor D τ σ F ω j) D.duration D.r D.u := by
  let C := (D.dynamicGeometry baseline).recordedContext ω F (D.markPosition ω) fill frozen
  let q := (a, D.markPosition ω j.val.1 j.val.2)
  let path := leg D.duration a.2.1 a.2.2.1 a.2.2.2
  have hPass : ¬ C.initialArmBad q := (hAllowed (Finset.mem_univ _)).1
  have hir : ¬ C.armIrregular a := fun h ↦ hPass (Or.inl h)
  have hR : MarkedSegment.RegularPiece D.u
      (fun s ↦ (WithLp.toLp 2 (path (openArmElapsedClock D.duration s)) : Position))
      (Icc 0 D.duration) := by
    change ¬ ¬ ∀ J ∈ ({Icc 0 D.duration} : Finset (Set ℝ)), MarkedSegment.RegularPiece D.u
      (fun s ↦ (WithLp.toLp 2 (path (openArmElapsedClock D.duration s)) : Position)) J at hir
    exact not_not.mp hir _ (Finset.mem_singleton_self _)
  have hMem (s : Time) : D.duration * (s : ℝ) ∈ Icc 0 D.duration :=
    ⟨mul_nonneg ht.le s.property.1, mul_le_of_le_one_right ht.le s.property.2⟩
  have hClock (s : Time) : openArmElapsedClock D.duration (D.duration * (s : ℝ)) = s := by
    apply Subtype.ext
    rw [openArmElapsedClock_val ht (hMem s), mul_comm, mul_div_cancel_right₀ _ ht.ne']
  have hTime (s q : Time) : |D.duration * (s : ℝ) - D.duration * (q : ℝ)| =
      D.duration * |(s : ℝ) - (q : ℝ)| := by
    rw [← mul_sub, abs_mul, abs_of_pos ht]
  have hDist (s q : Time) :
      torusDistance b.side (openArmPinnedSamplePath b.side D.duration a.2 s 0)
        (openArmPinnedSamplePath b.side D.duration a.2 q 0) ≤
          dist (WithLp.toLp 2 (path s) : Position) (WithLp.toLp 2 (path q) : Position) := by
    rw [openArmPinnedSamplePath_apply, openArmPinnedSamplePath_apply, dist_eq_norm]
    exact torusDistance_deletionTerminalArmAnchor_le b.side _ _
  refine ⟨projected_mem_confined_of_allowed b τ σ F baseline fill D ω frozen j a hFit hAllowed, ?_, ?_⟩
  · intro s q hsq
    have h := hR.1 _ (hMem s) _ (hMem q) ((hTime s q).trans_le hsq)
    exact (hDist s q).trans (by simpa only [hClock] using h)
  · intro s q hsq
    have h := hR.2 _ (hMem s) _ (hMem q) ((hTime s q).trans_le hsq)
    exact (hDist s q).trans (by simpa only [hClock] using h)

end
end BoseEinstein.CanonicalSubperiodPair
