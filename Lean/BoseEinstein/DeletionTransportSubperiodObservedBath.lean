import BoseEinstein.DeletionTransportSubperiodObservedLift

/-! # The measured bath certificate from observed frozen data -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1400000 in
/-- Construct the measured subperiod bath directly from the recorded
same-half visitors and the actual retained tests. The chart and
bridge-quality controls have explicit bounds. -/
theorem exists_subperiodLocalArmBathCertificate_of_observed {b : Box} {Ω : Type*} [MeasurableSpace Ω]
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (v : Interaction) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (z : Ω × (FrozenArm F → CanonicalSubperiodLift b))
    (j : RemainingArm F) (p : LabelledEndpoints ⟨1, b.side⟩)
    (hEnd : p.2 0 = D.markPosition z.1 j.val.1 j.val.2)
    (hPins : SubperiodObservedFrozenPins D τ σ F z) :
    ∃ (c : ℝ) (M : ℝ≥0∞), 0 < c ∧ M < ∞ ∧
      ∀ {period timeScale : ℝ}, 0 < timeScale → D.duration ≤ timeScale * D.r ^ 2 →
          0 < D.duration → 2 * D.duration < period →
          0 < D.u → D.u ≤ 1 → 0 ≤ D.r →
          2 * D.u ^ (1 / 4 : ℝ) < D.duration →
          6 * D.r * D.u ^ (1 / 4 : ℝ) ≤ D.duration * (D.u ^ (1 / 16 : ℝ) / 20) →
          6 * D.r * D.u ^ (7 / 4 : ℝ) ≤ D.duration * (D.u ^ (4 / 5 : ℝ) / 2) →
          confinementRange v ≤ D.u ^ (4 / 5 : ℝ) →
          confinementRange v + 2 * (D.u ^ (1 / 16 : ℝ) / 10) < D.clearance / 2 →
          10 * D.r + subperiodObservedFrozenBound D.duration D.u D.r ≤ b.side.val / 2 →
          let a := localTorusPositionLift b.side (p.1 0)
          let x := deletionTerminalArmEnd b.side a (p.2 0)
          let H := subperiodLocalFrozenBath F D.duration z.2 j (p.1 0) D.r
          let K := MarkedSegment.SubperiodFragment.BathInterval (Equiv.refl Bool) false true
            (fun _ : H ↦ .terminal) (fun _ ↦ true)
          let quality := M * ENNReal.ofReal (Real.exp (-c / timeScale)) + deletionArmMeshLoss D.duration D.u
          subperiodRetainedStaticTests D F baseline fill z j (subperiodCanonicalAnchorTag τ σ j.val) a x →
          ∃ G : DeletionArmBathGeometry H K,
            SubperiodLocalArmBathCertificate D v τ σ F baseline fill z j p G D.duration period
              D.visitorCap (D.clearance / 2) (subperiodObservedFrozenBound D.duration D.u D.r) {p.2 0} quality := by
  obtain ⟨c, M, hc, hM, hQuality⟩ := exists_deletionSubperiodArmQuality_loss
  refine ⟨c, M, hc, hM, ?_⟩
  intro period timeScale hScale hT ht hShort hu hu₁ hr hBuffer hDrift₁ hDrift₂ hRange hSep hRoom
    a x H K quality hStatic
  have ha : deletionTerminalArmAnchor b.side a = p.1 0 := localTorusPositionProject_lift b.side _
  have hReach := hStatic.1
  change ¬ 6 * D.r < torusDistance b.side (deletionTerminalArmAnchor b.side a)
    (D.markPosition z.1 j.val.1 j.val.2) at hReach
  rw [ha, ← hEnd] at hReach
  have hChord : openArmLiftedNorm (x - a) ≤ 6 * D.r := by
    change ‖(WithLp.toLp 2 (fun i ↦ x i - a i) : Position)‖ ≤ _
    rw [show (fun i ↦ x i - a i) = fun i ↦ torusLocalPosition b.side (deletionTerminalArmAnchor b.side a) (p.2 0) i
      from deletionTerminalArmEnd_sub b.side a (p.2 0)]
    change ‖torusLocalPosition b.side (deletionTerminalArmAnchor b.side a) (p.2 0)‖ ≤ _
    rw [norm_torusLocalPosition, ha]
    exact le_of_not_gt hReach
  have hLoss := hQuality ht (le_rfl (a := D.duration)) hu hu₁ hr hScale hT
    (show D.duration < period by linarith only [ht, hShort]) a x hChord (confinementRange v)
  obtain ⟨shift, hShift, hLift⟩ := exists_subperiodLocalFrozenBath_shift_of_staticTests D τ σ F
    baseline fill z j p ht hu hStatic
  have hGap := subperiodLocalFrozenBath_pinGap_of_staticTests D τ σ F baseline fill z j p hEnd hPins hStatic
  exact exists_subperiodLocalArmBathCertificate D v τ σ F baseline fill z j p ht hShort hu hu₁ hr hBuffer
    hDrift₁ hDrift₂ hRange hSep hRoom shift hShift hLift (fun i pin ↦ (hGap i pin).le) hStatic hLoss

end
end BoseEinstein
