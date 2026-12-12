import BoseEinstein.DeletionTransportSubperiodVisitorBounds
import BoseEinstein.DeletionTransportSubperiodPairDilute

/-! # Measured subperiod baths in a common local chart -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

private def recordedDiagonalGeometry {F : Type*} (period t u : ℝ)
    (ht : 0 < t) (hu : 0 ≤ u) (hBuffer : 2 * u ^ (1 / 4 : ℝ) < t)
    (frozen : F → ℝ → Point) :=
  MarkedSegment.SubperiodFragment.frozenBath (Equiv.refl Bool) false true period t u ht hu hBuffer
    (fun _ : F ↦ .terminal) (fun _ ↦ true) frozen

set_option maxHeartbeats 1500000 in
/-- Build the local bath certificate directly from recorded candidate
and visitor pins. A fixed period translation may be used for each frozen
lift to put it in the candidate chart. -/
theorem exists_subperiodLocalArmBathCertificate {b : Box} {Ω : Type*} [MeasurableSpace Ω]
    (D : OpenArmSubperiodFreezeData Ω (Fin b.particles) (Fin b.particles) b.side)
    (v : Interaction) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (fill : CanonicalSubperiodLift b) (z : Ω × (FrozenArm F → CanonicalSubperiodLift b))
    (j : RemainingArm F) (p : LabelledEndpoints ⟨1, b.side⟩)
    {period gap frozenBound : ℝ} {qualityLoss : ℝ≥0∞}
    (ht : 0 < D.duration) (hShort : 2 * D.duration < period)
    (hu : 0 < D.u) (hu₁ : D.u ≤ 1) (hRadius : 0 ≤ D.r)
    (hBuffer : 2 * D.u ^ (1 / 4 : ℝ) < D.duration)
    (hDrift₁ : 6 * D.r * D.u ^ (1 / 4 : ℝ) ≤ D.duration * (D.u ^ (1 / 16 : ℝ) / 20))
    (hDrift₂ : 6 * D.r * D.u ^ (7 / 4 : ℝ) ≤ D.duration * (D.u ^ (4 / 5 : ℝ) / 2))
    (hRange : confinementRange v ≤ D.u ^ (4 / 5 : ℝ))
    (hSep : confinementRange v + 2 * (D.u ^ (1 / 16 : ℝ) / 10) < gap / 2)
    (hRoom : 10 * D.r + frozenBound ≤ b.side.val / 2) :
    let a := localTorusPositionLift b.side (p.1 0)
    let x := deletionTerminalArmEnd b.side a (p.2 0)
    let H := subperiodLocalFrozenBath F D.duration z.2 j (p.1 0) D.r
    let K := MarkedSegment.SubperiodFragment.BathInterval (Equiv.refl Bool) false true
      (fun _ : H ↦ .terminal) (fun _ ↦ true)
    ∀ shift : H → Point,
    (∀ i, localTorusPositionProject b.side (shift i) = 0) →
    (∀ (i : H) (s : Time), openArmLiftedNorm (leg D.duration (z.2 i).2.1
      (z.2 i).2.2.1 (z.2 i).2.2.2 s + shift i - a) ≤ frozenBound) →
    (∀ (i : H) (pin : Bool), gap ≤ torusDistance b.side (subperiodBufferPosition p pin)
      (openArmPinnedSamplePath b.side D.duration (z.2 i).2 (subperiodBufferPin pin) 0)) →
    subperiodRetainedStaticTests D F baseline fill z j (subperiodCanonicalAnchorTag τ σ j.val) a x →
    Bridge.law (deletionArmGood D.duration period a x D.r D.u (confinementRange v))ᶜ ≤ qualityLoss →
    ∃ G : DeletionArmBathGeometry H K,
      SubperiodLocalArmBathCertificate D v τ σ F baseline fill z j p G D.duration period
        D.visitorCap (gap / 2) frozenBound {p.2 0} qualityLoss := by
  intro a x H K shift hShift hLift hPins hStatic hQuality
  let frozen (i : H) (s : ℝ) := openArmPinnedEval D.duration (openArmElapsedClock D.duration) (z.2 i).2 s + shift i
  let G : DeletionArmBathGeometry H K := recordedDiagonalGeometry period D.duration D.u ht hu.le hBuffer frozen
  have ha : deletionTerminalArmAnchor b.side a = p.1 0 := localTorusPositionProject_lift b.side _
  have hClock (s : Time) : openArmElapsedClock D.duration (D.duration * (s : ℝ)) = s := by
    have hm : D.duration * (s : ℝ) ∈ Icc (0 : ℝ) D.duration :=
      ⟨mul_nonneg ht.le s.property.1, mul_le_of_le_one_right ht.le s.property.2⟩
    apply Subtype.ext
    rw [openArmElapsedClock_val ht hm, mul_comm, mul_div_cancel_right₀ _ ht.ne']
  have hGLift (i : H) (s : Time) : G.lift i s =
      leg D.duration (z.2 i).2.1 (z.2 i).2.2.1 (z.2 i).2.2.2 s + shift i := by
    change openArmPinnedEval D.duration (openArmElapsedClock D.duration) (z.2 i).2 (D.duration * (s : ℝ)) + _ = _
    unfold openArmPinnedEval
    rw [hClock]
  have hFrozen (i : H) (s : Time) : openArmPinnedSamplePath b.side D.duration (z.2 i).2 s 0 =
      deletionTerminalArmAnchor b.side (G.lift i s) := by
    rw [hGLift, openArmPinnedSamplePath_apply]
    change _ = localTorusPositionProject b.side (_ + shift i)
    rw [localTorusPositionProject_add, hShift, add_zero]
  have hDiagonal (i : H) (s q : Time) : G.overlap i s q ↔ s = q := by
    change MarkedSegment.SubperiodFragment.overlap .terminal .terminal (Equiv.refl Bool)
      period D.duration false true s q ↔ _
    rw [MarkedSegment.SubperiodFragment.overlap_same_iff .terminal _ ht hShort]
    simp
  have hPhase (i : H) : ∀ᵐ sv ∂subperiodDiagonalPhase D.duration, G.overlap i sv.1 sv.2 := by
    have hm : Measurable (fun s : Time ↦ (s, s)) := measurable_id.prodMk measurable_id
    have hS : MeasurableSet {sv : Time × Time | G.overlap i sv.1 sv.2} := by
      simp only [hDiagonal]
      exact (isClosed_eq continuous_fst continuous_snd).measurableSet
    apply Measure.ae_smul_measure _ (ENNReal.ofReal D.duration)
    exact (ae_map_iff hm.aemeasurable hS).mpr (Filter.Eventually.of_forall fun s ↦ (hDiagonal i s s).mpr rfl)
  have hClockBounds := MarkedSegment.SubperiodFragment.frozenBath_clock_bounds (Equiv.refl Bool)
    false true period D.duration D.u ht hu.le hBuffer (fun _ : H ↦ .terminal) (fun _ ↦ true) frozen
  have hStatic' := subperiodLocalFrozenBath_staticTests D F baseline fill z j ht _ a x hStatic
  have hH : H.card ≤ D.visitorCap := by simpa only [ha] using hStatic'.1
  have hReg (i : H) : MarkedSegment.RegularPiece D.u (fun s ↦ frozen i s) (Icc 0 (G.duration i)) := by
    have hI : i.val ∈ subperiodLocalFrozenBath F D.duration z.2 j (deletionTerminalArmAnchor b.side a) D.r := by
      rw [ha]
      exact i.property
    have hR := hStatic'.2 ⟨i.val, hI⟩
    have hEq (s q : ℝ) : dist (frozen i s) (frozen i q) ≤
        dist (WithLp.toLp 2 (openArmPinnedEval D.duration (openArmElapsedClock D.duration) (z.2 i).2 s) : Position)
          (WithLp.toLp 2 (openArmPinnedEval D.duration (openArmElapsedClock D.duration) (z.2 i).2 q) : Position) := by
      change dist (_ + shift i) (_ + shift i) ≤ _
      rw [dist_add_right]
      conv_rhs => rw [dist_eq_norm]
      change dist _ _ ≤ openArmLiftedNorm
        (openArmPinnedEval D.duration (openArmElapsedClock D.duration) (z.2 i).2 s -
          openArmPinnedEval D.duration (openArmElapsedClock D.duration) (z.2 i).2 q)
      apply (dist_pi_le_iff (show 0 ≤ openArmLiftedNorm _ from norm_nonneg _)).mpr
      intro k
      rw [Real.dist_eq]
      exact abs_position_apply_le_norm (WithLp.toLp 2
        (openArmPinnedEval D.duration (openArmElapsedClock D.duration) (z.2 i).2 s -
          openArmPinnedEval D.duration (openArmElapsedClock D.duration) (z.2 i).2 q)) k
    exact ⟨fun s hs q hq h ↦ (hEq s q).trans (hR.1 s hs q hq h),
      fun s hs q hq h ↦ (hEq s q).trans (hR.2 s hs q hq h)⟩
  have hCover : G.Covers D.duration D.u (gap / 2) a x := by
    refine MarkedSegment.SubperiodFragment.frozenBath_covers_of_torus_separation b.side
      (Equiv.refl Bool) false true ht hShort hu.le hBuffer (fun _ : H ↦ .terminal) (fun _ ↦ true) frozen a x ?_
    intro i end₁ end₂ hPhase _
    have hBC : end₁ = end₂ := by
      cases end₁ <;> cases end₂ <;> simp_all [MarkedSegment.SubperiodFragment.arm,
        MarkedSegment.SubperiodFragment.cutPhase]
    subst end₂
    change gap ≤ torusDistance b.side (deletionTerminalArmAnchor b.side (if end₁ then x else a))
      (deletionTerminalArmAnchor b.side (G.lift i (MarkedSegment.SubperiodFragment.pinTime end₁)))
    rw [← hFrozen]
    cases end₁
    · simpa only [subperiodBufferPosition, subperiodBufferPin, MarkedSegment.SubperiodFragment.pinTime,
        ha, Bool.false_eq_true, ite_false] using hPins i false
    · have hx : deletionTerminalArmAnchor b.side x = p.2 0 := deletionTerminalArmEnd_projects b.side _ _
      simpa only [subperiodBufferPosition, subperiodBufferPin, MarkedSegment.SubperiodFragment.pinTime,
        ite_true, hx] using hPins i true
  refine ⟨G, ?_⟩
  refine ⟨?_, hStatic, hFrozen, hDiagonal⟩
  refine ⟨hPhase, ht, le_rfl, hu, hu₁, hRadius, ?_, hDrift₁, hDrift₂, ?_, hReg, ?_,
    hSep, hRange, hClockBounds.1, hClockBounds.2.1, hClockBounds.2.2, ?_, hRoom, ?_, ?_⟩
  · linarith only [hBuffer, Real.rpow_nonneg hu.le (1 / 4 : ℝ)]
  · intro i
    exact ⟨ht.le, le_rfl⟩
  · intro y hy
    obtain rfl : y = p.2 0 := hy
    exact hCover
  · intro i s q _
    rw [hGLift]
    exact hLift i q
  · have hCard : Fintype.card K ≤ Fintype.card H :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact_mod_cast hCard.trans (by simpa using hH)
  · intro y hy
    obtain rfl : y = p.2 0 := hy
    exact hQuality

end
end BoseEinstein
