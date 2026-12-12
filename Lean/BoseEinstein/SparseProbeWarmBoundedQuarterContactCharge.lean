import BoseEinstein.SparseProbeWarmBoundedQuarterMean
import BoseEinstein.SparseProbeWarmCanonicalBathError
import BoseEinstein.SparseProbeWarmSurvivalBathOnly

/-! Read out the bounded replant rejection using physical self and bath charges. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private SparseWarmPiece from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

set_option maxHeartbeats 2100000 in
/-- At the actual chronological exterior, the bounded centered contact loss
is bounded by the dilute self-contact term and the canonical initial and
bulk charges on the same quarter cell. -/
theorem exists_warmQuarterRootCenteredContactLoss_le_canonicalCharge {c₀ A H : ℝ}
    (hc₀ : 0 < c₀) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Box) (a : BoundedRepulsion) (T : Temperature) (k : ℕ)
      {m : ℕ} (q : Child m) (old : CanonicalLoopSample b) (i : Fin b.particles),
      ∀ (hLong : halfPieces k < rootedCycleLength old.1 i),
      let s := sparseWholePeriodStitch b T k old.1 i hLong
      let root := sparseWholePeriodActiveRoot b T k old.1 i hLong
      let p := fixedTwoCutChronologicalPaths b (sparseWholePeriodHalfTime T) (Equiv.refl _) old.1 old.2
      let e := s.sparseRootExterior root p
      let D := sparseProbeCell b.side q (1 / 4)
      c₀ ≤ T.val⁻¹ / 2 →
      (∀ x ∈ D, ∀ d : Bool, torusDistance b.side (s.sparseWholePeriodAnchor root e.1 d) x ≤
        (H / 2) * Real.sqrt (2 * ((halfPieces k : ℝ) * (T.val⁻¹ / 2)))) →
      ∀ {u buffer : ℝ}, 0 < u → a.range ≤ A * u → 4 * u ^ 2 ≤ T.val⁻¹ / 2 →
      ∀ (cutoff : Time), 0 < (cutoff : ℝ) → buffer < T.val⁻¹ / 2 →
        buffer + u ^ 2 ≤ (T.val⁻¹ / 2) * (cutoff : ℝ) →
      let t := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
      let count := sparseWarmPhysicalMeshSize u (T.val⁻¹ / 2)
      let self := ENNReal.ofReal (C * u * t) +
        ((count * (2 * halfPieces k) ^ 2 : ℕ) : ℝ≥0∞) *
          sparseWarmSelfWindingTail b.side.val (Real.sqrt (2 * t)) H
      ENNReal.ofReal (warmQuarterRootCenteredContactLoss b a T k q i old.1 p) ≤
        (volume : Measure (Torus b.side)) D * self +
          ∫⁻ x in D, sparseProbeWarmCanonicalBathCharge b T k i u buffer cutoff a.range (old, x) := by
  obtain ⟨C, hC, hSelf⟩ := exists_sparseWholePeriodDirect_rejected_le_dilute_self_add_bath hc₀ hA hH
  refine ⟨C, hC, ?_⟩
  intro b a T k m q old i hLong s root p e D hβ hPins u buffer hu hRange hMesh cutoff hCut hBuffer hCutTime t count self
  have hT : s.armDuration.val = t := s.armDuration_val
  let proposal := staticProbeRootDirectProposal b D
  let P := s.sparseWholePeriodDirectSample root e.1 e.2 (s.sparseWholePeriodCenteredEnd root e.1 0)
    (s.sparseWholePeriodCenteredEnd root e.1 1)
  let clear := (fun p ↦ (s.reconstruct (P p)).2) ⁻¹' s.sparseWholePeriodLiveClear a.range
  let _ : IsFiniteMeasure proposal := by unfold proposal staticProbeRootDirectProposal; infer_instance
  have hLoss : ENNReal.ofReal (warmQuarterRootCenteredContactLoss b a T k q i old.1 p) = proposal clearᶜ := by
    simp only [warmQuarterRootCenteredContactLoss, hLong, dite_true]
    change ENNReal.ofReal (proposal clearᶜ).toReal = _
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hD : MeasurableSet D := measurableSet_sparseProbeCell b.side q (1 / 4)
  have hBound := hSelf s root e.1 e.2 hD hβ (fun x hx d ↦ by rw [hT]; exact hPins x hx _) hu a.range_pos.le hRange hMesh
  have hCount : Fintype.card (SparseWarmPiece s) = 2 * halfPieces k := by
    simp only [SparseWarmPiece, Fintype.card_prod, Fintype.card_fin, s.pieceCount]
  have hBath : proposal (P ⁻¹' s.sparseWholePeriodBathBad a.range) =
      sparseProbeWarmCanonicalBathError b T k old i D a.range := by
    simp only [sparseProbeWarmCanonicalBathError, hLong, dite_true]
    rfl
  dsimp only at hBound
  rw [hCount, hT, ← hLoss, hBath] at hBound
  exact hBound.trans (add_le_add le_rfl
    (sparseProbeWarmCanonicalBathError_le_charge b T k old i D a.range hu cutoff hCut hMesh hBuffer hCutTime))

end
end BoseEinstein
