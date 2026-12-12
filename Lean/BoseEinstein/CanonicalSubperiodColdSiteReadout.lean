import BoseEinstein.CanonicalSubperiodColdArcReadout
import BoseEinstein.CanonicalSubperiodTerminalPhysicalSiteTests
import BoseEinstein.CanonicalMarkedIrregularMesh

/-! # Actual terminal site visits and oscillations in the cold arc coordinates -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open OAI.HardSphere.FreeVisits OAI.HardSphere.PathCutoff
open scoped Classical

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (r radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)

local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "Lift" => CanonicalSubperiodArmArray b

private def terminalOutwardLift (p : Lift) (i : Fin b.particles) (s : Fin 2) : EuclideanPath :=
  fun j ↦ ⟨fun q ↦ (D).armPath (canonicalSubperiodFreezeSample b p) (i, s) (reverseTime q) j,
    (continuous_apply j).comp
      (((D).armPath (canonicalSubperiodFreezeSample b p) (i, s)).continuous.comp
        reverseTime.continuous)⟩

theorem isPathLift_canonicalSubperiodOutwardArmPath (p : Lift) (i : Fin b.particles) (s : Fin 2) :
    IsPathLift (MarkedSegment.singleSegment (canonicalSubperiodOutwardArmPath b r s p) i)
      (terminalOutwardLift b r radius regularity clearance anchorCap visitorCap p i s) := by
  intro j q
  change (localTorusPositionProject b.side ((D).armPath (canonicalSubperiodFreezeSample b p) (i, s)
    (reverseTime q))) j = canonicalSubperiodOutwardArmPath b r s p q i j
  rw [canonicalSubperiod_outwardReadout_apply, openArmPinnedSamplePath_apply]
  rfl

/-- Every actual visitor is counted in the closed-ball projected test on
its own outward arm, including visits at either endpoint. -/
theorem canonicalSubperiod_pieceVisitsSite_outward (p : Lift) (z : Torus b.side)
    (i : Fin b.particles) (s : Fin 2)
    (hVisit : (D).pieceVisitsSite (canonicalSubperiodFreezeSample b p) z (i, s)) :
    pathVisitsBall b.side (200 * radius) z 0 (MarkedSegment.singleSegment (canonicalSubperiodOutwardArmPath b r s p) i) := by
  obtain ⟨t, _, ht⟩ := hVisit
  refine ⟨reverseTime (openArmElapsedClock r t), ?_⟩
  change torusDistance b.side (canonicalSubperiodOutwardArmPath b r s p (reverseTime (openArmElapsedClock r t)) i) z ≤ _
  rw [canonicalSubperiod_outwardReadout_apply, reverseTime_reverse, openArmPinnedSamplePath_apply,
    torusDistance_comm]
  exact ht.le

set_option maxHeartbeats 1700000 in
private theorem canonicalSubperiod_pieceIrregular_lift (hr : 0 < r) (p : Lift) (i : Fin b.particles) (s : Fin 2)
    (hBad : ((D).sampledLayout.context (canonicalSubperiodFreezeSample b p)).pieceIrregular (i, s)) :
    goodSiteLiftIrregular r regularity (terminalOutwardLift b r radius regularity clearance anchorCap visitorCap p i s) := by
  let path := (D).armPath (canonicalSubperiodFreezeSample b p) (i, s)
  let ζ := terminalOutwardLift b r radius regularity clearance anchorCap visitorCap p i s
  let clock := openArmElapsedClock r
  let P (t : ℝ) := (WithLp.toLp 2 (path (clock t)) : Position)
  change ¬ MarkedSegment.RegularPiece regularity P (Icc 0 r) at hBad
  by_contra hNo
  apply hBad
  have hOsc (j : Bool) :
      MarkedSegment.PieceOscillation P (Icc 0 r) (goodSiteOscillationTime regularity j)
        (goodSiteOscillationCutoff regularity j) := by
    intro t ht q hq hshort
    let u := reverseTime (clock t)
    let v := reverseTime (clock q)
    have hGap : r * |(u : ℝ) - (v : ℝ)| = |t - q| := by
      change r * |1 - (openArmElapsedClock r t : ℝ) - (1 - (openArmElapsedClock r q : ℝ))| = _
      rw [openArmElapsedClock_val hr ht, openArmElapsedClock_val hr hq,
        show 1 - t / r - (1 - q / r) = (q - t) / r by ring, abs_div, abs_of_pos hr,
        mul_div_cancel₀ _ hr.ne', abs_sub_comm]
    have hDist : dist (P t) (P q) ≤ liftedDiameter u v ζ := by
      have hEq : liftedDiameterMap u v ζ (0, 1) = dist (P t) (P q) := by
        rw [PiLp.dist_eq_of_L2]
        change Real.sqrt (∑ j, (ζ j (intervalTime u v 0) - ζ j (intervalTime u v 1)) ^ 2) =
          Real.sqrt (∑ j, dist (path (clock t) j) (path (clock q) j) ^ 2)
        rw [intervalTime_zero, intervalTime_one]
        simp only [ζ, terminalOutwardLift, ContinuousMap.coe_mk, u, v, reverseTime_reverse, Real.dist_eq, sq_abs, path]
      rw [← hEq]
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, liftedDiameter] using
        ContinuousMap.norm_coe_le_norm (liftedDiameterMap u v ζ) (0, 1))
    have hLe : liftedDiameter u v ζ ≤ goodSiteOscillationCutoff regularity j :=
      le_of_not_gt (fun h ↦ hNo ⟨j, u, v, hGap.trans_le hshort, h⟩)
    exact hDist.trans hLe
  exact ⟨hOsc false, hOsc true⟩

/-- The lifted freezer test implies the measurable projected mesh test
at the two physical oscillation scales. -/
theorem canonicalSubperiod_pieceIrregular_mem_projected (hr : 0 < r) (hu : 0 < regularity)
    (hTime : ∀ j, goodSiteOscillationTime regularity j ≤ r)
    (hSide : ∀ j, goodSiteOscillationCutoff regularity j < b.side.val / 2)
    (p : Lift) (i : Fin b.particles) (s : Fin 2)
    (hBad : ((D).sampledLayout.context (canonicalSubperiodFreezeSample b p)).pieceIrregular (i, s)) :
    MarkedSegment.singleSegment (canonicalSubperiodOutwardArmPath b r s p) i ∈
      goodSiteProjectedIrregular b.side r regularity :=
  goodSiteLiftIrregular_mem_projected hr hu hTime hSide
    (isPathLift_canonicalSubperiodOutwardArmPath b r radius regularity clearance anchorCap visitorCap p i s)
    (canonicalSubperiod_pieceIrregular_lift b r radius regularity clearance anchorCap visitorCap hr p i s hBad)

end
end BoseEinstein
