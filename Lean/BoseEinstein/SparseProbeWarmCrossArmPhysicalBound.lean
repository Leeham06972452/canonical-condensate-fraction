import BoseEinstein.SparseProbeWarmSameArmPhysicalBound

/-! The cross-arm Gaussian estimate on actual equal-phase warm slots. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Set MeasureTheory ProbabilityTheory MarkedSegment
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private sparseWarmDirectBinPosition sparseWarmPieceSlot sparseWarmDirectNoise
  from BoseEinstein.SparseProbeWarmSelfContactUnion
open private μ₃ from BoseEinstein.SparseProbeCrossArmBinContact
open private sparseProbe_crossArmEnvelope from BoseEinstein.SparseProbeCrossArmTorusLimit

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

private theorem sparseRootArmIndex_different_phase [Subsingleton s.Active] (root : s.Active)
    {d e : Fin 2} (h : d ≠ e) : (sparseRootArmIndex s root d).2 ≠ (sparseRootArmIndex s root e).2 := by
  intro h'
  exact h ((sparseRootArmIndex s root).injective (Prod.ext (Subsingleton.elim _ _) h'))

private theorem sparseWarmDirectNoise_pair_preserving {d e : Fin 2} (h : d ≠ e) :
    MeasurePreserving (fun β ↦ (sparseWarmDirectNoise β d, sparseWarmDirectNoise β e))
      (Bridge.law.prod Bridge.law) (Bridge.law.prod Bridge.law) := by
  fin_cases d <;> fin_cases e
  · exact (h rfl).elim
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_swap
  · exact (h rfl).elim

private theorem sparseWarmCrossArmBinHit_eq_preimage [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y : Fin 2 → Point) (d e : Fin 2) (hde : d ≠ e)
    (i j : Fin (s.lengths.length + 1)) {m : ℕ} (p : Fin m) (r : ℝ) :
    let a := sparseRootArmIndex s root d
    let c := sparseRootArmIndex s root e
    s.sparseWarmBinHit root z y (d, i) (e, j) p r =
      (fun β ↦ (sparseWarmDirectNoise β d, sparseWarmDirectNoise β e)) ⁻¹'
        sparseProbePhysicalCrossArmHit b.side s.armDuration.val
          (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z a.2)) (y d)
          (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z c.2)) (y e)
          (s.sparseWholePeriodAnchorBinStart a i p) (s.sparseWholePeriodAnchorBinEnd a i p)
          (s.sparseWholePeriodAnchorBinStart c j p) (s.sparseWholePeriodAnchorBinEnd c j p)
          (s.sparseWholePeriodAnchorBin_le a i p) (s.sparseWholePeriodAnchorBin_le c j p) reverseTime r := by
  intro a c
  ext β
  let path (d : Fin 2) (a : s.Arm) := openArmPinnedSamplePath b.side s.armDuration.val
    (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z a.2), y d, sparseWarmDirectNoise β d)
  let f (d : Fin 2) (a : s.Arm) (i : Fin (s.lengths.length + 1)) (q : Time) := path d a
    (sparseProbeBridgeBinTime (s.sparseWholePeriodAnchorBinStart a i p)
      (s.sparseWholePeriodAnchorBinEnd a i p) (s.sparseWholePeriodAnchorBin_le a i p) q) 0
  change (∃ q : Time, torusDistance b.side (f d a i (if a.2 then q else reverseTime q))
      (f e c j (if c.2 then q else reverseTime q)) ≤ r) ↔
    ∃ q : Time, torusDistance b.side (f d a i q) (f e c j (reverseTime q)) ≤ r
  have hOpp := s.sparseRootArmIndex_different_phase root hde
  change a.2 ≠ c.2 at hOpp
  cases ha : a.2 <;> cases hc : c.2
  · exact (hOpp (ha.trans hc.symm)).elim
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨reverseTime q, by rwa [reverseTime_reverse]⟩
    · rintro ⟨q, hq⟩
      exact ⟨reverseTime q, by rwa [reverseTime_reverse]⟩
  · simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact (hOpp (ha.trans hc.symm)).elim

set_option maxHeartbeats 1500000 in
/-- An actual simultaneous cross-arm pair is controlled by the total
depth of its two slots and the uniform volume-vanishing winding loss. -/
theorem exists_sparseWarmCrossArmPhysicalBin_bound {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Subsingleton s.Active] (root : s.Active)
        (z : s.RootRemovedExposed root → Torus b.side) (y : Fin 2 → Point)
        (d e : Fin 2), d ≠ e → localTorusPositionProject b.side (y d) = localTorusPositionProject b.side (y e) →
      ∀ {H : ℝ},
        ‖localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2) - y d‖ +
          ‖localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root e).2) - y e‖ ≤
            H * Real.sqrt (2 * s.armDuration.val) →
      ∀ (i j : Fin (s.lengths.length + 1)),
        (sparseWarmPieceSlot s root (d, i)).1 = (sparseWarmPieceSlot s root (e, j)).1 →
      ∀ {m : ℕ} (p : Fin m), 1 < m * halfPieces k → ∀ {r : ℝ}, 0 ≤ r →
        r / Real.sqrt (2 * s.armDuration.val) + H * (1 / ((m : ℝ) * (halfPieces k : ℝ))) ≤
          R₀ * Real.sqrt (1 / ((m : ℝ) * (halfPieces k : ℝ))) →
        let f := ((sparseWholePeriodPinDepth (i.cast s.pieceCount) : ℝ) +
          (sparseWholePeriodPinDepth (j.cast s.pieceCount) : ℝ)) / (4 * (halfPieces k : ℝ))
        (Bridge.law.prod Bridge.law) (s.sparseWarmBinHit root z y (d, i) (e, j) p r) ≤
          ENNReal.ofReal (C * (Real.sqrt (1 / ((m : ℝ) * (halfPieces k : ℝ))) *
            (Real.sqrt (2 * Real.pi * f))⁻¹) ^ 3) +
          (μ₃.prod μ₃) {ω | b.side.val / 2 <
            Real.sqrt (2 * s.armDuration.val) * (H + sparseProbe_crossArmEnvelope ω)} := by
  obtain ⟨C, hC, hBound⟩ := exists_sparseProbe_physicalCrossArmHit_le hR₀
  refine ⟨C, hC, ?_⟩
  intro b k s _ root z y d e hde hPin H hPins i j hPhase m p hm r hr hSize f
  let a (d : Fin 2) := sparseRootArmIndex s root d
  let u (d : Fin 2) := localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z (a d).2)
  let S (d : Fin 2) (i : Fin (s.lengths.length + 1)) := s.sparseWholePeriodAnchorBinStart (a d) i p
  let T (d : Fin 2) (i : Fin (s.lengths.length + 1)) := s.sparseWholePeriodAnchorBinEnd (a d) i p
  have hWi (d : Fin 2) (i : Fin (s.lengths.length + 1)) :
      (T d i : ℝ) - (S d i : ℝ) = 1 / ((m : ℝ) * (halfPieces k : ℝ)) :=
    s.sparseWholePeriodAnchorBin_width (a d) i p
  have hm' : 1 < (m : ℝ) * (halfPieces k : ℝ) := by exact_mod_cast hm
  have hMul : 0 < (m : ℝ) * (halfPieces k : ℝ) := by linarith only [hm']
  have hD₀ := div_pos (by norm_num : 0 < (1 : ℝ)) hMul
  have hD₁ := (div_lt_one hMul).mpr hm'
  have hOpp := s.sparseRootArmIndex_different_phase root hde
  obtain ⟨hPos, hFloor⟩ := s.sparseWholePeriod_crossArmBin_floor (a d) (a e) hOpp i j hPhase p hm
  change 0 < f at hPos
  let K := ENNReal.ofReal (C * (Real.sqrt (1 / ((m : ℝ) * (halfPieces k : ℝ))) *
    (Real.sqrt (2 * Real.pi * f))⁻¹) ^ 3) +
    (μ₃.prod μ₃) {ω | b.side.val / 2 < Real.sqrt (2 * s.armDuration.val) * (H + sparseProbe_crossArmEnvelope ω)}
  have hOne (d e : Fin 2) (hde : d ≠ e) (hp : localTorusPositionProject b.side (y d) =
      localTorusPositionProject b.side (y e)) (hPins : ‖u d - y d‖ + ‖u e - y e‖ ≤
        H * Real.sqrt (2 * s.armDuration.val)) (i j : Fin (s.lengths.length + 1))
      (hF : f ≤ (S d i : ℝ) * (1 - (T d i : ℝ)) / (1 - ((T d i : ℝ) - (S d i : ℝ)))) :
      (Bridge.law.prod Bridge.law) (s.sparseWarmBinHit root z y (d, i) (e, j) p r) ≤ K := by
    rw [s.sparseWarmCrossArmBinHit_eq_preimage root z y d e hde i j p r,
      (sparseWarmDirectNoise_pair_preserving hde).measure_preimage]
    · unfold K
      rw [← hWi d i]
      exact hBound b.side s.armDuration.property (u d) (y d) (u e) (y e) hp hPins
        (S d i) (T d i) (S e j) (T e j) (s.sparseWholePeriodAnchorBin_le (a d) i p)
        (s.sparseWholePeriodAnchorBin_le (a e) j p) ((hWi d i) ▸ hD₀)
        ((hWi d i).trans (hWi e j).symm) ((hWi d i) ▸ hD₁) reverseTime hPos hF hr ((hWi d i).symm ▸ hSize)
    · exact (measurableSet_sparseProbePhysicalCrossArmHit b.side s.armDuration.val _ _ _ _ _ _ _ _ _ _ _ r).nullMeasurableSet
  rcases hFloor with hF | hF
  · exact hOne d e hde hPin hPins i j hF
  · rw [s.sparseWarmBinHit_comm root z y (d, i) (e, j) p r]
    exact hOne e d hde.symm hPin.symm (by simpa only [add_comm] using hPins) j i hF

end
end BoseEinstein.OpenArmWholePeriodStitch
