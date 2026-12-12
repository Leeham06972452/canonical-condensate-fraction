import BoseEinstein.SparseProbeWarmSelfContactUnion

/-! The same-arm Gaussian estimate on a slot of the actual warm proposal. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set MarkedSegment
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect
open private sparseWarmDirectBinPosition sparseWarmPieceSlot sparseWarmDirectNoise SparseWarmPiece
  from BoseEinstein.SparseProbeWarmSelfContactUnion

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

/-- The exact event used in the finite self-contact union. -/
def sparseWarmBinHit [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y : Fin 2 → Point)
    (p p' : SparseWarmPiece s) {m : ℕ} (j : Fin m) (r : ℝ) : Set (Bridge.Noise × Bridge.Noise) :=
  {β | ∃ q : Time, torusDistance b.side
    (sparseWarmDirectBinPosition s root z y β p j q)
    (sparseWarmDirectBinPosition s root z y β p' j q) ≤ r}

theorem sparseWarmBinHit_comm [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y : Fin 2 → Point)
    (p p' : SparseWarmPiece s) {m : ℕ} (j : Fin m) (r : ℝ) :
    s.sparseWarmBinHit root z y p p' j r = s.sparseWarmBinHit root z y p' p j r := by
  ext β
  constructor <;> rintro ⟨q, hq⟩ <;> exact ⟨q, by rwa [BoseEinstein.torusDistance_comm]⟩

private theorem sparseWarmDirectNoise_preserving (d : Fin 2) :
    MeasurePreserving (fun β ↦ sparseWarmDirectNoise β d) (Bridge.law.prod Bridge.law) Bridge.law := by
  fin_cases d
  · exact measurePreserving_fst
  · exact measurePreserving_snd

private theorem sparseWarmSameArmBinHit_eq_preimage [Subsingleton s.Active] (root : s.Active)
    (z : s.RootRemovedExposed root → Torus b.side) (y : Fin 2 → Point) (d : Fin 2)
    (i j : Fin (s.lengths.length + 1)) {m : ℕ} (p : Fin m) (r : ℝ) :
    let a := sparseRootArmIndex s root d
    s.sparseWarmBinHit root z y (d, i) (d, j) p r =
      (fun β ↦ sparseWarmDirectNoise β d) ⁻¹' sparseProbePhysicalSameArmHit b.side s.armDuration.val
        (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z a.2)) (y d)
        (s.sparseWholePeriodAnchorBinStart a i p) (s.sparseWholePeriodAnchorBinEnd a i p)
        (s.sparseWholePeriodAnchorBinStart a j p) (s.sparseWholePeriodAnchorBinEnd a j p)
        (s.sparseWholePeriodAnchorBin_le a i p) (s.sparseWholePeriodAnchorBin_le a j p) r := by
  intro a
  ext β
  let path := openArmPinnedSamplePath b.side s.armDuration.val
    (localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z a.2), y d, sparseWarmDirectNoise β d)
  let f (i : Fin (s.lengths.length + 1)) (q : Time) := path
    (sparseProbeBridgeBinTime (s.sparseWholePeriodAnchorBinStart a i p)
      (s.sparseWholePeriodAnchorBinEnd a i p) (s.sparseWholePeriodAnchorBin_le a i p) q) 0
  change (∃ q : Time, torusDistance b.side (f i (if a.2 then q else reverseTime q))
      (f j (if a.2 then q else reverseTime q)) ≤ r) ↔
    ∃ q : Time, torusDistance b.side (f j q) (f i q) ≤ r
  cases a.2
  · simp only [Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨reverseTime q, by rwa [BoseEinstein.torusDistance_comm]⟩
    · rintro ⟨q, hq⟩
      exact ⟨reverseTime q, by rwa [reverseTime_reverse, BoseEinstein.torusDistance_comm]⟩
  · simp only [ite_true]
    exact exists_congr fun q ↦ by rw [BoseEinstein.torusDistance_comm]

private theorem sparseWarmNormalizedBinWidth_pos {m : ℕ} (p : Fin m) :
    0 < 1 / ((m : ℝ) * (halfPieces k : ℝ)) := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt p.isLt)
  have hk : 0 < (halfPieces k : ℝ) := by unfold halfPieces; positivity
  positivity

set_option maxHeartbeats 1200000 in
/-- Same-arm contact for an actual direct replant and actual equal-phase
slots, with the uniform whole-period gap variance. -/
theorem exists_sparseWarmSameArmPhysicalBin_bound {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) [Subsingleton s.Active] (root : s.Active)
        (z : s.RootRemovedExposed root → Torus b.side) (y : Fin 2 → Point) (d : Fin 2) {H : ℝ},
        ‖y d - localTorusPositionLift b.side (s.sparseWholePeriodAnchor root z (sparseRootArmIndex s root d).2)‖ ≤
          H * Real.sqrt (2 * s.armDuration.val) →
      ∀ (i j : Fin (s.lengths.length + 1)),
        (if (sparseRootArmIndex s root d).2 then i.val < j.val else j.val < i.val) →
        (sparseWarmPieceSlot s root (d, i)).1 = (sparseWarmPieceSlot s root (d, j)).1 →
      ∀ {m : ℕ} (p : Fin m), 4 ≤ m → ∀ {r : ℝ}, 0 ≤ r →
        r / Real.sqrt (2 * s.armDuration.val) ≤ R₀ * Real.sqrt (1 / ((m : ℝ) * (halfPieces k : ℝ))) →
        let g := if (sparseRootArmIndex s root d).2 then (j.val - i.val) / 2 else (i.val - j.val) / 2
        let f := sparseWholePeriodDifferenceHeat k g / (halfPieces k : ℝ)
        (Bridge.law.prod Bridge.law) (s.sparseWarmBinHit root z y (d, i) (d, j) p r) ≤
          ENNReal.ofReal (C * (Real.sqrt (1 / ((m : ℝ) * (halfPieces k : ℝ))) *
            (Real.sqrt (2 * Real.pi * f))⁻¹) ^ 3) +
          (Measure.pi fun _ : Fin 3 ↦ Wiener.law) {ω | b.side.val / 2 <
            Real.sqrt (2 * s.armDuration.val) * (H + 2 * ∑ j : Fin 3, ‖bridge (ω j)‖)} := by
  obtain ⟨C, hC, hBound⟩ := exists_sparseProbe_physicalSameArmHit_le hR₀
  refine ⟨C, hC, ?_⟩
  intro b k s _ root z y d H hPins i j hOrder hPhase m p hm r hr hR g f
  let a := sparseRootArmIndex s root d
  let s₀ := s.sparseWholePeriodAnchorBinStart a i p
  let s₁ := s.sparseWholePeriodAnchorBinEnd a i p
  let t₀ := s.sparseWholePeriodAnchorBinStart a j p
  let t₁ := s.sparseWholePeriodAnchorBinEnd a j p
  have hWi : (s₁ : ℝ) - (s₀ : ℝ) = 1 / ((m : ℝ) * (halfPieces k : ℝ)) :=
    s.sparseWholePeriodAnchorBin_width a i p
  have hWj : (t₁ : ℝ) - (t₀ : ℝ) = 1 / ((m : ℝ) * (halfPieces k : ℝ)) :=
    s.sparseWholePeriodAnchorBin_width a j p
  have hh : 1 ≤ (halfPieces k : ℝ) := by
    simp only [halfPieces, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hm' : 4 ≤ (m : ℝ) := by exact_mod_cast hm
  have hSmall : (s₁ : ℝ) - (s₀ : ℝ) < 1 / 2 := by
    rw [hWi]
    have hMul : 4 ≤ (m : ℝ) * (halfPieces k : ℝ) := by
      simpa only [mul_one] using mul_le_mul hm' hh (by norm_num : 0 ≤ (1 : ℝ)) (by linarith only [hm'])
    exact (div_lt_iff₀ (by linarith only [hMul])).mpr (by linarith only [hMul])
  obtain ⟨g', _, _, hSep, hGap, hF, hScale⟩ := s.sparseWholePeriod_sameArmBin_floor a i j hOrder hPhase p hm
  have hg : g' = g := by
    have h := s.sparseWholePeriodAnchorBin_start_gap a i j p
    change (t₀ : ℝ) - (s₀ : ℝ) = _ at h
    have hE := (div_left_inj' (show (halfPieces k : ℝ) ≠ 0 by positivity)).mp (hGap.symm.trans h)
    cases hA : a.2
    · have hOrder' : j.val ≤ i.val := by
        have h' : if a.2 then i.val < j.val else j.val < i.val := hOrder
        simp only [hA, Bool.false_eq_true, ite_false] at h'
        exact h'.le
      simp only [hA, Bool.false_eq_true, ite_false] at hE
      have hNat : 2 * g' = i.val - j.val := by
        rw [← Nat.cast_sub hOrder', ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul] at hE
        exact_mod_cast hE
      change g' = if a.2 then (j.val - i.val) / 2 else (i.val - j.val) / 2
      simp only [hA, Bool.false_eq_true, ite_false]
      omega
    · have hOrder' : i.val ≤ j.val := by
        have h' : if a.2 then i.val < j.val else j.val < i.val := hOrder
        simp only [hA, ite_true] at h'
        exact h'.le
      simp only [hA, ite_true] at hE
      have hNat : 2 * g' = j.val - i.val := by
        rw [← Nat.cast_sub hOrder', ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul] at hE
        exact_mod_cast hE
      change g' = if a.2 then (j.val - i.val) / 2 else (i.val - j.val) / 2
      simp only [hA, ite_true]
      omega
  rw [hg] at hF hScale
  rw [s.sparseWarmSameArmBinHit_eq_preimage root z y d i j p r,
    (sparseWarmDirectNoise_preserving d).measure_preimage]
  · rw [← hWi]
    exact hBound b.side s.armDuration.property _ _ hPins s₀ s₁ t₀ t₁
      (s.sparseWholePeriodAnchorBin_le a i p) hSep (s.sparseWholePeriodAnchorBin_le a j p)
      (hWi ▸ sparseWarmNormalizedBinWidth_pos (k := k) p) (hWi.trans hWj.symm) hSmall hF hScale hr
      (hWi.symm ▸ hR)
  · exact (measurableSet_sparseProbePhysicalSameArmHit b.side s.armDuration.val _ _ _ _ _ _ _ _ r).nullMeasurableSet

end
end BoseEinstein.OpenArmWholePeriodStitch
