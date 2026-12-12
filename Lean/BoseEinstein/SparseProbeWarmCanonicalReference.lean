import BoseEinstein.SparseProbeWarmCanonicalBathClock
import BoseEinstein.SparseProbeWarmDriftScaling
import BoseEinstein.SparseProbeWarmBathClockDilute
import BoseEinstein.SparseProbeWarmUnitAnchorCover

/-! One deterministic Gaussian reference for each fixed coarse root
offset, relative anchor cell, and chronological bath bin. -/

namespace BoseEinstein

open MeasureTheory MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking
open scoped ENNReal NNReal Classical

open private SparseWarmPiece sparseWarmPieceSlot from BoseEinstein.SparseProbeWarmSelfContactUnion
open private sparseRootArmIndex from BoseEinstein.SparseProbeWholePeriodDirect

noncomputable section

structure SparseProbeWarmBinReference where
  center : Point
  startVariance : ℝ≥0
  incrementVariance : ℝ≥0
  bridgeScale : ℝ
  reverse : Bool

/-- Reference data depends on the root point and the cell center, with
the old anchor itself absent from the definition. -/
def sparseProbeWarmCanonicalBinReference (L : SideLength) {k m : ℕ} (τ : ℝ)
    (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) {H : ℝ} (origin : Point)
    (cell : SparseProbeAnchorOffset H) (x : Torus L) : SparseProbeWarmBinReference :=
  let s₀ := sparseProbeWarmCanonicalBathBinStart p j
  let s₁ := sparseProbeWarmCanonicalBathBinEnd p j
  let readAnchor := decide ((s₁ : ℝ) ≤ 1 / 2)
  let t₀ := if readAnchor then s₀ else reverseTime s₁
  let t₁ := if readAnchor then s₁ else reverseTime s₀
  let rev := decide (decide (p.1 = 0) = !(sparseProbeWarmCanonicalBathBranch p))
  let σ := Real.sqrt (2 * τ)
  let δ := (t₁ : ℝ) - (t₀ : ℝ)
  let c := sparseProbeAnchorOffsetCenter H origin cell
  let v := sparseProbeCoarseLift L origin x
  ⟨if readAnchor then Bridge.mean c v t₀ else Bridge.mean v c t₀,
    (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal ((t₀ : ℝ) * (1 - (t₁ : ℝ)) / (1 - δ)),
    (NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (δ * (1 - δ)), σ * Real.sqrt δ,
    if readAnchor then rev else !rev⟩

def SparseProbeWarmBinReference.law (L : SideLength) (q : SparseProbeWarmBinReference) : Measure (ConfigurationPath 1 L) :=
  (sparseProbeReferenceBinRecord q.center q.startVariance q.incrementVariance q.bridgeScale).map
    (fun f ↦ sparseProbeOrientBin L q.reverse (sparseProbeReadBinRecord L f))

/-- The reference means in every reading lie in one fixed multiple of
the coarse cube. -/
theorem sparseProbeWarmCanonicalBinReference_near (L : SideLength) {k m : ℕ} (τ : ℝ)
    (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) {H : ℝ} (hH : 1 ≤ H) (origin : Point)
    (cell : SparseProbeAnchorOffset H) (x : Torus L)
    (hx : ∀ l, dist (localTorusPositionProject L origin l) (x l) ≤ 3 * H / 2) :
    torusDistance L (localTorusPositionProject L origin)
      (localTorusPositionProject L (sparseProbeWarmCanonicalBinReference L τ p j origin cell x).center) ≤ 6 * H :=
  sparseProbeAnchorOffset_referenceMean_near L hH origin cell x hx _ _

/-- The two fluctuation parameters of the common reference are
microscopic, independently of the starting point and reading direction. -/
theorem sparseProbeWarmCanonicalBinReference_microscopic (L : SideLength) (T : Temperature) {k : ℕ}
    {u H : ℝ} (hu : 0 < u) (hSmall : 4 * u ^ 2 ≤ T.val⁻¹ / 2)
    (p : SparseProbeWarmCanonicalPiece k) (j : Fin (sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)))
    (origin : Point) (cell : SparseProbeAnchorOffset H) (x : Torus L) :
    let τ := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    let ref := sparseProbeWarmCanonicalBinReference L τ p j origin cell x
    Real.sqrt (4 * (ref.incrementVariance : ℝ)) ≤ 3 * u ∧ |ref.bridgeScale| ≤ 3 * u := by
  intro τ ref
  let m := sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)
  let n := (halfPieces k : ℝ)
  let s₀ := sparseProbeWarmCanonicalBathBinStart p j
  let s₁ := sparseProbeWarmCanonicalBathBinEnd p j
  let readAnchor := decide ((s₁ : ℝ) ≤ 1 / 2)
  let t₀ := if readAnchor then s₀ else reverseTime s₁
  let t₁ := if readAnchor then s₁ else reverseTime s₀
  let δ := (t₁ : ℝ) - (t₀ : ℝ)
  let σ := Real.sqrt (2 * τ)
  have hδ : δ = 1 / ((m : ℝ) * n) := by
    have hWidth := sparseProbeWarmCanonicalBathBin_width p j
    change (s₁ : ℝ) - (s₀ : ℝ) = _ at hWidth
    by_cases h : (s₁ : ℝ) ≤ 1 / 2
    · simpa only [δ, t₀, t₁, readAnchor, decide_eq_true_eq, h, ite_true] using hWidth
    · have hFlip : (reverseTime s₀ : ℝ) - (reverseTime s₁ : ℝ) = (s₁ : ℝ) - (s₀ : ℝ) := by
        change (1 - (s₀ : ℝ)) - (1 - (s₁ : ℝ)) = _
        ring
      simpa only [δ, t₀, t₁, readAnchor, decide_eq_true_eq, h, ite_false, hFlip] using hWidth
  have h₀ : 0 ≤ δ := by rw [hδ]; positivity
  have hN : 0 < n := by unfold n halfPieces; positivity
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have h₁ : δ ≤ 1 := by
    have hTm : 4 ≤ m := (sparseProbeWarmBathEvenMesh_bounds hu hSmall).1
    have hM' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hN' : (1 : ℝ) ≤ n := by unfold n halfPieces; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) k]
    rw [hδ]
    exact (div_le_one (mul_pos hm hN)).mpr (by simpa only [one_mul] using mul_le_mul hM' hN' (by norm_num) hm.le)
  have hT : τ * δ ≤ u ^ 2 := by
    rw [hδ]
    have hEq : τ * (1 / ((m : ℝ) * n)) = (T.val⁻¹ / 2) / (m : ℝ) := by
      unfold τ n
      field_simp [show (halfPieces k : ℝ) ≠ 0 from hN.ne']
    rw [hEq]
    have hLower := (sparseProbeWarmBathEvenMesh_bounds hu hSmall).2.1
    exact (div_le_iff₀ hm).mpr (by
      have h := (div_le_iff₀ (sq_pos_of_pos hu)).mp hLower
      linarith only [h])
  have hτ : 0 ≤ τ := mul_nonneg hN.le (div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num))
  have hσ : σ ^ 2 = 2 * τ := Real.sq_sqrt (by positivity)
  have hD : (ref.incrementVariance : ℝ) = σ ^ 2 * (δ * (1 - δ)) := by
    change (((NNReal.mk (σ ^ 2) (sq_nonneg _)) * Real.toNNReal (δ * (1 - δ)) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg h₀ (sub_nonneg.mpr h₁))]
    rfl
  have hBig : (ref.incrementVariance : ℝ) ≤ 2 * u ^ 2 := by
    rw [hD, hσ]
    have hPart := mul_le_mul_of_nonneg_left (show 1 - δ ≤ 1 by linarith only [h₀]) h₀
    have hPart' := mul_le_mul_of_nonneg_left hPart (by positivity : 0 ≤ 2 * τ)
    nlinarith only [hPart', hT]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (show 0 ≤ 3 * u by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hBig, sq_nonneg u])
  · change |Real.sqrt (2 * τ) * Real.sqrt δ| ≤ _
    rw [abs_of_nonneg (by positivity), ← Real.sqrt_mul (by positivity : 0 ≤ 2 * τ),
      ← Real.sqrt_sq (show 0 ≤ 3 * u by positivity)]
    exact Real.sqrt_le_sqrt (by nlinarith only [hT, sq_nonneg u])

set_option maxHeartbeats 2400000 in
/-- Every retained old root in the relative cell has its actual bulk
proposal dominated by the same deterministic reference law. -/
theorem exists_sparseProbeWarmCanonicalBinPath_le_reference {buffer : ℝ} (hBuffer : 0 < buffer) :
    ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ (b : Box) (T : Temperature) (k : ℕ) {u H : ℝ},
    0 < u → u ≤ 1 → 8 * u ^ 2 ≤ T.val⁻¹ / 2 → 1 ≤ H →
    6 * H < b.side.val →
    let τ := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    8 * H ≤ τ →
    ∀ (old : CanonicalLoopSample b) (r : Fin b.particles),
    halfPieces k < rootedCycleLength old.1 r →
    let m := sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)
    ∀ (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) (origin : Point) (cell : SparseProbeAnchorOffset H) (x : Torus b.side),
    buffer < τ * (sparseProbeWarmCanonicalBathBinStart p j : ℝ) →
    (∀ l, dist (localTorusPositionProject b.side origin l) (x l) ≤ 3 * H / 2) →
    let anchor := old.2.1.1 (sparseProbeWarmAnchorLabel b k p.1 old r)
    (∀ l, dist (localTorusPositionProject b.side origin l) (anchor l) ≤ 3 * H / 2) →
    anchor ∈ sparseProbeRelativeAnchorCell b.side H origin cell →
    Bridge.law.map (fun β ↦ sparseProbeWarmCanonicalBinPath b T k r p j (old, x, β)) ≤
      P • (sparseProbeWarmCanonicalBinReference b.side τ p j origin cell x).law b.side := by
  obtain ⟨P, hP, hRef⟩ := exists_sparseWholePeriodDirectBathBin_le_uniformReference_of_binDrift
    (W := 1) (M := 1 / 2) (by norm_num) (by norm_num) hBuffer
  refine ⟨P, hP, ?_⟩
  intro b T k u H hu hu₁ hMesh hH hL τ hSpeed old r hLong m p j origin cell x hDelay hx anchor ha hCell
  let s := sparseWholePeriodStitch b T k old.1 r hLong
  let root := sparseWholePeriodActiveRoot b T k old.1 r hLong
  let q : SparseWarmPiece s := (p.1, p.2.cast s.pieceCount.symm)
  let z := (s.splitRootExposed root (s.vertexRecords old.2.1).2).2
  let a := sparseRootArmIndex s root q.1
  let phase := (sparseWarmPieceSlot s root q).1
  let j' := if phase then j.rev else j
  let x₀ := s.sparseWholePeriodAnchorBinStart a q.2 j'
  let x₁ := s.sparseWholePeriodAnchorBinEnd a q.2 j'
  let y := sparseProbeCoarseLift b.side origin anchor
  let v := sparseProbeCoarseLift b.side origin x
  have hA : a.2 = decide (p.1 = 0) := by rcases p with ⟨d, i⟩; fin_cases d <;> rfl
  have hPhase : phase = !(sparseProbeWarmCanonicalBathBranch p) := by
    have h := congrArg Bool.not (s.sparseWholePeriod_warmCanonicalBathBranch_eq root p)
    simpa only [Bool.not_not] using h
  have hStart : x₀ = sparseProbeWarmCanonicalBathBinStart p j :=
    s.sparseWholePeriod_warmCanonicalBathBinStart_eq root p j
  have hEnd : x₁ = sparseProbeWarmCanonicalBathBinEnd p j :=
    s.sparseWholePeriod_warmCanonicalBathBinEnd_eq root p j
  have hτ : s.armDuration.val = τ := s.armDuration_val
  have hLen : 1 / 2 ≤ s.armDuration.val := by
    rw [hτ]
    linarith only [hSpeed, hH]
  have hAnchor : s.sparseWholePeriodAnchor root z a.2 = anchor := by
    rw [hA]
    exact sparseWholePeriodAnchor_eq_warmAnchorLabel b T k old r hLong p.1
  have hy : localTorusPositionProject b.side y = s.sparseWholePeriodAnchor root z a.2 := by
    rw [hAnchor]
    exact sparseProbeCoarseLift_project b.side origin anchor
  have hv : localTorusPositionProject b.side v = x := sparseProbeCoarseLift_project b.side origin x
  have hSmall := sparseProbeCoarseLift_pair_sub_abs_lt_halfSide b.side origin hL anchor x ha hx
  have hNear := sparseProbeCoarseLift_dist_anchorOffsetCenter_le b.side H origin cell hCell
  have hOneHalf : (x₁ : ℝ) ≤ 1 / 2 ∨ 1 / 2 ≤ (x₀ : ℝ) :=
    s.sparseWholePeriodAnchorBin_oneHalf a q.2 j' (sparseProbeWarmBathEvenMesh_even _ _)
  have hMesh' : 8 * u ^ 2 ≤ s.halfTime.val := hMesh
  have hMesh₄ : 4 * u ^ 2 ≤ s.halfTime.val := by nlinarith only [hMesh', sq_nonneg u]
  have hMic := s.sparseWholePeriodAnchorBin_reference_microscopic a q.2 hu hMesh₄ j'
  have hWidth : 0 < (x₁ : ℝ) - (x₀ : ℝ) := hMic.2.1
  have hWidth₈ : (x₁ : ℝ) - (x₀ : ℝ) ≤ 1 / 8 := s.sparseWholePeriodAnchorBin_width_le_eighth a q.2 hu hMesh' j'
  have hDelay' : buffer ≤ s.armDuration.val * (x₀ : ℝ) := by rw [hτ, hStart]; exact hDelay.le
  have hTime : s.armDuration.val * ((x₁ : ℝ) - (x₀ : ℝ)) ≤ 1 := hMic.1.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hu₁ hu.le])
  have hvPin (l : Fin 3) : |v l - y l| ≤ s.armDuration.val := by
    rw [hτ]
    have h₁ : |v l - y l| ≤ |v l - origin l| + |y l - origin l| := by
      rw [abs_sub_comm (y l) (origin l)]
      exact abs_sub_le _ _ _
    have hₓ : |v l - origin l| ≤ 3 * H / 2 :=
      (sparseProbeCoarseLift_sub_abs_eq_coordinateDist b.side origin x l).trans_le (hx l)
    have hₐ : |y l - origin l| ≤ 3 * H / 2 :=
      (sparseProbeCoarseLift_sub_abs_eq_coordinateDist b.side origin anchor l).trans_le (ha l)
    have hH : 0 ≤ H := by linarith only [hₓ, abs_nonneg (v l - origin l)]
    linarith only [h₁, hₓ, hₐ, hSpeed, hH]
  have hDrift (l : Fin 3) : ((x₁ : ℝ) - (x₀ : ℝ)) * (v l - y l) ^ 2 ≤ (2 * s.armDuration.val) * 1 :=
    sparseProbe_warmBinDrift_le s.armDuration.property hWidth.le hTime (hvPin l)
  have hBound := hRef s root z x q j y v (sparseProbeAnchorOffsetCenter H origin cell) hy hv hSmall hNear
    hLen hOneHalf hWidth hWidth₈ (fun _ ↦ hDelay') hDrift
  dsimp only at hBound
  change Bridge.law.map (fun _ ↦ _) ≤ _
  simp only [sparseProbeWarmCanonicalBinPath, hLong, dite_true]
  change Bridge.law.map (s.sparseWholePeriodDirectBathBinPath root z
    (fun e ↦ s.sparseWholePeriodCenteredEnd root z e x) q j) ≤ _
  have hLift : (sparseRootArmIndex s root q.1).2 = decide (p.1 = 0) := hA
  have hPhase' : (sparseWarmPieceSlot s root q).1 = !(sparseProbeWarmCanonicalBathBranch p) := hPhase
  change _ ≤ P • (sparseProbeWarmCanonicalBinReference b.side τ p j origin cell x).law b.side
  unfold SparseProbeWarmBinReference.law sparseProbeWarmCanonicalBinReference
  simpa only [← hLift, ← hPhase', ← hStart, ← hEnd, ← hτ, x₀, x₁, j', a, phase, v] using hBound

end
end BoseEinstein
