import BoseEinstein.SparseProbeWarmCanonicalInitialBathBudget
import BoseEinstein.SparseProbeHardSphereQuarterBathCaps
import BoseEinstein.SparseProbeWarmUnitAnchorCover

/-! Physical hard-sphere initial bath contact control at the quarter field. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

open private torusDistance_le_of_coordinateDist_le from BoseEinstein.SparseProbeGeometry

noncomputable section

set_option maxHeartbeats 3400000 in
/-- On either initial physical prefix and at each relative anchor
cell, the fixed-offset hard-sphere loss vanishes with the buffer duration. -/
theorem exists_sparseProbe_warmHardSphereInitialBathBudget {Mμ β₀ : ℝ} (hMμ : 0 ≤ Mμ)
    (hβ₀ : 0 < β₀) (hβ₀₁ : β₀ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {I : Type*} [Fintype I] (full : Box) (a : SideLength) (T : Temperature) (k : ℕ)
    {n j₀ : ℕ} (hj₀ : j₀ + 1 ≤ full.particles) (S : Finset (Child n)) {ε μs A H R rStay rClear : ℝ},
    0 ≤ ε → μs ≤ Mμ → 0 ≤ A → β₀ ≤ T.val⁻¹ → 2 * β₀ ≤ full.side.val ^ 2 →
    0 < interactionPartitionFunction full (.hardSphere a) T →
    0 < interactionPartitionFunction (full.withParticles j₀) (.hardSphere a) T →
    0 < interactionPartitionFunction (full.withParticles (j₀ + 1)) (.hardSphere a) T →
    1 ≤ H → 0 < rStay → 0 < rClear → rStay + R ≤ 1 →
    let τ := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    8 * H ≤ τ →
    let b := full.withParticles (j₀ + 1)
    let v := Interaction.hardSphere a
    let w := sparseProbeQuarterField full.side S ε
    let q := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μs ⟨j₀ + 1, by omega⟩)
    ∀ (origin : I → Point) (x : I → Torus b.side) (roots : I → CanonicalLoopSample b → Finset (Fin b.particles))
      (M : ℕ) (c : SparseProbeAnchorOffset H) (d : Fin 2) (cutoff : Time),
    0 < (cutoff : ℝ) →
    let t := (T.val⁻¹ / 2) * (cutoff : ℝ)
    t ≤ β₀ / 4 →
    SparseProbeQuarterWideDensityCaps full a T S ε μs (6 * H)
      (fun i ↦ localTorusPositionProject b.side (origin i)) A →
    (∀ i l, dist (localTorusPositionProject b.side (origin i) l) (x i l) ≤ 3 * H / 2) →
    (∀ i old r, r ∈ roots i old → halfPieces k < rootedCycleLength old.1 r) →
    (∀ i old r, r ∈ roots i old → ∀ l, dist (localTorusPositionProject b.side (origin i) l)
        (old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r) l) ≤ 3 * H / 2) →
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    let branch := !(decide (d = 1))
    let active (old : CanonicalLoopSample b) (i : I) := sparseProbeRetainedAnchorCell (roots i old)
      (fun _ ↦ old.2.1.1) (fun e ↦ sparseProbeWarmAnchorLabel b k e old)
      (fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c)
      {p | torusDistance b.side p.1 p.2 ≤ R + rStay + rClear} M d i
    q * (∫⁻ old, ∫⁻ β, ∑ i, ∑ r ∈ active old i, sparseProbeInitialRetainedBathCost b.side R
      (sparseProbeWarmCanonicalPrefixPath b T k r d cutoff (old, x i, β))
      (fun h : Fin b.particles ↦ sparseProbeBathBin b T branch 0 cutoff h old)
      (fun h ↦ sparseProbeWarmCanonicalPrefixEligible b T k r d h old) ∂Bridge.law ∂μ) ≤
      (Fintype.card I : ℝ≥0∞) * (M : ℝ≥0∞) *
        (ENNReal.ofReal (C * (Real.sqrt (2 * t) / rStay) ^ 3) +
          (ENNReal.ofReal (1 + 2 * A) * ENNReal.ofReal (4 * Real.pi * 4 ^ 3)) *
            (ENNReal.ofReal (Real.sqrt t / (rClear / 2)) * K)) := by
  obtain ⟨K₁, hK₁, hBath⟩ := exists_sparseProbeHardSphereQuarterBath_le_uniform_of_wideDensityCaps hβ₀ hMμ
  obtain ⟨C, hC, K₂, hK₂, hInit⟩ := exists_sparseProbe_warmCanonicalInitialBathBudget
  refine ⟨C, hC, K₁ * K₂, ENNReal.mul_ne_top hK₁ hK₂, ?_⟩
  intro I _ full a T k n j₀ hj₀ S ε μs A H R rStay rClear hε hμs hA hβ hSide hZ hZA hZB hH hrStay hrClear hStay
    τ hSpeed b v w q origin x roots M c d cutoff hCutoff t ht hWide hx hLong hGuard μ branch active
  let A' := (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal (1 + 2 * A)
  let qPrev := ENNReal.ofReal (staticFieldSectorWeight full v T w (-1) μs ⟨j₀, by omega⟩)
  let center (i : I) := localTorusPositionProject b.side (sparseProbeAnchorOffsetCenter H (origin i) c)
  let cells (i : I) := sparseProbeRelativeAnchorCell b.side H (origin i) c
  have hTime : sparseProbeBathBinDuration T 0 cutoff = t := by
    change (T.val⁻¹ / 2) * (1 - 0) * (cutoff : ℝ) = _
    ring
  have ht₁ : t ≤ 1 := by linarith only [ht, hβ₀₁]
  obtain ⟨δ, _, _, hD, hDom, hCap⟩ := hBath full a T hj₀ S hε hμs hA hβ hSide hZ hZA hZB
    (fun i ↦ localTorusPositionProject b.side (origin i)) hWide branch 0 cutoff (by norm_num) hCutoff (hTime.trans_le ht)
  let D := sparseProbeSmoothedBathDensity b v T w δ q qPrev
  have : SFinite ((volume : Measure (Torus b.side)).withDensity D) := Measure.withDensity.instSFinite
  have hCenter (i : I) : torusDistance b.side (localTorusPositionProject b.side (origin i)) (center i) ≤ 6 * H := by
    have h := sparseProbeAnchorOffset_referenceMean_near b.side hH (origin i) c (x i) (hx i) 0 true
    have hEq : Bridge.mean (sparseProbeAnchorOffsetCenter H (origin i) c) (sparseProbeCoarseLift b.side (origin i) (x i)) 0 =
        sparseProbeAnchorOffsetCenter H (origin i) c := by
      ext l
      change (1 - 0) * _ + 0 * _ = _
      ring
    simpa only [ite_true, center, hEq] using h
  let G := Real.sqrt (τ / 2)
  have hτ : 0 < τ := by linarith only [hSpeed, hH]
  have hNorm : G * Real.sqrt (2 * τ) = τ := by
    unfold G
    rw [← Real.sqrt_mul (by positivity), show τ / 2 * (2 * τ) = τ ^ 2 by ring, Real.sqrt_sq hτ.le]
  have hLong' (old : CanonicalLoopSample b) (i : I) (r : Fin b.particles) (hr : r ∈ active old i) :=
    hLong i old r ((mem_sparseProbeGoodRoots.mp (Finset.mem_filter.mp hr).1).1)
  have hPins (old : CanonicalLoopSample b) (i : I) (r : Fin b.particles) (hr : r ∈ active old i) :
      torusDistance b.side (old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r)) (x i) ≤ G * Real.sqrt (2 * τ) := by
    let y := old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r)
    have hRoot := (mem_sparseProbeGoodRoots.mp (Finset.mem_filter.mp hr).1).1
    have hCoord (l : Fin 3) : dist (y l) (x i l) ≤ 3 * H := by
      refine (dist_triangle (y l) (localTorusPositionProject b.side (origin i) l) (x i l)).trans ?_
      rw [dist_comm (y l)]
      linarith only [hGuard i old r hRoot l, hx i l]
    have hDist := torusDistance_le_of_coordinateDist_le b.side y (x i) (by positivity : 0 ≤ 3 * H) hCoord
    have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    rw [hNorm]
    refine hDist.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 3 * H by positivity), hH, hSpeed]
  have hNear (old : CanonicalLoopSample b) (i : I) (r : Fin b.particles) (hr : r ∈ active old i) :
      torusDistance b.side (center i) (old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r)) + rStay + R ≤ 3 := by
    let y := old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r)
    have hCell : y ∈ sparseProbeRelativeAnchorCell b.side H (origin i) c := (Finset.mem_filter.mp hr).2
    have hUnit := sparseProbeCoarseLift_dist_anchorOffsetCenter_le b.side H (origin i) c hCell
    have hCoord (l : Fin 3) : dist (center i l) (y l) ≤ 1 / 2 := by
      have hPos := congrFun (sparseProbeCoarseLift_project b.side (origin i) y).symm l
      rw [hPos]
      refine (circleDist_project_le b.side _ _).trans ?_
      rw [abs_sub_comm]
      exact hUnit l
    have hDist := torusDistance_le_of_coordinateDist_le b.side (center i) y (by norm_num : 0 ≤ (1 : ℝ) / 2) hCoord
    have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    linarith only [hDist, hs, hStay]
  have h := hInit b T k v w q d cutoff (Real.sqrt_nonneg _) hrStay hrClear (by norm_num : (0 : ℝ) ≤ 3)
    ht₁ (le_of_eq hNorm) cells center x M roots hLong' hPins hNear hD A' K₁
    (hCap center hCenter) hDom
  have hw : Measurable w := sparseProbeQuarterField_measurable full.side S ε
  have hAbs (x : Torus b.side) : |w x| ≤ ε / (torusMeshWidth full.side n) ^ 2 := by
    rw [abs_of_nonneg (sparseProbeQuarterField_nonneg full.side S hε x)]
    exact sparseProbeQuarterField_le full.side S hε x
  have hq : q ≤ 1 := ENNReal.ofReal_le_one.mpr (staticFieldSectorWeight_pos_le_one full v T hw hAbs (-1) μs
    ⟨j₀ + 1, by omega⟩ hZ hZB).2
  have : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZB
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_staticFieldTiltedLaw _
    (measurable_canonicalStaticFieldOccupation b T hw) (abs_canonicalStaticFieldOccupation_le b T hAbs) _
  dsimp only at h
  change _ ≤ _
  refine h.trans ?_
  rw [measure_univ, mul_one, hTime]
  have hEscape : ENNReal.ofReal (C * (Real.sqrt (2 * (T.val⁻¹ / 2) * (cutoff : ℝ)) / rStay) ^ 3) =
      ENNReal.ofReal (C * (Real.sqrt (2 * t) / rStay) ^ 3) := by unfold t; rw [mul_assoc]
  rw [hEscape]
  refine (add_le_add (mul_le_mul' hq le_rfl) le_rfl).trans_eq ?_
  unfold A'
  rw [one_mul, mul_add, show (1 : ℝ) + 3 = 4 by norm_num]
  ac_rfl

end
end BoseEinstein
