import BoseEinstein.SparseProbeWarmCanonicalPrefixFamily
import BoseEinstein.SparseProbeWarmInitialEscapeMean

/-! Initial-prefix contacts of the actual retained midpoint anchors. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

open private measurableSet_sparseProbeBathEscapes from BoseEinstein.SparseProbeWarmBathPrefixEscape

noncomputable section

set_option maxHeartbeats 2400000 in
/-- At one relative anchor-cell index and one common root offset,
the actual initial-prefix mean is bounded by the uniform new escape
probability and the localized old large-movement mean. -/
theorem exists_sparseProbe_warmCanonicalInitialBathBudget :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {I : Type*} [Fintype I] (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
      (w : Torus b.side → ℝ) (q : ℝ≥0∞) (d : Fin 2) (cutoff : Time) {H R rStay rClear rVisit : ℝ},
      0 ≤ H → 0 < rStay → 0 < rClear → 0 ≤ rVisit → (T.val⁻¹ / 2) * (cutoff : ℝ) ≤ 1 →
    let l := (halfPieces k : ℝ) * (T.val⁻¹ / 2)
    H * Real.sqrt (2 * l) ≤ l →
    ∀ (cells : I → Set (Torus b.side)) (center x : I → Torus b.side) (M : ℕ)
      (roots : I → CanonicalLoopSample b → Finset (Fin b.particles)),
    let anchor (old : CanonicalLoopSample b) (j : Fin b.particles) := old.2.1.1 (sparseProbeWarmAnchorLabel b k d old j)
    let active (old : CanonicalLoopSample b) (i : I) := sparseProbeRetainedAnchorCell (roots i old)
      (fun _ ↦ old.2.1.1) (fun e ↦ sparseProbeWarmAnchorLabel b k e old) cells
      {p | torusDistance b.side p.1 p.2 ≤ R + rStay + rClear} M d i
    (∀ old i j, j ∈ active old i → halfPieces k < rootedCycleLength old.1 j) →
    (∀ old i j, j ∈ active old i → torusDistance b.side (anchor old j) (x i) ≤ H * Real.sqrt (2 * l)) →
    (∀ old i j, j ∈ active old i → torusDistance b.side (center i) (anchor old j) + rStay + R ≤ rVisit) →
    ∀ {D : Torus b.side → ℝ≥0∞}, Measurable D →
      ∀ [SFinite ((volume : Measure (Torus b.side)).withDensity D)] (A B : ℝ≥0∞),
    (∀ z, ∑ i, D (z + center i) ≤ A) →
    let branch := !(decide (d = 1))
    let t := sparseProbeBathBinDuration T 0 cutoff
    sparseProbeBathIntensity b v T w q branch 0 cutoff ≤ B •
      (sparseProbeFreeBathLaw b.side t D false + sparseProbeFreeBathLaw b.side t D true) →
    let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
    let E := ENNReal.ofReal (C * (Real.sqrt (2 * (T.val⁻¹ / 2) * (cutoff : ℝ)) / rStay) ^ 3)
    q * (∫⁻ old, ∫⁻ β, ∑ i, ∑ j ∈ active old i, sparseProbeInitialRetainedBathCost b.side R
      (sparseProbeWarmCanonicalPrefixPath b T k j d cutoff (old, x i, β))
      (fun h : Fin b.particles ↦ sparseProbeBathBin b T branch 0 cutoff h old)
      (fun h ↦ sparseProbeWarmCanonicalPrefixEligible b T k j d h old) ∂Bridge.law ∂μ) ≤
    q * (((Fintype.card I : ℝ≥0∞) * ((M : ℝ≥0∞) * E)) * μ univ) +
      (M : ℝ≥0∞) * (B * ((A * ENNReal.ofReal (4 * Real.pi * (1 + rVisit) ^ 3)) *
        (ENNReal.ofReal (Real.sqrt t / (rClear / 2)) * K))) := by
  obtain ⟨C, hC, hEscape⟩ := exists_sparseWholePeriodDirectBathPrefix_escape_le_of_pinSpeed
  obtain ⟨K, hK, hMean⟩ := exists_sparseProbe_initialRetainedBathMean_le_of_ae_gap
  refine ⟨C, hC, K, hK, ?_⟩
  intro I _ b T k v w q d cutoff H R rStay rClear rVisit hH hrStay hrClear hrVisit hTime
    l hSpeed cells center x M roots anchor active hLong hPin hNear D hD _ A B hCap branch t hDom μ E
  let sect (i : I) : Fin b.particles ↪ I × Fin b.particles := ⟨fun j ↦ (i, j), fun _ _ h ↦ congrArg Prod.snd h⟩
  let a (old : CanonicalLoopSample b) (i : I) := (active old i).map (sect i)
  let P (old : CanonicalLoopSample b) (j : I × Fin b.particles) (β : Bridge.Noise) :=
    sparseProbeWarmCanonicalPrefixPath b T k j.2 d cutoff (old, x j.1, β)
  let U (old : CanonicalLoopSample b) (j : I × Fin b.particles) := anchor old j.2
  let eligible (old : CanonicalLoopSample b) (j : I × Fin b.particles) (h : Fin b.particles) :=
    sparseProbeWarmCanonicalPrefixEligible b T k j.2 d h old
  have hCount (old : CanonicalLoopSample b) (i : I) : (a old i).card ≤ M := by
    unfold a
    rw [Finset.card_map]
    exact card_sparseProbeGoodRoots_anchorCell_le (roots i old) (fun _ ↦ old.2.1.1)
      (fun e ↦ sparseProbeWarmAnchorLabel b k e old) cells _ M d i
  have ht : t = (T.val⁻¹ / 2) * (cutoff : ℝ) := by
    change (T.val⁻¹ / 2) * (1 - 0) * (cutoff : ℝ) = _
    ring
  have ht₀ : 0 ≤ t := by
    rw [ht]
    exact mul_nonneg (div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num)) cutoff.property.1
  have ht₁ : t ≤ 1 := ht ▸ hTime
  have hCell (old : CanonicalLoopSample b) (i : I) (j : I × Fin b.particles) (hj : j ∈ a old i) :
      torusDistance b.side (center i) (U old j) + rStay + R ≤ rVisit := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hj
    exact hNear old i r hr
  have hGap : ∀ᵐ old ∂μ, ∀ i j, j ∈ a old i → ∀ h, eligible old j h →
      R + rStay + rClear < torusDistance b.side (U old j) (sparseProbeBathBin b T branch 0 cutoff h old 0 0) := by
    filter_upwards [sparseProbeWarmCanonicalBath_midpoint_ae b v T w branch] with old hMid
    intro i j hj h hh
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hj
    have hL := hLong old i r hr
    have hExterior : (decide (d = 1), h) ∈ (sparseWholePeriodStitch b T k old.1 r hL).Exterior := by
      change sparseProbeWarmCanonicalPrefixEligible b T k r d h old at hh
      simpa only [sparseProbeWarmCanonicalPrefixEligible, hL, dite_true] using hh
    have hRootPass := (Finset.mem_filter.mp hr).1
    exact sparseWholePeriod_anchorBath_start_gap b T k old r hL d cutoff (R + rStay + rClear)
      cells M (roots i old) hRootPass hMid h hExterior
  have hBudget := hMean Bridge.law b v T w q branch 0 cutoff hrClear hrVisit ht₀ ht₁ center a U M hCount
    P eligible hCell hGap hD A B hCap hDom
  let escape (old : CanonicalLoopSample b) (j : I × Fin b.particles) (β : Bridge.Noise) :=
    if ∃ s : Time, rStay < torusDistance b.side (U old j) (P old j β s 0) then (1 : ℝ≥0∞) else 0
  have hMeas (old : CanonicalLoopSample b) (j : I × Fin b.particles) : Measurable (escape old j) := by
    let S := {γ : ConfigurationPath 1 b.side | ∃ s : Time, rStay < torusDistance b.side (U old j) (γ s 0)}
    have hS : MeasurableSet S := measurableSet_sparseProbeBathEscapes b.side (U old j) rStay
    have hP : Measurable (P old j) := (measurable_sparseProbeWarmCanonicalPrefixPath b T k j.2 d cutoff).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hEq : escape old j = (P old j ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext β
      let hit := ∃ s : Time, rStay < torusDistance b.side (U old j) (P old j β s 0)
      by_cases hβ : β ∈ P old j ⁻¹' S
      · have hHit : hit := hβ
        change (if hit then 1 else 0 : ℝ≥0∞) = _
        rw [indicator_of_mem hβ, ite_eq_left hHit]
      · have hHit : ¬hit := hβ
        change (if hit then 1 else 0 : ℝ≥0∞) = _
        rw [indicator_of_notMem hβ, ite_eq_right hHit]
    rw [hEq]
    exact measurable_const.indicator (hP hS)
  have hEsc (old : CanonicalLoopSample b) (i : I) (j : I × Fin b.particles) (hj : j ∈ a old i) :
      (∫⁻ β, escape old j β ∂Bridge.law) ≤ E := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hj
    have hL := hLong old i r hr
    let s := sparseWholePeriodStitch b T k old.1 r hL
    let root := sparseWholePeriodActiveRoot b T k old.1 r hL
    let z := (s.splitRootExposed root (s.vertexRecords old.2.1).2).2
    have hl : s.armDuration.val = l := s.armDuration_val
    have hAnchor : s.sparseWholePeriodAnchor root z (d = 0) = anchor old r :=
      sparseWholePeriodAnchor_eq_warmAnchorLabel b T k old r hL d
    have hP := hEscape s root z d (x i) cutoff hrStay hH (hl ▸ hSpeed) hTime (by rw [hl, hAnchor]; exact hPin old i r hr)
    have hHalf : s.halfTime.val = T.val⁻¹ / 2 := rfl
    rw [hAnchor, hHalf] at hP
    change (∫⁻ β, (if ∃ v : Time, rStay < torusDistance b.side (anchor old r)
      (sparseProbeWarmCanonicalPrefixPath b T k r d cutoff (old, x i, β) v 0) then 1 else 0 : ℝ≥0∞)
      ∂Bridge.law) ≤ E
    simp only [sparseProbeWarmCanonicalPrefixPath, hL, dite_true]
    exact hP
  have hNew := sparseProbe_initialEscapeMean_le μ Bridge.law a M hCount q E escape hMeas (ae_of_all _ hEsc)
  refine le_trans ?_ (add_le_add hNew le_rfl)
  have hSum (old : CanonicalLoopSample b) (β : Bridge.Noise) (i : I) :
      (∑ j ∈ a old i, sparseProbeInitialRetainedBathCost b.side R (P old j β)
        (fun h : Fin b.particles ↦ sparseProbeBathBin b T branch 0 cutoff h old) (eligible old j)) =
      ∑ j ∈ active old i, sparseProbeInitialRetainedBathCost b.side R
        (sparseProbeWarmCanonicalPrefixPath b T k j d cutoff (old, x i, β))
        (fun h : Fin b.particles ↦ sparseProbeBathBin b T branch 0 cutoff h old)
        (fun h ↦ sparseProbeWarmCanonicalPrefixEligible b T k j d h old) := by
    unfold a
    rw [Finset.sum_map]
    rfl
  simpa only [hSum, escape] using hBudget

end
end BoseEinstein
