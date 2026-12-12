import BoseEinstein.SparseProbeWarmBoundedQuarterRelativeSelection

/-! The relative occupancy cap bounds the retained root mean. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

/-- A home coarse cube contributes at most `M` roots for each possible
relative cell on the first physical anchor cut. -/
theorem sparseProbeWarmRelativeCoarseRoots_card_le (b : Box) {m : ℕ}
    (coarse : Finset (Child m)) (k : ℕ) {H R clearance : ℝ} (M : ℕ) (i : coarse)
    (p : CanonicalLoopSample b) (hR : R ≤ torusMeshWidth b.side m) (hH : torusMeshWidth b.side m ≤ H) :
    let origin (i : coarse) := sparseProbeWarmCoarseOrigin b.side i.val
    (sparseProbeWarmRelativeCoarseRoots b coarse origin k H R clearance M i p.1 p.2.1).card ≤
      Fintype.card (SparseProbeAnchorOffset H) * M := by
  intro origin
  let roots := sparseProbeWarmBoundedRelativeOldRoots b coarse origin k H R clearance M p
  let A (c : SparseProbeAnchorOffset H) := roots.filter
    (fun r ↦ sparseProbeWarmOldAnchor b k 0 p r ∈ sparseProbeRelativeAnchorCell b.side H (origin i) c)
  have hA (c : SparseProbeAnchorOffset H) : (A c).card ≤ M :=
    card_sparseProbeGoodRoots_anchorCell_le (sparseProbeWarmNearOldRoots b coarse k R p)
      (fun _ ↦ p.2.1.1) (fun d ↦ sparseProbeWarmAnchorLabel b k d p)
      (fun h : coarse × SparseProbeAnchorOffset H ↦ sparseProbeRelativeAnchorCell b.side H (origin h.1) h.2)
      {q | torusDistance b.side q.1 q.2 ≤ 4 * clearance} M 0 (i, c)
  calc
    _ ≤ (Finset.univ.biUnion A).card := by
      apply Finset.card_le_card
      intro r hr
      have hExact : r ∈ roots.filter
          (fun l ↦ canonicalPhaseZeroPosition b l p ∈ torusMeshCell b.side i.val) := hr
      have hRoot := (Finset.mem_filter.mp hExact).1
      have hGuard := (sparseProbeWarmRelativeCoarseRoots_guard b coarse origin k M i p r hR hr).2 0
      have hNear (l : Fin 3) : dist (localTorusPositionProject b.side (origin i) l)
          (sparseProbeWarmOldAnchor b k 0 p r l) ≤ 3 * H / 2 :=
        (hGuard l).trans (by linarith only [hH])
      obtain ⟨c, hc⟩ := sparseProbeRelativeAnchorCell_cover b.side (origin i) hNear
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hRoot, hc⟩⟩
    _ ≤ ∑ c, (A c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c : SparseProbeAnchorOffset H, M := Finset.sum_le_sum fun c _ ↦ hA c
    _ = _ := by simp [mul_comm]

/-- The upper retained-population constant is `125*M` when the relative
charts use the actual coarse width. -/
theorem lintegral_sparseProbeWarmBoundedQuarter_relativeSupply_le (b : Box) {m : ℕ}
    (coarse : Finset (Child m)) (k : ℕ) {R clearance : ℝ} (M : ℕ)
    (η : Measure (CanonicalLoopSample b)) [IsProbabilityMeasure η]
    (hWidth : 1 ≤ torusMeshWidth b.side m) (hR : R ≤ torusMeshWidth b.side m) :
    let H := torusMeshWidth b.side m
    let origin (i : coarse) := sparseProbeWarmCoarseOrigin b.side i.val
    (∑ i : coarse, ∫⁻ p, (sparseProbeWarmRelativeCoarseRoots b coarse origin k H R clearance M i p.1 p.2.1).card ∂η) ≤
      ENNReal.ofReal ((125 * M) * ((coarse.card : ℝ) * H ^ 3)) := by
  intro H origin
  have hCard := card_sparseProbeAnchorOffset_le hWidth
  have hConst (i : coarse) : (∫⁻ p,
      (sparseProbeWarmRelativeCoarseRoots b coarse origin k H R clearance M i p.1 p.2.1).card ∂η) ≤
      ENNReal.ofReal ((5 * H) ^ 3 * (M : ℝ)) := by
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal ((5 * H) ^ 3 * (M : ℝ)) ∂η := by
        apply lintegral_mono
        intro p
        have hBound := sparseProbeWarmRelativeCoarseRoots_card_le b coarse k (clearance := clearance) M i p hR
          (show H ≤ H from le_rfl)
        refine (show ((sparseProbeWarmRelativeCoarseRoots b coarse origin k H R clearance M i p.1 p.2.1).card : ℝ≥0∞) ≤
            ((Fintype.card (SparseProbeAnchorOffset H) * M : ℕ) : ℝ≥0∞) by
          exact_mod_cast hBound).trans ?_
        rw [← ENNReal.ofReal_natCast, Nat.cast_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCard (Nat.cast_nonneg _))
      _ = _ := by simp
  refine (Finset.sum_le_sum fun i _ ↦ hConst i).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

end
end BoseEinstein
