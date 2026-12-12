import BoseEinstein.SparseProbeWarmBathChargeSum

/-! Split the exact canonical charge average by side, bin, and relative
anchor cell at a fixed common root offset. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal Classical

noncomputable section

theorem measurable_sparseProbeWarmAnchorPoint (b : Box) (k : ℕ) (d : Fin 2) (r : Fin b.particles) :
    Measurable (fun old : CanonicalLoopSample b ↦ old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r)) := by
  apply measurable_from_prod_countable_right
  intro σ
  let α := wholePeriodCenteredStart σ k
  let label := if d = 0 then α r else ((σ ^ halfPieces k) * α) r
  have hStart : Measurable (fun p : LoopPathSample b ↦ p.1.1) := measurable_fst.fst
  have h := (measurable_pi_apply label).comp hStart
  by_cases hd : d = 0 <;> simpa only [sparseProbeWarmAnchorLabel, label, α, hd, ite_true, ite_false, Function.comp_def] using h

set_option maxHeartbeats 2200000 in
/-- The fixed-offset mean of the full canonical charge is exactly the
sum of its two initial-prefix budgets and its physical bulk budgets. -/
theorem sparseProbeWarm_fixedOffsetCharge_split {I : Type*} [Fintype I] (b : Box) (T : Temperature) (k : ℕ)
    (μ : Measure (CanonicalLoopSample b)) (q : ℝ≥0∞) (origin : I → Point) (x : I → Torus b.side)
    (H u buffer : ℝ) (cutoff : Time) (R : ℝ) (near : Set (Torus b.side × Torus b.side)) (M : ℕ)
    (roots : I → CanonicalLoopSample b → Finset (Fin b.particles))
    (hRoots : ∀ i r, MeasurableSet {old | r ∈ roots i old})
    (hPass : ∀ old i r, r ∈ roots i old → ∀ c : SparseProbeAnchorOffset H, ∀ d : Fin 2,
      sparseProbeAnchorPass (fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c) near M old.2.1.1
        (sparseProbeWarmAnchorLabel b k d old r))
    (hGuard : ∀ old i r, r ∈ roots i old → ∀ (d : Fin 2) l,
      dist (localTorusPositionProject b.side (origin i) l) (old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r) l) ≤
        3 * H / 2) :
    let active (d : Fin 2) (c : SparseProbeAnchorOffset H) (i : I) (old : CanonicalLoopSample b) :=
      sparseProbeRetainedAnchorCell (roots i old) (fun _ ↦ old.2.1.1)
        (fun e ↦ sparseProbeWarmAnchorLabel b k e old) (fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c) near M d i
    let m := sparseProbeWarmBathEvenMesh u (T.val⁻¹ / 2)
    let initial (d : Fin 2) (c : SparseProbeAnchorOffset H) :=
      ∑ i, q * ∫⁻ old, ∑ r ∈ active d c i old, sparseProbeWarmCanonicalPrefixContact b T k r d cutoff R (old, x i) ∂μ
    let bulk (p : SparseProbeWarmCanonicalPiece k) (j : Fin m) (c : SparseProbeAnchorOffset H) :=
      ∑ i, q * ∫⁻ old, ∑ r ∈ active p.1 c i old, sparseProbeWarmCanonicalBulkCharge b T k r p j buffer R (old, x i) ∂μ
    (∑ i, q * ∫⁻ old, ∑ r ∈ roots i old, sparseProbeWarmCanonicalBathCharge b T k r u buffer cutoff R (old, x i) ∂μ) =
      (∑ d : Fin 2, ∑ c, initial d c) + ∑ p : SparseProbeWarmCanonicalPiece k, ∑ j : Fin m, ∑ c, bulk p j c := by
  intro active m initial bulk
  let F (d : Fin 2) (i : I) (r : Fin b.particles) (old : CanonicalLoopSample b) :=
    sparseProbeWarmCanonicalPrefixContact b T k r d cutoff R (old, x i)
  let J := SparseProbeWarmCanonicalPiece k × Fin m
  let G (p : J) (i : I) (r : Fin b.particles) (old : CanonicalLoopSample b) :=
    sparseProbeWarmCanonicalBulkCharge b T k r p.1 p.2 buffer R (old, x i)
  have hF (d : Fin 2) (i : I) (r : Fin b.particles) : Measurable (F d i r) :=
    (measurable_sparseProbeWarmCanonicalPrefixContact b T k r d cutoff R).comp (measurable_id.prodMk measurable_const)
  have hG (p : J) (i : I) (r : Fin b.particles) : Measurable (G p i r) :=
    (measurable_sparseProbeWarmCanonicalBulkCharge b T k r p.1 p.2 buffer R).comp (measurable_id.prodMk measurable_const)
  have hPart (d : Fin 2) (i : I) (old : CanonicalLoopSample b) (f : Fin b.particles → ℝ≥0∞) :
      (∑ r ∈ roots i old, f r) = ∑ c, ∑ r ∈ active d c i old, f r :=
    sparseProbeWarm_sum_retainedAnchorCell b k old (roots i old) d H origin i near M
      (fun c r hr e ↦ hPass old i r hr c e) (fun r hr ↦ hGuard old i r hr d) f
  have hActive (d : Fin 2) (c : SparseProbeAnchorOffset H) (i : I) (r : Fin b.particles) :
      MeasurableSet {old | r ∈ active d c i old} := by
    let cell := fun i ↦ sparseProbeRelativeAnchorCell b.side H (origin i) c
    let pos (old : CanonicalLoopSample b) := old.2.1.1 (sparseProbeWarmAnchorLabel b k d old r)
    have hEq : {old | r ∈ active d c i old} = {old | r ∈ roots i old} ∩ pos ⁻¹' cell i := by
      ext old
      have h := sparseProbeRetainedAnchorCell_eq_filter_of_pass (roots i old) (fun _ ↦ old.2.1.1)
        (fun e ↦ sparseProbeWarmAnchorLabel b k e old) cell near M d i (fun r hr e ↦ hPass old i r hr c e)
      change r ∈ active d c i old ↔ r ∈ roots i old ∧ pos old ∈ cell i
      rw [show active d c i old = _ from h, Finset.mem_filter]
    rw [hEq]
    exact (hRoots i r).inter ((measurableSet_sparseProbeRelativeAnchorCell b.side H (origin i) c).preimage
      (measurable_sparseProbeWarmAnchorPoint b k d r))
  have hPrefix i : Measurable (fun old ↦ ∑ r ∈ roots i old, ∑ d, F d i r old) :=
    measurable_sparseProbeFilteredRootSum (roots i) (hRoots i) _
      (fun r ↦ Finset.measurable_sum _ (fun d _ ↦ hF d i r))
  have hBulk i : Measurable (fun old ↦ ∑ r ∈ roots i old, ∑ p : J, G p i r old) :=
    measurable_sparseProbeFilteredRootSum (roots i) (hRoots i) _
      (fun r ↦ Finset.measurable_sum _ (fun p _ ↦ hG p i r))
  calc
    _ = (∑ i, q * ∫⁻ old, ∑ r ∈ roots i old, ∑ d, F d i r old ∂μ) +
        ∑ i, q * ∫⁻ old, ∑ r ∈ roots i old, ∑ p : J, G p i r old ∂μ := by
      have hEq (i : I) (old : CanonicalLoopSample b) :
          (∑ r ∈ roots i old, sparseProbeWarmCanonicalBathCharge b T k r u buffer cutoff R (old, x i)) =
          (∑ r ∈ roots i old, ∑ d, F d i r old) + ∑ r ∈ roots i old, ∑ p : J, G p i r old := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hGSum : (∑ p : J, G p i r old) = ∑ p : SparseProbeWarmCanonicalPiece k, ∑ j : Fin m,
            sparseProbeWarmCanonicalBulkCharge b T k r p j buffer R (old, x i) :=
          Fintype.sum_prod_type (fun p : J ↦ G p i r old)
        rw [hGSum]
        rfl
      simp_rw [hEq, lintegral_add_left (hPrefix _), mul_add]
      rw [Finset.sum_add_distrib]
    _ = (∑ d : Fin 2, ∑ i, q * ∫⁻ old, ∑ r ∈ roots i old, F d i r old ∂μ) +
        ∑ p : J, ∑ i, q * ∫⁻ old, ∑ r ∈ roots i old, G p i r old ∂μ := by
      rw [sparseProbe_weightedRootMean_sum μ q roots hRoots F hF, sparseProbe_weightedRootMean_sum μ q roots hRoots G hG]
    _ = _ := by
      have hProd : (∑ p : J, ∑ c, bulk p.1 p.2 c) = ∑ p : SparseProbeWarmCanonicalPiece k, ∑ j : Fin m, ∑ c, bulk p j c :=
        Fintype.sum_prod_type (fun p : J ↦ ∑ c, bulk p.1 p.2 c)
      rw [← hProd]
      apply congrArg₂ (· + ·)
      · exact Finset.sum_congr rfl fun d _ ↦ sparseProbe_weightedRootMean_partition μ q roots (active d)
          (hActive d) (F d) (hF d) (fun i p ↦ hPart d i p (fun r ↦ F d i r p))
      · exact Finset.sum_congr rfl fun p _ ↦ sparseProbe_weightedRootMean_partition μ q roots (active p.1.1)
          (hActive p.1.1) (G p) (hG p) (fun i old ↦ hPart p.1.1 i old (fun r ↦ G p i r old))

end
end BoseEinstein
