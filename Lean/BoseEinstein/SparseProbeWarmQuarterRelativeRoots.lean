import BoseEinstein.SparseProbeWarmQuarterCoarseRoots

/-! Use the relative anchor cells from the contact estimate as an actual
retention test on the warm midpoint configuration. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private measurableSet_warmAnchorLabel_eq from BoseEinstein.SparseProbeWarmQuarterOldRoots

noncomputable section

/-- The joint relative cells tested at the warm midpoint. -/
def sparseProbeWarmRelativeCells (L : SideLength) {I : Type*} (H : ℝ)
    (origin : I → OAI.HardSphere.GaussianPacking.Point) (ic : I × SparseProbeAnchorOffset H) : Set (Torus L) :=
  sparseProbeRelativeAnchorCell L H (origin ic.1) ic.2

/-- Keep the already isolated old roots whose anchors pass every relative
occupancy test used by the warm bath bounds. -/
def sparseProbeWarmRelativeOldRoots (b : Box) {I : Type*} [Fintype I] (H : ℝ)
    (origin : I → OAI.HardSphere.GaussianPacking.Point) (k M : ℕ)
    (R : CanonicalLoopSample b → Finset (Fin b.particles)) (p : CanonicalLoopSample b) : Finset (Fin b.particles) :=
  sparseProbeGoodRoots (R p) (fun _ ↦ p.2.1.1) (fun d ↦ sparseProbeWarmAnchorLabel b k d p)
    (sparseProbeWarmRelativeCells b.side H origin) ∅ M

theorem measurableSet_mem_sparseProbeWarmRelativeOldRoots (b : Box) {I : Type*} [Fintype I] (H : ℝ)
    (origin : I → OAI.HardSphere.GaussianPacking.Point) (k M : ℕ)
    (R : CanonicalLoopSample b → Finset (Fin b.particles))
    (hR : ∀ r, MeasurableSet {p | r ∈ R p}) (r : Fin b.particles) :
    MeasurableSet {p | r ∈ sparseProbeWarmRelativeOldRoots b H origin k M R p} :=
  measurableSet_mem_sparseProbeGoodRoots R (fun _ p ↦ p.2.1.1) (fun d p ↦ sparseProbeWarmAnchorLabel b k d p)
    (sparseProbeWarmRelativeCells b.side H origin) (fun ic ↦ measurableSet_sparseProbeRelativeAnchorCell b.side H
      (origin ic.1) ic.2) MeasurableSet.empty M r (hR r) (fun _ ↦ measurable_snd.fst.fst)
    (fun d j ↦ measurableSet_warmAnchorLabel_eq b k d r j)

theorem sparseProbeWarmRelativeOldRoots_endpointRecord (b : Box) {I : Type*} [Fintype I] (H : ℝ)
    (origin : I → OAI.HardSphere.GaussianPacking.Point) (k M : ℕ)
    (R : CanonicalLoopSample b → Finset (Fin b.particles))
    (hR : ∀ p : CanonicalLoopSample b, R (sparseProbeEndpointRecord b p.1 p.2.1) = R p)
    (p : CanonicalLoopSample b) :
    sparseProbeWarmRelativeOldRoots b H origin k M R (sparseProbeEndpointRecord b p.1 p.2.1) =
      sparseProbeWarmRelativeOldRoots b H origin k M R p := by
  unfold sparseProbeWarmRelativeOldRoots
  rw [hR]
  rfl

theorem sparseProbeWarmRelativeOldRoots_spec (b : Box) {I : Type*} [Fintype I] (H : ℝ)
    (origin : I → OAI.HardSphere.GaussianPacking.Point) (k M : ℕ)
    (R : CanonicalLoopSample b → Finset (Fin b.particles)) (p : CanonicalLoopSample b) (r : Fin b.particles)
    (hr : r ∈ sparseProbeWarmRelativeOldRoots b H origin k M R p) :
    r ∈ R p ∧ ∀ i c d,
      sparseProbeWarmOldAnchor b k d p r ∈ sparseProbeRelativeAnchorCell b.side H (origin i) c →
      localNumber (sparseProbeRelativeAnchorCell b.side H (origin i) c) p.2.1.1 ≤ M := by
  obtain ⟨hOld, hPass⟩ := mem_sparseProbeGoodRoots.mp hr
  exact ⟨hOld, fun i c d hCell ↦ (hPass d).1 (i, c) hCell⟩

/-- The price of imposing the actual relative-cell occupancy test is
twice the sum of its number-tail means in the original midpoint law. -/
theorem integral_sparseProbeWarmRelativeOldRoots_add_tail_ge (b : Box) {I : Type*} [Fintype I] (H : ℝ)
    (origin : I → OAI.HardSphere.GaussianPacking.Point) (k M : ℕ)
    (R : CanonicalLoopSample b → Finset (Fin b.particles))
    (hR : ∀ r, MeasurableSet {p | r ∈ R p}) (μ : Measure (CanonicalLoopSample b)) [IsFiniteMeasure μ] :
    (∫ p, ((R p).card : ℝ) ∂μ) ≤
      (∫ p, ((sparseProbeWarmRelativeOldRoots b H origin k M R p).card : ℝ) ∂μ) +
        2 * exchangeNumberTailMean (μ.map (fun p ↦ p.2.1.1)) (sparseProbeWarmRelativeCells b.side H origin) M := by
  have h := integral_card_sparseProbeGoodRoots_add_loss_ge μ R (fun _ p ↦ p.2.1.1)
    (fun d p ↦ sparseProbeWarmAnchorLabel b k d p) (sparseProbeWarmRelativeCells b.side H origin)
    (fun _ : Empty ↦ (∅ : Set (Torus b.side))) ∅ M hR (fun _ ↦ measurable_snd.fst.fst)
    (fun d r j ↦ measurableSet_warmAnchorLabel_eq b k d r j)
    (fun ic ↦ measurableSet_sparseProbeRelativeAnchorCell b.side H (origin ic.1) ic.2)
    (fun _ ↦ MeasurableSet.empty) MeasurableSet.empty
    (Filter.Eventually.of_forall fun _ _ _ _ _ _ hEmpty ↦ hEmpty.elim)
  simpa only [sparseProbeWarmRelativeOldRoots, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Finset.card_empty, Nat.cast_zero, zero_mul, nsmul_eq_mul, Nat.cast_ofNat] using h

end
end BoseEinstein
