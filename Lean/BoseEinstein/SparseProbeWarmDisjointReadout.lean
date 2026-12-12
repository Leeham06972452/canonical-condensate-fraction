import BoseEinstein.SparseProbeWarmExteriorGainReadout
import BoseEinstein.SparseProbeRetainedSupply

/-! Physically disjoint unions of probes contribute without double counting
to the tilted long-root density. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OpenArmWholePeriodStitch OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical
noncomputable section

theorem measurable_canonicalTerminalLongLabels_card (b : Box) {D : Set (Torus b.side)}
    (hD : MeasurableSet D) (n : ℕ) :
    Measurable (fun p : CanonicalLoopSample b ↦ ((canonicalTerminalLongLabels b D n p).card : ℝ≥0∞)) := by
  simp only [canonicalTerminalLongLabels, ← Finset.sum_boole (R := ℝ≥0∞)]
  apply Finset.measurable_sum
  intro i _
  apply measurable_const.ite _ measurable_const
  simpa only [sparseProbeCanonicalEligible, canonicalTerminalLongLabels, Finset.mem_filter,
    Finset.mem_univ, true_and] using measurableSet_sparseProbeCanonicalEligible b hD n i

/-- A phase-zero root in a disjoint family contributes to exactly one
member of that family. -/
theorem canonicalTerminalLongLabels_card_iUnion_eq_sum {I : Type*} [Fintype I] (b : Box)
    (D : I → Set (Torus b.side)) (hDisj : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (n : ℕ) (p : CanonicalLoopSample b) :
    ((canonicalTerminalLongLabels b (⋃ i, D i) n p).card : ℝ≥0∞) =
      ∑ i, ((canonicalTerminalLongLabels b (D i) n p).card : ℝ≥0∞) := by
  simp only [canonicalTerminalLongLabels, ← Finset.sum_boole (R := ℝ≥0∞)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let x := canonicalPhaseZeroPosition b j p
  by_cases hLong : n < rootedCycleLength p.1 j
  · simp only [hLong, and_true]
    change (if x ∈ ⋃ i, D i then (1 : ℝ≥0∞) else 0) = ∑ i, if x ∈ D i then 1 else 0
    by_cases h : ∃ i, x ∈ D i
    · obtain ⟨i, hi⟩ := h
      rw [ite_eq_left (mem_iUnion.mpr ⟨i, hi⟩), Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp only [hi, ite_true]
      · intro i' _ hne
        exact ite_eq_right (fun hi' ↦ Set.disjoint_left.mp (hDisj hne) hi' hi)
    · simp only [mem_iUnion, h, ite_false]
      exact (Finset.sum_eq_zero fun i _ ↦ ite_eq_right (fun hi ↦ h ⟨i, hi⟩)).symm
  · simp [hLong]

/-- Integrating the count after summing disjoint physical targets is the
same as summing their expectations. -/
theorem lintegral_canonicalTerminalLongLabels_iUnion {I : Type*} [Fintype I] (b : Box)
    (D : I → Set (Torus b.side)) (hD : ∀ i, MeasurableSet (D i))
    (hDisj : Pairwise (fun i j ↦ Disjoint (D i) (D j)))
    (n : ℕ) (μ : Measure (CanonicalLoopSample b)) :
    (∫⁻ p, ((canonicalTerminalLongLabels b (⋃ i, D i) n p).card : ℝ≥0∞) ∂μ) =
      ∑ i, ∫⁻ p, ((canonicalTerminalLongLabels b (D i) n p).card : ℝ≥0∞) ∂μ := by
  simp_rw [canonicalTerminalLongLabels_card_iUnion_eq_sum b D hDisj n]
  exact lintegral_finsetSum _ fun i _ ↦ measurable_canonicalTerminalLongLabels_card b (hD i) n

end
end BoseEinstein
