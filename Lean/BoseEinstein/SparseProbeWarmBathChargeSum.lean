import BoseEinstein.SparseProbeWarmBalancedBathError
import BoseEinstein.SparseProbeWarmAnchorPartition

/-! Finite charge sums commute with the weighted old-loop average. -/

namespace BoseEinstein

open Set MeasureTheory MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

theorem measurable_sparseProbeFilteredRootSum {P J : Type*} [MeasurableSpace P] [Fintype J]
    (roots : P → Finset J) (hRoots : ∀ j, MeasurableSet {p | j ∈ roots p})
    (f : J → P → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) : Measurable (fun p ↦ ∑ j ∈ roots p, f j p) := by
  let A (j : J) := {p | j ∈ roots p}
  have hEq : (fun p ↦ ∑ j ∈ roots p, f j p) = (fun p ↦ ∑ j, (A j).indicator (f j) p) := by
    funext p
    simp only [Set.indicator, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp [A]) fun _ _ ↦ rfl
  rw [hEq]
  exact Finset.measurable_sum _ fun j _ ↦ (hf j).indicator (hRoots j)

theorem sparseProbe_weightedRootMean_sum {P I J C : Type*} [MeasurableSpace P]
    [Fintype I] [Fintype J] [Fintype C] (μ : Measure P) (q : ℝ≥0∞)
    (roots : I → P → Finset J) (hRoots : ∀ i j, MeasurableSet {p | j ∈ roots i p})
    (f : C → I → J → P → ℝ≥0∞) (hf : ∀ c i j, Measurable (f c i j)) :
    (∑ i, q * ∫⁻ p, ∑ j ∈ roots i p, ∑ c, f c i j p ∂μ) =
      ∑ c, ∑ i, q * ∫⁻ p, ∑ j ∈ roots i p, f c i j p ∂μ := by
  calc
    _ = ∑ i, q * ∫⁻ p, ∑ c, ∑ j ∈ roots i p, f c i j p ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (q * ·) (lintegral_congr fun p ↦ ?_)
      exact Finset.sum_comm
    _ = ∑ i, ∑ c, q * ∫⁻ p, ∑ j ∈ roots i p, f c i j p ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lintegral_finsetSum _ (fun c _ ↦ measurable_sparseProbeFilteredRootSum (roots i) (hRoots i) (f c i) (hf c i)),
        Finset.mul_sum]
    _ = _ := Finset.sum_comm

/-- Average an exact measurable partition of each retained root set. -/
theorem sparseProbe_weightedRootMean_partition {P I J C : Type*} [MeasurableSpace P]
    [Fintype I] [Fintype J] [Fintype C] (μ : Measure P) (q : ℝ≥0∞)
    (roots : I → P → Finset J) (active : C → I → P → Finset J)
    (hActive : ∀ c i j, MeasurableSet {p | j ∈ active c i p})
    (f : I → J → P → ℝ≥0∞) (hf : ∀ i j, Measurable (f i j))
    (hPartition : ∀ i p, (∑ j ∈ roots i p, f i j p) = ∑ c, ∑ j ∈ active c i p, f i j p) :
    (∑ i, q * ∫⁻ p, ∑ j ∈ roots i p, f i j p ∂μ) =
      ∑ c, ∑ i, q * ∫⁻ p, ∑ j ∈ active c i p, f i j p ∂μ := by
  calc
    _ = ∑ i, q * ∫⁻ p, ∑ c, ∑ j ∈ active c i p, f i j p ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (q * ·) (lintegral_congr (hPartition i))
    _ = ∑ i, ∑ c, q * ∫⁻ p, ∑ j ∈ active c i p, f i j p ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lintegral_finsetSum _ (fun c _ ↦ measurable_sparseProbeFilteredRootSum (active c i) (hActive c i) (f i) (hf i)),
        Finset.mul_sum]
    _ = _ := Finset.sum_comm

end
end BoseEinstein
