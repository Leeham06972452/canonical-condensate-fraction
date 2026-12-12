import BoseEinstein.CanonicalHalfPaths
import BoseEinstein.CloseChainTimeMesh

/-!
# Canonical time-mesh estimates from factorial path domination
-/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

theorem isProbabilityMeasure_canonicalHalfPathMeasure (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) : IsProbabilityMeasure (canonicalHalfPathMeasure b v T) := by
  let _ := isProbabilityMeasure_canonicalHalfMeasure b v T hZ
  exact (Measure.isProbabilityMeasure_map_iff (continuous_bridgeTrajectory b (T.val⁻¹ / 2)).measurable.aemeasurable).2
    inferInstance

set_option maxHeartbeats 750000 in
/-- The probability that any ordered tuple of distinct paths passes a
measurable test is bounded by the factorial path measure of the test. -/
theorem measure_canonicalHalfPath_orderedEvent_le (b : Box) (v : Interaction) (T : Temperature)
    (k : ℕ) {S : Set (ConfigurationPath k b.side)} (hS : MeasurableSet S) :
    canonicalHalfPathMeasure b v T (⋃ e : Fin k ↪ Fin b.particles, restrictConfigurationPath b e ⁻¹' S) ≤
      canonicalHalfFactorialPathMeasure b v T k S := by
  classical
  let μ := canonicalHalfPathMeasure b v T
  let E (e : Fin k ↪ Fin b.particles) := restrictConfigurationPath b e
  calc
    _ ≤ ∑ e : Fin k ↪ Fin b.particles, μ (E e ⁻¹' S) := measure_iUnion_fintype_le μ _
    _ = _ := by
      rw [canonicalHalfFactorialPathMeasure, Measure.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro e _
      exact (Measure.map_apply (continuous_restrictConfigurationPath b e).measurable hS).symm

theorem measurableSet_torusCloseChainRegion (L : SideLength) (z : Torus L) (a R r₀ : ℝ) (n : ℕ) :
    MeasurableSet (torusCloseChainRegion L z a R r₀ n) := by
  have hD : Measurable (torusChainExcess L a) := (continuous_torusDistance L).measurable.sub_const _
  have hR := measurableSet_closeChainData (n := n) (measurableSet_torusChainLink L a R) hD R
  exact (measurableSet_le ((measurable_torusDistance_at L z).comp measurable_fst) measurable_const).inter hR

private def splitChainStart (L : SideLength) (n : ℕ) (X : Configuration ⟨n + 1, L⟩) :
    Torus L × (Fin n → Torus L) := (X 0, fun i ↦ X i.succ)

private theorem measurePreserving_splitChainStart (L : SideLength) (n : ℕ) :
    MeasurePreserving (splitChainStart L n) volume
      ((volume : Measure (Torus L)).prod (Measure.pi (fun _ : Fin n ↦ (volume : Measure (Torus L))))) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure (Torus L))) 0
  convert h using 1
  funext X
  apply Prod.ext
  · rfl
  · funext j
    change X j.succ = X ((0 : Fin (n + 1)).succAbove j)
    rw [Fin.succAbove_zero_apply]

/-- There is a close chain of distinct labels at the specified time. -/
def canonicalCloseChainAt (b : Box) (z : Torus b.side) (a R r₀ : ℝ) (n : ℕ) (u : Time) :
    Set (ConfigurationPath b.particles b.side) :=
  ⋃ e : Fin (n + 1) ↪ Fin b.particles, (restrictConfigurationPath b e) ⁻¹'
    ((fun η : ConfigurationPath (n + 1) b.side ↦ splitChainStart b.side n (η u)) ⁻¹'
      torusCloseChainRegion b.side z a R r₀ n)

set_option maxHeartbeats 900000 in
theorem measure_canonicalCloseChainAt_le_of_factorial (b : Box) (v : Interaction) (T : Temperature)
    (z : Torus b.side) (a R r₀ : ℝ) (n : ℕ) (u : Time) {K : ℝ≥0∞}
    (hFactor : canonicalHalfFactorialPathMeasure b v T (n + 1) ≤
      K • freePathLaw (n + 1) b.side (T.val⁻¹ / 2)) :
    canonicalHalfPathMeasure b v T (canonicalCloseChainAt b z a R r₀ n u) ≤
      K * torusCloseChainVolume b.side z a R r₀ n := by
  let μ := freePathLaw (n + 1) b.side (T.val⁻¹ / 2)
  let S := torusCloseChainRegion b.side z a R r₀ n
  let F (η : ConfigurationPath (n + 1) b.side) := splitChainStart b.side n (η u)
  have hF := (measurePreserving_splitChainStart b.side n).comp
    (freePathLaw_marginal (n + 1) b.side (T.val⁻¹ / 2) u)
  have hS := measurableSet_torusCloseChainRegion b.side z a R r₀ n
  have hTest : MeasurableSet (F ⁻¹' S) := hF.measurable hS
  calc
    _ ≤ canonicalHalfFactorialPathMeasure b v T (n + 1) (F ⁻¹' S) :=
      measure_canonicalHalfPath_orderedEvent_le b v T (n + 1) hTest
    _ ≤ (K • μ) (F ⁻¹' S) := hFactor _
    _ = _ := by
      rw [Measure.smul_apply, smul_eq_mul]
      exact congrArg (K * ·) (hF.measure_preimage hS.nullMeasurableSet)

set_option maxHeartbeats 850000 in
/-- The polynomial time mesh has vanishing probability to contain a
close chain under the uniform factorial bound. -/
theorem eventually_uniform_canonicalCloseChainMesh_small {a R r₀ C ε : ℝ}
    (ha : 0 ≤ a) (hR : 0 < R) (hr : 0 ≤ r₀) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (b : Box) (v : Interaction) (T : Temperature)
      (z : Torus b.side) (u : Fin ((n + 1) ^ 5) → Time),
      0 < interactionPartitionFunction b v T →
      canonicalHalfFactorialPathMeasure b v T (n + 1) ≤
        (ENNReal.ofReal C) ^ (n + 1) • freePathLaw (n + 1) b.side (T.val⁻¹ / 2) →
      (canonicalHalfPathMeasure b v T).real (⋃ i, canonicalCloseChainAt b z a R r₀ n (u i)) < ε := by
  filter_upwards [eventually_uniform_closeChainMesh_small ha hR hr hC hε] with n hn
  intro b v T z u hZ hFactor
  let _ := isProbabilityMeasure_canonicalHalfPathMeasure b v T hZ
  exact hn b.side z (canonicalHalfPathMeasure b v T) (fun i ↦ canonicalCloseChainAt b z a R r₀ n (u i))
    (fun i ↦ measure_canonicalCloseChainAt_le_of_factorial b v T z a R r₀ n (u i) hFactor)

end
end BoseEinstein
