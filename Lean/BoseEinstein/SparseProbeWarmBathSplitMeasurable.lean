import BoseEinstein.SparseProbeWarmBathSplitCost

/-! Measurability of the initial and bulk charges on the normalized direct law. -/

namespace BoseEinstein

open Set MeasureTheory OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

theorem measurable_sparseProbeInitialRetainedBathCost {K Ω : Type*} [Fintype K] [MeasurableSpace Ω]
    (L : SideLength) (R : ℝ) (P : Ω → ConfigurationPath 1 L) (hP : Measurable P)
    (Q : K → Ω → ConfigurationPath 1 L) (hQ : ∀ i, Measurable (Q i))
    (eligible : K → Prop) : Measurable (fun ω ↦ sparseProbeInitialRetainedBathCost L R (P ω)
      (fun i ↦ Q i ω) eligible) := by
  classical
  let C := sparseProbeBinContact L R
  let A (i : K) : Set Ω := if eligible i then (fun ω ↦ (P ω, Q i ω)) ⁻¹' C else ∅
  let E := ⋃ i, A i
  have hA (i : K) : MeasurableSet (A i) := by
    unfold A
    split
    · exact (measurableSet_sparseProbeBinContact L R).preimage (hP.prodMk (hQ i))
    · exact MeasurableSet.empty
  have hE : MeasurableSet E := MeasurableSet.iUnion hA
  have hMem (ω : Ω) : ω ∈ E ↔ ∃ i, eligible i ∧ (P ω, Q i ω) ∈ C := by
    simp only [E, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : eligible i
      · unfold A at hi
        rw [ite_eq_left h] at hi
        exact ⟨i, h, hi⟩
      · unfold A at hi
        rw [ite_eq_right h] at hi
        exact (Set.notMem_empty _ hi).elim
    · rintro ⟨i, hi, h⟩
      exact ⟨i, by unfold A; rwa [ite_eq_left hi]⟩
  have hEq : (fun ω ↦ sparseProbeInitialRetainedBathCost L R (P ω) (fun i ↦ Q i ω) eligible) =
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext ω
    unfold sparseProbeInitialRetainedBathCost
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h, ite_eq_left ((hMem ω).mp h)]
    · rw [indicator_of_notMem h, ite_eq_right ((hMem ω).not.mp h)]
  rw [hEq]
  exact measurable_const.indicator hE

namespace OpenArmWholePeriodStitch

open private SparseWarmPiece sparseWarmPieceSlot from BoseEinstein.SparseProbeWarmSelfContactUnion

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

theorem measurable_sparseWholePeriodDirectBathPrefix [Subsingleton s.Active] (a : s.Active)
    (z : s.RootRemovedExposed a → Torus b.side) (y : Fin 2 → Point) (d : Fin 2) (cutoff : Time) :
    Measurable (s.sparseWholePeriodDirectBathPrefix a z y d cutoff) :=
  (configurationPrefix_continuous _ _ _).measurable.comp ((measurable_openArmPinnedSamplePath _ _).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

theorem measurable_sparseWholePeriodDirectBathPrefixCost [Subsingleton s.Active] (a : s.Active)
    (T : Temperature) (old : CanonicalLoopSample b) (z : s.RootRemovedExposed a → Torus b.side)
    (y : Fin 2 → Point) (R : ℝ) (cutoff : Time) (d : Fin 2) :
    Measurable (s.sparseWholePeriodDirectBathPrefixCost a T old z y R cutoff d) :=
  measurable_sparseProbeInitialRetainedBathCost b.side R _
    (s.measurable_sparseWholePeriodDirectBathPrefix a z y d cutoff) _ (fun _ ↦ measurable_const) _

theorem measurable_sparseWholePeriodDirectBathBulkCost [Subsingleton s.Active] (a : s.Active)
    (T : Temperature) (old : CanonicalLoopSample b) (z : s.RootRemovedExposed a → Torus b.side)
    (y : Fin 2 → Point) (R buffer : ℝ) (p : SparseWarmPiece s) {m : ℕ} (j : Fin m) :
    Measurable (s.sparseWholePeriodDirectBathBulkCost a T old z y R buffer p j) := by
  unfold sparseWholePeriodDirectBathBulkCost
  by_cases h : buffer < s.sparseWholePeriodDirectBathBinStart a p j
  · simp only [h, ite_true]
    apply Finset.measurable_sum
    intro i _
    exact (measurable_const.indicator (measurableSet_sparseProbeBinContact b.side R)).comp
      ((s.measurable_sparseWholePeriodDirectBathBinPath a z y p j).prodMk measurable_const)
  · simp only [h, ite_false]
    exact measurable_const

end OpenArmWholePeriodStitch
end
end BoseEinstein
