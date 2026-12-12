import BoseEinstein.DeletionTransportSigmaEnvironment

/-! # Pushing a physical record through a finite measured refinement -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

variable {X J Y : Type*} {E : J → Type*}
  [MeasurableSpace X] [Fintype J] [∀ j, MeasurableSpace (E j)] [MeasurableSpace Y]

/-- Record the physical stratum and retain that stratum's measured coordinates. -/
def deletionRefinementMap (cell : X → J) (read : ∀ j, X → E j) (x : X) : Σ j, E j :=
  ⟨cell x, read (cell x) x⟩

omit [MeasurableSpace X] [Fintype J] [∀ j, MeasurableSpace (E j)] in
theorem preimage_deletionRefinementMap (cell : X → J) (read : ∀ j, X → E j)
    (A : Set (Σ j, E j)) :
    deletionRefinementMap cell read ⁻¹' A =
      ⋃ j, {x | cell x = j} ∩ read j ⁻¹' (Sigma.mk j ⁻¹' A) := by
  ext x
  simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro hx
    exact ⟨cell x, rfl, hx⟩
  · rintro ⟨j, hj, hx⟩
    unfold deletionRefinementMap
    exact hj.symm ▸ hx

theorem measurable_deletionRefinementMap (cell : X → J) (read : ∀ j, X → E j)
    (hCell : ∀ j, MeasurableSet {x | cell x = j}) (hRead : ∀ j, Measurable (read j)) :
    Measurable (deletionRefinementMap cell read) := by
  intro A hA
  rw [preimage_deletionRefinementMap]
  exact MeasurableSet.iUnion fun j ↦ (hCell j).inter
    (hRead j ((measurableEmbedding_deletionSigmaMk j).measurable hA))

/-- Pushing through the refinement is exactly the sum of the physical
restricted measures, with each one on its own measured coordinates. -/
theorem map_deletionRefinementMap (μ : Measure X) (cell : X → J) (read : ∀ j, X → E j)
    (hCell : ∀ j, MeasurableSet {x | cell x = j}) (hRead : ∀ j, Measurable (read j)) :
    μ.map (deletionRefinementMap cell read) =
      deletionSigmaEnvironment (fun _ ↦ 1) (deletionRefinedFibreMeasure μ cell read) := by
  ext A hA
  rw [Measure.map_apply (measurable_deletionRefinementMap cell read hCell hRead) hA, preimage_deletionRefinementMap]
  let S (j : J) := {x | cell x = j} ∩ read j ⁻¹' (Sigma.mk j ⁻¹' A)
  have hS (j : J) : MeasurableSet (S j) :=
    (hCell j).inter (hRead j ((measurableEmbedding_deletionSigmaMk j).measurable hA))
  have hSep : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.1.symm.trans hj.1)
  change μ (⋃ j, S j) = _
  rw [measure_iUnion hSep hS, tsum_fintype, deletionSigmaEnvironment, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hTag := (measurableEmbedding_deletionSigmaMk (E := E) j).measurable
  rw [one_smul, Measure.map_apply hTag hA, deletionRefinedFibreMeasure,
    Measure.map_apply (hRead j) (hTag hA), Measure.restrict_apply (hRead j (hTag hA))]
  exact congrArg μ (inter_comm _ _)

/-- Apply a family of readout kernels to the recorded coordinates, and
combine their exact contributions from the original physical strata. -/
theorem deletionSigmaKernel_comp_map_refinement_withDensity
    (μ : Measure X) (cell : X → J) (read : ∀ j, X → E j)
    (hCell : ∀ j, MeasurableSet {x | cell x = j}) (hRead : ∀ j, Measurable (read j))
    (K : ∀ j, Kernel (E j) Y) (weight : ∀ j, E j → ℝ≥0∞)
    (hWeight : ∀ j, Measurable (weight j)) :
    deletionSigmaKernel K ∘ₘ (μ.map (deletionRefinementMap cell read)).withDensity
      (fun z ↦ weight z.1 z.2) =
    ∑ j, K j ∘ₘ (deletionRefinedFibreMeasure μ cell read j).withDensity (weight j) := by
  rw [map_deletionRefinementMap μ cell read hCell hRead,
    deletionSigmaKernel_comp_withDensity _ _ K weight hWeight]
  simp only [one_smul]

end
end BoseEinstein
