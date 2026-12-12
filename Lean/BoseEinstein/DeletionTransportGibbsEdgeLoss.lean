import BoseEinstein.DeletionTransportGibbsOverlap

/-!
# Iterating hard-exclusion losses on the Gibbs graph

The integration variables can describe either the full configuration or a
section at fixed exterior coordinates. Reinserting an edge restricts the
enlarged weight by the indicator of its allowed configurations.
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

variable {J X Y : Type*} {V : J → Type*} [Fintype J] [∀ j, Fintype (V j)] [MeasurableSpace Y]

omit [Fintype J] [∀ j, Fintype (V j)] in
theorem deletionCrossBlockEdges_eq_sdiff [DecidableEq ((Σ j, V j) × (Σ j, V j))]
    (E : Finset ((Σ j, V j) × (Σ j, V j))) :
    deletionCrossBlockEdges E = E \ deletionSeparatedEdges E := by
  ext e
  simp only [deletionSeparatedEdges, deletionCrossBlockEdges, Finset.mem_sdiff, Finset.mem_filter]
  tauto

omit [Fintype J] [∀ j, Fintype (V j)] in
theorem deletionSeparatedEdges_union_crossBlockEdges
    (E : Finset ((Σ j, V j) × (Σ j, V j))) :
    haveI := Classical.decEq ((Σ j, V j) × (Σ j, V j))
    deletionSeparatedEdges E ∪ deletionCrossBlockEdges E = E := by
  classical
  ext e
  simp only [deletionSeparatedEdges, deletionCrossBlockEdges, Finset.mem_union, Finset.mem_filter]
  by_cases he : e.1.1 = e.2.1 <;> simp [he]

/-- Iterate lower partition bounds while restoring a finite set of edges. -/
theorem deletionPartition_ge_of_local_edge_losses {ι : Type*} [DecidableEq ι]
    (Z : Finset ι → ℝ) (K D : Finset ι) {ε : ℝ} (hε : ε ≤ 1)
    (hStep : ∀ T ⊆ D, ∀ e ∈ T, (1 - ε) * Z (K ∪ T.erase e) ≤ Z (K ∪ T)) :
    (1 - ε) ^ D.card * Z K ≤ Z (K ∪ D) := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert e T he ih =>
    have hPrev := ih (fun U hU ↦ hStep U (hU.trans (Finset.subset_insert e T)))
    have hNext := hStep (insert e T) (Finset.Subset.refl _) e (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert he] at hNext
    rw [Finset.card_insert_of_notMem he, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hPrev (sub_nonneg.mpr hε)).trans hNext

/-- For one newly enforced hard edge, the partition function loses exactly
the mass on configurations that violate the edge. -/
theorem deletionGibbsNormalizer_ge_of_edge_loss
    [DecidableEq ((Σ j, V j) × (Σ j, V j))]
    (ν : Measure Y) (u : Y → (j : J) → V j → X)
    (T : Finset ((Σ j, V j) × (Σ j, V j))) {e : (Σ j, V j) × (Σ j, V j)} (he : e ∉ T)
    (f : (j : J) → V j → X → ℝ) (allowed : X → X → Prop)
    [DecidableRel allowed] {ε : ℝ}
    (hMeas : MeasurableSet {y | ¬ allowed (u y e.1.1 e.1.2) (u y e.2.1 e.2.2)})
    (hInt : Integrable (fun y ↦ deletionGibbsWeight T f (fun a b ↦ if allowed a b then 1 else 0) (u y)) ν)
    (hLoss : (∫ y, {z | ¬ allowed (u z e.1.1 e.1.2) (u z e.2.1 e.2.2)}.indicator
        (fun z ↦ deletionGibbsWeight T f (fun a b ↦ if allowed a b then 1 else 0) (u z)) y ∂ν)
        ≤ ε * ∫ y, deletionGibbsWeight T f (fun a b ↦ if allowed a b then 1 else 0) (u y) ∂ν) :
    (1 - ε) * (∫ y, deletionGibbsWeight T f (fun a b ↦ if allowed a b then 1 else 0) (u y) ∂ν)
      ≤ ∫ y, deletionGibbsWeight (insert e T) f (fun a b ↦ if allowed a b then 1 else 0) (u y) ∂ν := by
  refine (deletionNormalizer_ge_of_loss hInt hMeas hLoss).trans_eq (integral_congr_ae ?_)
  filter_upwards with y
  unfold deletionGibbsWeight
  rw [Finset.prod_insert he]
  by_cases hy : allowed (u y e.1.1 e.1.2) (u y e.2.1 e.2.2) <;> simp [hy]

/-- The partition comparison needed for the original graph and each
conditional section follows from a bound on each cross-block edge loss. -/
theorem deletionGibbsNormalizer_ge_of_crossBlock_losses
    (ν : Measure Y) (u : Y → (j : J) → V j → X)
    (E : Finset ((Σ j, V j) × (Σ j, V j))) (f : (j : J) → V j → X → ℝ)
    (H : X → X → ℝ) {ε : ℝ} (hε : ε ≤ 1) :
    haveI := Classical.decEq ((Σ j, V j) × (Σ j, V j))
    let Z := fun T ↦ ∫ y, deletionGibbsWeight T f H (u y) ∂ν
    (∀ T ⊆ deletionCrossBlockEdges E, ∀ e ∈ T,
      (1 - ε) * Z (deletionSeparatedEdges E ∪ T.erase e) ≤ Z (deletionSeparatedEdges E ∪ T)) →
    (1 - ε) ^ (deletionCrossBlockEdges E).card *
        (∫ y, deletionSeparatedGibbsWeight E f H (u y) ∂ν) ≤
      ∫ y, deletionGibbsWeight E f H (u y) ∂ν := by
  intro Z hStep
  let _ : DecidableEq ((Σ j, V j) × (Σ j, V j)) := Classical.decEq _
  have h := deletionPartition_ge_of_local_edge_losses Z (deletionSeparatedEdges E)
    (deletionCrossBlockEdges E) hε hStep
  rwa [deletionSeparatedEdges_union_crossBlockEdges] at h

end
end BoseEinstein
