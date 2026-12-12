import BoseEinstein.IdealAnnulusTensorTrials

/-!
# Common multipliers on a collection of occupied cells

The multiplier can be transported to every label allocation because
the associated configuration rectangles are pairwise disjoint.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators

noncomputable section

variable {ι α : Type*} [Fintype ι] [Fintype α] {τ : ι → α}

/-- The local cutoff assigned to whichever cell allocation contains the configuration. -/
def symmetrizedCellCutoff (τ : ι → α) (C : α → Set (Fin 3 → ℝ)) (c : (ι → Fin 3 → ℝ) → ℝ)
    (x : ι → Fin 3 → ℝ) : ℝ :=
  ∑ v : CellAssignment τ, (univ.pi (fun i ↦ C (v.val i))).indicator (assignedCellWave c v) x

theorem measurable_symmetrizedCellCutoff (τ : ι → α) (C : α → Set (Fin 3 → ℝ))
    (hC : ∀ a, MeasurableSet (C a)) {c : (ι → Fin 3 → ℝ) → ℝ} (hc : Measurable c) :
    Measurable (symmetrizedCellCutoff τ C c) := by
  unfold symmetrizedCellCutoff
  apply Finset.measurable_sum
  intro v _
  exact (hc.comp (cellRelabel v.representative.symm).continuous.measurable).indicator
    (MeasurableSet.pi (to_countable _) fun i _ ↦ hC (v.val i))

theorem symmetrizedCellCutoff_eq_of_mem (τ : ι → α) (C : α → Set (Fin 3 → ℝ))
    (hC : Pairwise (fun a b ↦ Disjoint (C a) (C b))) (c : (ι → Fin 3 → ℝ) → ℝ)
    (v : CellAssignment τ) {x : ι → Fin 3 → ℝ} (hx : x ∈ univ.pi (fun i ↦ C (v.val i))) :
    symmetrizedCellCutoff τ C c x = assignedCellWave c v x := by
  rw [symmetrizedCellCutoff, Fintype.sum_eq_single v, indicator_of_mem hx]
  intro w hw
  exact indicator_of_notMem (fun h ↦ Set.disjoint_left.1 (disjoint_cellAssignment_rectangles C hC hw) h hx) _

theorem symmetrizedCellCutoff_eq_zero_of_notMem (τ : ι → α) (C : α → Set (Fin 3 → ℝ))
    (c : (ι → Fin 3 → ℝ) → ℝ) {x : ι → Fin 3 → ℝ}
    (hx : x ∉ ⋃ v : CellAssignment τ, univ.pi (fun i ↦ C (v.val i))) :
    symmetrizedCellCutoff τ C c x = 0 := by
  unfold symmetrizedCellCutoff
  exact Finset.sum_eq_zero fun v _ ↦ indicator_of_notMem (fun h ↦ hx (mem_iUnion.2 ⟨v, h⟩)) _

theorem symmetrizedCellCutoff_mem_Icc (τ : ι → α) (C : α → Set (Fin 3 → ℝ))
    (hC : Pairwise (fun a b ↦ Disjoint (C a) (C b))) {c : (ι → Fin 3 → ℝ) → ℝ}
    (hc : ∀ x, c x ∈ Icc (0 : ℝ) 1) (x : ι → Fin 3 → ℝ) :
    symmetrizedCellCutoff τ C c x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ ⋃ v : CellAssignment τ, univ.pi (fun i ↦ C (v.val i))
  · obtain ⟨v, hv⟩ := mem_iUnion.1 hx
    rw [symmetrizedCellCutoff_eq_of_mem τ C hC c v hv]
    exact hc _
  · rw [symmetrizedCellCutoff_eq_zero_of_notMem τ C c hx]
    exact ⟨le_rfl, zero_le_one⟩

theorem symmetrizeCellWave_cutoff (τ : ι → α) (C : α → Set (Fin 3 → ℝ))
    (hC : Pairwise (fun a b ↦ Disjoint (C a) (C b))) (c : (ι → Fin 3 → ℝ) → ℝ)
    {F : (ι → Fin 3 → ℝ) → ℝ} (hF : Function.support F ⊆ univ.pi (fun i ↦ C (τ i)))
    (x : ι → Fin 3 → ℝ) :
    symmetrizeCellWave τ (fun x ↦ c x * F x) x =
      symmetrizedCellCutoff τ C c x * symmetrizeCellWave τ F x := by
  have hAssign (v : CellAssignment τ) :
      assignedCellWave (fun x ↦ c x * F x) v x =
        symmetrizedCellCutoff τ C c x * assignedCellWave F v x := by
    by_cases hx : x ∈ univ.pi (fun i ↦ C (v.val i))
    · rw [symmetrizedCellCutoff_eq_of_mem τ C hC c v hx]
      rfl
    · have hz : assignedCellWave F v x = 0 :=
        Function.notMem_support.1 (fun h ↦ hx (support_assignedCellWave_subset v C hF h))
      change assignedCellWave c v x * assignedCellWave F v x = _
      rw [hz, mul_zero, mul_zero]
  simp only [symmetrizeCellWave, hAssign, ← Finset.mul_sum]
  ring

end
end BoseEinstein
