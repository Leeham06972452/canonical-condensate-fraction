import BoseEinstein.LocalCellPartnerCounting
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The measurable occupied-cell selection on finite configurations
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical

noncomputable section

/-- The labels which occupy a specified cell. -/
def localCellLabels {X ι : Type*} [Fintype ι] (Q : Set X) (z : ι → X) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i ↦ z i ∈ Q)

@[simp] theorem mem_localCellLabels {X ι : Type*} [Fintype ι]
    (Q : Set X) (z : ι → X) (i : ι) :
    i ∈ localCellLabels Q z ↔ z i ∈ Q := by
  classical
  simp [localCellLabels]

theorem pairwise_disjoint_localCellLabels {X ι C : Type*} [Fintype ι]
    (Q : C → Set X) (hQ : Pairwise (fun c d ↦ Disjoint (Q c) (Q d))) (z : ι → X) :
    Pairwise (fun c d ↦ Disjoint (localCellLabels (Q c) z) (localCellLabels (Q d) z)) := by
  intro c d hcd
  exact Finset.disjoint_left.2 (fun i hic hid ↦ Set.disjoint_left.1 (hQ hcd)
    ((mem_localCellLabels _ _ _).1 hic) ((mem_localCellLabels _ _ _).1 hid))

/-- A given other label is chosen through a measurable event of the configuration. -/
theorem measurableSet_localCellPartner {X ι : Type*} [MeasurableSpace X] [Fintype ι] [LinearOrder ι]
    {Q : Set X} (hQ : MeasurableSet Q) (i j : ι) :
    MeasurableSet {z : ι → X | selectedCellPartner (localCellLabels Q z) i = some j} := by
  classical
  have hEq : {z : ι → X | selectedCellPartner (localCellLabels Q z) i = some j} =
      ({_z : ι → X | j ≠ i} ∩ {z | z j ∈ Q}) ∩
        ⋂ k : ι, ({z : ι → X | k ≠ i ∧ z k ∈ Q}ᶜ ∪ {_z | j ≤ k}) := by
    ext z
    simp only [mem_ofPred_eq, selectedCellPartner_eq_some_iff, Finset.mem_erase, mem_localCellLabels,
      mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨hj, hle⟩
      exact ⟨hj, fun k ↦ or_iff_not_imp_left.2 (fun hk ↦ hle k (not_not.1 hk))⟩
    · rintro ⟨hj, hs⟩
      exact ⟨hj, fun k hk ↦ (hs k).resolve_left (not_not_intro hk)⟩
  rw [hEq]
  exact ((MeasurableSet.const (j ≠ i)).inter ((measurable_pi_apply j) hQ)).inter
    (MeasurableSet.iInter (fun k ↦ ((MeasurableSet.const (k ≠ i)).inter ((measurable_pi_apply k) hQ)).compl.union
      (MeasurableSet.const (j ≤ k))))

/-- In the one-coordinate slice, selecting the partner is independent of
the coordinate being integrated. -/
theorem localCellPartner_insertNth_eq {X : Type*} {n : ℕ} (Q : Set X)
    (i : Fin (n + 1)) (R : Fin n → X) (x y : X) :
    selectedCellPartner (localCellLabels Q (i.insertNth x R)) i =
      selectedCellPartner (localCellLabels Q (i.insertNth y R)) i := by
  classical
  have hErase : (localCellLabels Q (i.insertNth x R)).erase i =
      (localCellLabels Q (i.insertNth y R)).erase i := by
    ext j
    refine i.succAboveCases ?_ (fun k ↦ ?_) j
    · simp
    · simp [Fin.succAbove_ne]
  simp only [selectedCellPartner, hErase]

/-- The mass summed over distinguished labels in multiply occupied cells. -/
def localMultipleCount {X ι : Type*} [Fintype ι] (Q : Set X) (z : ι → X) : ℕ :=
  if 2 ≤ (localCellLabels Q z).card then (localCellLabels Q z).card else 0

private theorem sum_ite_some_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommMonoid V]
    (o : Option ι) (f : ι → V) : (∑ j, if o = some j then f j else 0) = o.elim 0 f := by
  classical
  cases o with
  | none => simp
  | some k => simp

/-- The occupied-cell mass equals the sum obtained by selecting one
partner for each distinguished label in the cell. -/
theorem localMultipleCount_mul_eq_sum_chosen {X ι : Type*} [Fintype ι] [LinearOrder ι]
    (Q : Set X) (z : ι → X) (mass : ℝ) :
    ((localMultipleCount Q z : ℕ) : ℝ) * mass =
      ∑ i : ι, ∑ j : ι, if z i ∈ Q ∧ selectedCellPartner (localCellLabels Q z) i = some j
        then mass else 0 := by
  classical
  let s := localCellLabels Q z
  have hC := card_filter_withCellPartner s
  unfold localMultipleCount
  rw [← hC]
  have hSum : ((s.filter (fun i ↦ (selectedCellPartner s i).isSome)).card : ℝ) * mass =
      ∑ i ∈ s.filter (fun i ↦ (selectedCellPartner s i).isSome), mass := by
    simp
  rw [hSum, Finset.sum_filter]
  have hUniv : (∑ i ∈ s, if (selectedCellPartner s i).isSome then mass else 0) =
      ∑ i, if i ∈ s then (if (selectedCellPartner s i).isSome then mass else 0) else 0 := by
    simpa only [Finset.filter_univ_mem] using Finset.sum_filter (s := Finset.univ) (fun i ↦ i ∈ s)
      (fun i ↦ if (selectedCellPartner s i).isSome then mass else 0)
  rw [hUniv]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  by_cases hi : z i ∈ Q
  · have hi' : i ∈ s := (mem_localCellLabels _ _ _).2 hi
    simp only [hi, hi', true_and, ite_true]
    change (if (selectedCellPartner s i).isSome then mass else 0) =
      ∑ j, if selectedCellPartner s i = some j then mass else 0
    exact (show (if (selectedCellPartner s i).isSome then mass else 0) =
      (selectedCellPartner s i).elim 0 (fun _ ↦ mass) from by cases selectedCellPartner s i <;> rfl).trans
        (sum_ite_some_eq (selectedCellPartner s i) (fun _ ↦ mass)).symm
  · have hi' : i ∉ s := (mem_localCellLabels _ _ _).not.2 hi
    simp [hi, hi']

/-- A pair selection counted through its optional partner has the same total occupied mass. -/
theorem localMultipleCount_mul_eq_sum_partnerMass {X ι : Type*} [Fintype ι] [LinearOrder ι]
    (Q : Set X) (z : ι → X) (mass : ℝ) :
    (localMultipleCount Q z : ℝ) * mass = ∑ i : ι, if z i ∈ Q then
      (selectedCellPartner (localCellLabels Q z) i).elim 0 (fun _ ↦ mass) else 0 := by
  rw [localMultipleCount_mul_eq_sum_chosen]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  by_cases hi : z i ∈ Q
  · simpa only [hi, true_and, ite_true] using
      sum_ite_some_eq (selectedCellPartner (localCellLabels Q z) i) (fun _ ↦ mass)
  · simp [hi]

/-- The pair weight for a fixed distinguished label is an integrable
configuration function whenever each candidate pair weight is integrable. -/
theorem integrable_localCellPartnerCharge {X ι : Type*} [MeasurableSpace X] [Fintype ι] [LinearOrder ι]
    {ν : Measure (ι → X)} {Q : Set X} (hQ : MeasurableSet Q) (i : ι)
    (W : ι → (ι → X) → ℝ) (hW : ∀ j, Integrable (W j) ν) :
    Integrable (fun z ↦ if z i ∈ Q then (selectedCellPartner (localCellLabels Q z) i).elim 0 (fun j ↦ W j z)
      else 0) ν := by
  classical
  let A (j : ι) := {z : ι → X | z i ∈ Q ∧ selectedCellPartner (localCellLabels Q z) i = some j}
  have hA (j : ι) : MeasurableSet (A j) := ((measurable_pi_apply i) hQ).inter
    (measurableSet_localCellPartner hQ i j)
  have hEq : (fun z ↦ if z i ∈ Q then (selectedCellPartner (localCellLabels Q z) i).elim 0 (fun j ↦ W j z)
      else 0) = fun z ↦ ∑ j, (A j).indicator (W j) z := by
    funext z
    by_cases hz : z i ∈ Q
    · rw [ite_eq_left hz, ← sum_ite_some_eq]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      simp [Set.indicator, A, hz]
    · simp [Set.indicator, A, hz]
  rw [hEq]
  exact integrable_finsetSum _ (fun j _ ↦ (hW j).indicator (hA j))

end
end BoseEinstein
