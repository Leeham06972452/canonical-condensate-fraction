import BoseEinstein.CanonicalShortProbeProfileSize
import Mathlib.GroupTheory.Perm.Centralizer

/-! Counting the physical cycle-label sets, including the fixed-point cycles. -/

namespace BoseEinstein

open Classical
open Equiv.Perm

noncomputable section

/-- The full cycle type of the closing permutation, including cycles of length one. -/
def canonicalFullCycleType {N : ℕ} (σ : Equiv.Perm (Fin N)) : Multiset ℕ :=
  (canonicalShortCycleSets σ N).val.map Finset.card

private theorem canonicalCycleLabels_eq_singleton_of_fixed {N : ℕ} (σ : Equiv.Perm (Fin N))
    {i : Fin N} (hi : σ i = i) : canonicalCycleLabels σ i = {i} := by
  ext j
  rw [mem_canonicalCycleLabels, Finset.mem_singleton]
  exact ⟨fun h ↦ (h.eq_of_left hi).symm, fun h ↦ h.symm.sameCycle σ⟩

private theorem canonicalCycleLabels_eq_support_of_nonfixed {N : ℕ} (σ : Equiv.Perm (Fin N))
    {i : Fin N} (hi : σ i ≠ i) : canonicalCycleLabels σ i = (σ.cycleOf i).support := by
  ext j
  rw [mem_canonicalCycleLabels, mem_support_cycleOf_iff' hi]

private theorem factorSupport_injOn {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Set.InjOn (fun c : Equiv.Perm (Fin N) ↦ c.support) σ.cycleFactorsFinset := by
  intro c hc d hd hEq
  obtain ⟨i, hi⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  change c.support = d.support at hEq
  exact (cycle_is_cycleOf hi hc).trans (cycle_is_cycleOf (hEq ▸ hi) hd).symm

private def fixedSingletonSets {N : ℕ} (σ : Equiv.Perm (Fin N)) : Finset (Finset (Fin N)) :=
  (Finset.univ.filter fun i ↦ σ i = i).image fun i ↦ {i}

private theorem canonicalFullCycleSets_eq_union {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    canonicalShortCycleSets σ N = fixedSingletonSets σ ∪ σ.cycleFactorsFinset.image support := by
  ext s
  constructor
  · intro hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    by_cases hi : σ i = i
    · rw [canonicalCycleLabels_eq_singleton_of_fixed σ hi]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    · rw [canonicalCycleLabels_eq_support_of_nonfixed σ hi]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨σ.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hi), rfl⟩)
  · intro hs
    obtain hs | hs := Finset.mem_union.mp hs
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rootedCycleLength_le σ i⟩,
        canonicalCycleLabels_eq_singleton_of_fixed σ (Finset.mem_filter.mp hi).2⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨i, hi⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      rw [cycle_is_cycleOf hi hc]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rootedCycleLength_le σ i⟩,
        canonicalCycleLabels_eq_support_of_nonfixed σ (mem_support.mp (mem_cycleFactorsFinset_support_le hc hi))⟩

private theorem fixedSingletonSets_disjoint {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Disjoint (fixedSingletonSets σ) (σ.cycleFactorsFinset.image support) := by
  apply Finset.disjoint_left.mpr
  intro s hs hS
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hS
  exact (mem_support.mp (mem_cycleFactorsFinset_support_le hc (he ▸ Finset.mem_singleton_self i)))
    (Finset.mem_filter.mp hi).2

/-- Exact relation between the physically counted cycles and mathlib's
cycle type, which records only cycles of length at least two. -/
theorem canonicalFullCycleType_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    canonicalFullCycleType σ = Multiset.replicate (N - σ.cycleType.sum) 1 + σ.cycleType := by
  rw [canonicalFullCycleType, canonicalFullCycleSets_eq_union,
    ← Finset.disjUnion_eq_union _ _ (fixedSingletonSets_disjoint σ)]
  change Multiset.map Finset.card ((fixedSingletonSets σ).val + (σ.cycleFactorsFinset.image support).val) = _
  rw [Multiset.map_add,
    Finset.image_val_of_injOn (factorSupport_injOn σ), Multiset.map_map, ← cycleType_def]
  congr 1
  let fixed := Finset.univ.filter fun i : Fin N ↦ σ i = i
  have hFixed : fixed.card = N - σ.cycleType.sum := by
    have h := card_fixedPoints σ
    rw [Fintype.card_fin] at h
    rw [← h, Fintype.subtype_card]
    rfl
  unfold fixedSingletonSets
  rw [Finset.image_val_of_injOn (fun _ _ _ _ h ↦ Finset.singleton_inj.mp h), Multiset.map_map]
  have hF : (Finset.card ∘ (fun i : Fin N ↦ ({i} : Finset (Fin N)))) = fun _ ↦ (1 : ℕ) := by
    ext i
    simp
  rw [hF]
  change Multiset.map (Function.const (Fin N) 1) fixed.val = _
  rw [Multiset.map_const]
  exact congrArg (fun n ↦ Multiset.replicate n 1) hFixed

theorem canonicalFullCycleType_filter_nontrivial {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (canonicalFullCycleType σ).filter (fun n ↦ 1 < n) = σ.cycleType := by
  rw [canonicalFullCycleType_eq, Multiset.filter_add]
  have hAll : ∀ n ∈ σ.cycleType, 1 < n := fun n hn ↦ one_lt_two.trans_le (Equiv.Perm.two_le_of_mem_cycleType hn)
  rw [Multiset.filter_eq_self.mpr hAll]
  have hNone : (Multiset.replicate (N - σ.cycleType.sum) 1).filter (fun n ↦ 1 < n) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro x hx
    have hx' := (Multiset.mem_replicate.mp hx).2
    omega
  rw [hNone, zero_add]

theorem canonicalFullCycleType_sum {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (canonicalFullCycleType σ).sum = N := by
  rw [canonicalFullCycleType_eq, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  exact Nat.sub_add_cancel (by simpa only [Fintype.card_fin] using sum_cycleType_le σ)

theorem canonicalFullCycleType_count_eq_collection {N : ℕ} (σ : Equiv.Perm (Fin N))
    (n : ℕ) : (canonicalFullCycleType σ).count n =
      ((canonicalShortCycleSets σ N).filter (fun s ↦ s.card = n)).card := by
  rw [canonicalFullCycleType, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  apply congrArg Multiset.card
  exact Multiset.filter_congr (fun _ _ ↦ eq_comm)

end
end BoseEinstein
