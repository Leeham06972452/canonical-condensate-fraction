import BoseEinstein.MarkedSegmentBlockLowerTail

/-! Finite disjoint enlarged blocks containing a fixed fraction of indicated cycle vertices. -/

namespace BoseEinstein.MarkedSegment

open MeasureTheory

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vertices reachable from `x` by at most `R` permutation steps, in either direction. -/
def cycleBlock (σ : Equiv.Perm ι) (R : ℕ) (x : ι) : Finset ι :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ)).image fun k ↦ (σ ^ k) x

omit [Fintype ι] in
theorem mem_cycleBlock {σ : Equiv.Perm ι} {R : ℕ} {x y : ι} :
    y ∈ cycleBlock σ R x ↔ ∃ k : ℤ, -(R : ℤ) ≤ k ∧ k ≤ R ∧ (σ ^ k) x = y := by
  simp only [cycleBlock, Finset.mem_image, Finset.mem_Icc, and_assoc]

omit [Fintype ι] in
theorem self_mem_cycleBlock (σ : Equiv.Perm ι) (R : ℕ) (x : ι) :
    x ∈ cycleBlock σ R x := mem_cycleBlock.mpr ⟨0, by omega, by omega, by simp⟩

omit [Fintype ι] in
theorem cycleBlock_card_le (σ : Equiv.Perm ι) (R : ℕ) (x : ι) :
    (cycleBlock σ R x).card ≤ 2 * R + 1 := by
  unfold cycleBlock
  refine Finset.card_image_le.trans_eq ?_
  rw [Int.card_Icc]
  omega

omit [Fintype ι] in
theorem cycleBlock_mono (σ : Equiv.Perm ι) {R S : ℕ} (hRS : R ≤ S) (x : ι) :
    cycleBlock σ R x ⊆ cycleBlock σ S x := by
  intro y hy
  obtain ⟨k, hk₁, hk₂, rfl⟩ := mem_cycleBlock.mp hy
  exact mem_cycleBlock.mpr ⟨k, by omega, by omega, rfl⟩

omit [Fintype ι] in
private theorem mem_cycleBlock_of_inter {σ : Equiv.Perm ι} {P : ℕ} {a b z x : ι}
    (ha : z ∈ cycleBlock σ (2 * P) a) (hb : z ∈ cycleBlock σ (2 * P) b)
    (hx : x ∈ cycleBlock σ P b) : x ∈ cycleBlock σ (5 * P) a := by
  obtain ⟨i, hi₁, hi₂, ha⟩ := mem_cycleBlock.mp ha
  obtain ⟨j, hj₁, hj₂, hb⟩ := mem_cycleBlock.mp hb
  obtain ⟨k, hk₁, hk₂, hx⟩ := mem_cycleBlock.mp hx
  refine mem_cycleBlock.mpr ⟨k + (-j + i), by omega, by omega, ?_⟩
  simp only [zpow_add, Equiv.Perm.mul_apply, ha, ← hb, zpow_neg]
  simpa using hx

omit [Fintype ι] in
private theorem cycleBlock_subset_five (σ : Equiv.Perm ι) (P : ℕ) (a : ι) :
    cycleBlock σ (5 * P) a ⊆
      Finset.univ.biUnion (fun j : Fin 5 ↦ cycleBlock σ P ((σ ^ (((j.val : ℤ) * 2 - 4) * P)) a)) := by
  intro x hx
  obtain ⟨k, hk₁, hk₂, rfl⟩ := mem_cycleBlock.mp hx
  have hFind : ∃ j : Fin 5, -(P : ℤ) ≤ k - ((j.val : ℤ) * 2 - 4) * P ∧
        k - ((j.val : ℤ) * 2 - 4) * P ≤ P := by
    by_cases h₁ : k ≤ -3 * (P : ℤ)
    · exact ⟨0, by simp; omega, by simp; omega⟩
    by_cases h₂ : k ≤ -(P : ℤ)
    · exact ⟨1, by simp; omega, by simp; omega⟩
    by_cases h₃ : k ≤ P
    · exact ⟨2, by simp; omega, by simp; omega⟩
    by_cases h₄ : k ≤ 3 * (P : ℤ)
    · exact ⟨3, by simp; omega, by simp; omega⟩
    exact ⟨4, by simp; omega, by simp; omega⟩
  obtain ⟨j, hj₁, hj₂⟩ := hFind
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, mem_cycleBlock.mpr
    ⟨_, hj₁, hj₂, by rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]⟩⟩

omit [Fintype ι] in
private theorem cycleBlock_inter_card_le_five (σ : Equiv.Perm ι) (P : ℕ) (a : ι)
    (C : Finset ι) (m : ℕ) (hmax : ∀ b, (cycleBlock σ P b ∩ C).card ≤ m) :
    (cycleBlock σ (5 * P) a ∩ C).card ≤ 5 * m := by
  let B (j : Fin 5) := cycleBlock σ P ((σ ^ (((j.val : ℤ) * 2 - 4) * P)) a) ∩ C
  have hSub : cycleBlock σ (5 * P) a ∩ C ⊆ Finset.univ.biUnion B := by
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (cycleBlock_subset_five σ P a (Finset.mem_inter.mp hx).1)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hj, (Finset.mem_inter.mp hx).2⟩⟩
  exact (Finset.card_le_card hSub).trans (Finset.card_biUnion_le.trans (by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5))) (fun j _ ↦ hmax _)))

/-- One can capture at least a fifth of any finite set of candidates in
small blocks whose doubled blocks are disjoint. The candidates may be
distributed across any number of cycles. -/
theorem exists_disjoint_cycleBlockPacking (σ : Equiv.Perm ι) (P : ℕ) (C : Finset ι) :
    ∃ S : Finset ι, ∃ indicated : ι → Finset ι,
      (∀ a ∈ S, (indicated a).Nonempty ∧ indicated a ⊆ cycleBlock σ P a ∩ C) ∧
      (S : Set ι).PairwiseDisjoint (cycleBlock σ (2 * P)) ∧
      C.card ≤ 5 * ∑ a ∈ S, (indicated a).card := by
  classical
  induction C using Finset.strongInductionOn
  · rename_i C ih
    by_cases hC : C.Nonempty
    swap
    · exact ⟨∅, fun _ ↦ ∅, by simp, by simp, by simp [Finset.not_nonempty_iff_eq_empty.mp hC]⟩
    let f (a : ι) := (cycleBlock σ P a ∩ C).card
    obtain ⟨a, _, hmax⟩ := Finset.exists_max_image Finset.univ f (hC.mono (Finset.subset_univ C))
    have hmax' (b : ι) : f b ≤ f a := hmax b (Finset.mem_univ _)
    let I := cycleBlock σ P a ∩ C
    have hI : I.Nonempty := by
      obtain ⟨x, hx⟩ := hC
      have hf : 0 < f x := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨self_mem_cycleBlock σ P x, hx⟩⟩
      exact Finset.card_pos.mp (hf.trans_le (hmax' x))
    let C' := C \ cycleBlock σ (5 * P) a
    have hsub : C' ⊂ C := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      obtain ⟨x, hx⟩ := hI
      have hx₁ := (Finset.mem_inter.mp hx).1
      have hx₂ := (Finset.mem_inter.mp hx).2
      intro he
      have hx' : x ∈ C' := he ▸ hx₂
      exact (Finset.mem_sdiff.mp hx').2 (cycleBlock_mono σ (show P ≤ 5 * P by omega) a hx₁)
    obtain ⟨S, O, hO, hDis, hCov⟩ := ih C' hsub
    have hSeparate (b : ι) (hb : b ∈ S) : Disjoint (cycleBlock σ (2 * P) a) (cycleBlock σ (2 * P) b) := by
      rw [Finset.disjoint_left]
      intro z hza hzb
      obtain ⟨x, hx⟩ := (hO b hb).1
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp ((hO b hb).2 hx)
      exact (Finset.mem_sdiff.mp hx₂).2 (mem_cycleBlock_of_inter hza hzb hx₁)
    have ha : a ∉ S := fun h ↦ Finset.disjoint_left.mp (hSeparate a h)
      (self_mem_cycleBlock σ _ a) (self_mem_cycleBlock σ _ a)
    let O' (b : ι) := if b = a then I else O b
    refine ⟨insert a S, O', ?_, ?_, ?_⟩
    · intro b hb
      obtain rfl | hb := Finset.mem_insert.mp hb
      · simpa only [O', ite_true] using And.intro hI (Finset.Subset.refl I)
      · have hba : b ≠ a := fun he ↦ ha (he ▸ hb)
        obtain ⟨hONonempty, hOSub⟩ := hO b hb
        dsimp only [O']
        rw [ite_eq_right hba]
        refine ⟨hONonempty, hOSub.trans ?_⟩
        intro x hx
        obtain ⟨hBlock, hCandidate⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨hBlock, Finset.sdiff_subset hCandidate⟩
    · intro b hb c hc hbc
      change b ∈ insert a S at hb
      change c ∈ insert a S at hc
      by_cases hba : b = a
      · subst b
        exact hSeparate c ((Finset.mem_insert.mp hc).resolve_left hbc.symm)
      have hb' := (Finset.mem_insert.mp hb).resolve_left hba
      by_cases hca : c = a
      · subst c
        exact (hSeparate b hb').symm
      exact hDis hb' ((Finset.mem_insert.mp hc).resolve_left hca) hbc
    · have hLoss : (cycleBlock σ (5 * P) a ∩ C).card ≤ 5 * I.card :=
        cycleBlock_inter_card_le_five σ P a C _ hmax'
      have hDecomp : C.card = C'.card + (cycleBlock σ (5 * P) a ∩ C).card := by
        dsimp only [C']
        rw [Finset.card_sdiff]
        exact (Nat.sub_add_cancel (Finset.card_le_card Finset.inter_subset_right)).symm
      rw [Finset.sum_insert ha]
      have hOld : (∑ b ∈ S, (O' b).card) = ∑ b ∈ S, (O b).card := by
        apply Finset.sum_congr rfl
        intro b hb
        simp only [O', ite_eq_right (fun he : b = a ↦ ha (he ▸ hb))]
      rw [hOld]
      simp only [O', ite_true]
      omega

omit [Fintype ι] in
/-- A positive or negative exclusion step of an indicated center stays
inside its enlarged block and avoids the center on a cycle with no short return. -/
theorem cycleBlock_exclusion_window (σ : Equiv.Perm ι) (P : ℕ) {a x : ι}
    (hx : x ∈ cycleBlock σ P a) {k : ℕ} (hk : 0 < k) (hkP : k ≤ P)
    (hreturn : (σ ^ k) x ≠ x) :
    (σ ^ k) x ∈ (cycleBlock σ (2 * P) a).erase x ∧
      (σ⁻¹ ^ k) x ∈ (cycleBlock σ (2 * P) a).erase x := by
  obtain ⟨j, hj₁, hj₂, rfl⟩ := mem_cycleBlock.mp hx
  refine ⟨Finset.mem_erase.mpr ⟨hreturn, ?_⟩, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
  · exact mem_cycleBlock.mpr ⟨(k : ℤ) + j, by omega, by omega, by
      rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast]⟩
  · intro he
    apply hreturn
    have hInv : σ⁻¹ ^ k = (σ ^ k)⁻¹ := inv_pow _ _
    rw [hInv] at he
    have h := congrArg (σ ^ k) he
    exact h.symm.trans (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])
  · exact mem_cycleBlock.mpr ⟨-(k : ℤ) + j, by omega, by omega, by
      rw [zpow_add, Equiv.Perm.mul_apply, zpow_neg, zpow_natCast, inv_pow]⟩

end
end BoseEinstein.MarkedSegment
