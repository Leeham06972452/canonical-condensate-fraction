import BoseEinstein.LongPathLowerBoundCycleDeletion

/-!
# Reindexing the selected-cycle terms

For fixed selected labels, a permutation preserving the selected labels
has exactly one pair of bath and selected permutations. This reindexing
identifies the sum over physical closing permutations with the sum used
in the cycle-deletion bound.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem image_loopSelectedLabelsSplit_inr {N k : ℕ} (a : loopSelectedLabels N k) :
    Finset.univ.image (fun i : Fin k ↦ loopSelectedLabelsSplit a (.inr i)) = a.val := by
  have hinj : Function.Injective (fun i : Fin k ↦ loopSelectedLabelsSplit a (.inr i)) :=
    (loopSelectedLabelsSplit a).injective.comp Sum.inr_injective
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact loopSelectedLabelsSplit_inr_mem a j
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      (Finset.mem_powersetCard.mp a.property).2]

private theorem selected_iff_exists_inr {N k : ℕ} (a : loopSelectedLabels N k) (i : Fin N) :
    i ∈ a.val ↔ ∃ j : Fin k, i = loopSelectedLabelsSplit a (.inr j) := by
  rw [← image_loopSelectedLabelsSplit_inr a]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

private theorem not_selected_iff_exists_inl {N k : ℕ} (a : loopSelectedLabels N k) (i : Fin N) :
    i ∉ a.val ↔ ∃ j : Fin (N - k), i = loopSelectedLabelsSplit a (.inl j) := by
  let E := loopSelectedLabelsSplit a
  constructor
  · intro hi
    obtain ⟨j, rfl⟩ := E.surjective i
    cases j with
    | inl j => exact ⟨j, rfl⟩
    | inr j => exact False.elim (hi (loopSelectedLabelsSplit_inr_mem a j))
  · rintro ⟨j, rfl⟩ hi
    obtain ⟨l, hl⟩ := (selected_iff_exists_inr a _).mp hi
    exact Sum.inl_ne_inr (E.injective hl)

private theorem loopPermutationOfBlocks_preserves_selected {N k : ℕ} (a : loopSelectedLabels N k)
    (τ : Equiv.Perm (Fin (N - k))) (κ : Equiv.Perm (Fin k)) (i : Fin N) :
    loopPermutationOfBlocks (loopSelectedLabelsSplit a) τ κ i ∈ a.val ↔ i ∈ a.val := by
  let E := loopSelectedLabelsSplit a
  obtain ⟨j, rfl⟩ := E.surjective i
  cases j with
  | inl j =>
    rw [loopPermutationOfBlocks_apply_inl]
    exact iff_of_false ((not_selected_iff_exists_inl a _).mpr ⟨τ j, rfl⟩)
      ((not_selected_iff_exists_inl a _).mpr ⟨j, rfl⟩)
  | inr j =>
    rw [loopPermutationOfBlocks_apply_inr]
    exact iff_of_true (loopSelectedLabelsSplit_inr_mem a (κ j)) (loopSelectedLabelsSplit_inr_mem a j)

theorem loopPermutationOfBlocks_injective {N m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N) :
    Function.Injective (fun p : Equiv.Perm (Fin k) × Equiv.Perm (Fin m) ↦
      loopPermutationOfBlocks e p.2 p.1) := by
  intro p q h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have h' : e (.inr (p.1 i)) = e (.inr (q.1 i)) := by
      simpa only [loopPermutationOfBlocks_apply_inr] using
        congrArg (fun σ : Equiv.Perm (Fin N) ↦ σ (e (.inr i))) h
    exact Sum.inr_injective (e.injective h')
  · apply Equiv.ext
    intro i
    have h' : e (.inl (p.2 i)) = e (.inl (q.2 i)) := by
      simpa only [loopPermutationOfBlocks_apply_inl] using
        congrArg (fun σ : Equiv.Perm (Fin N) ↦ σ (e (.inl i))) h
    exact Sum.inl_injective (e.injective h')

private theorem exists_loopPermutationOfBlocks {N k : ℕ} (a : loopSelectedLabels N k)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, σ i ∈ a.val ↔ i ∈ a.val) :
    ∃ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin (N - k)),
      loopPermutationOfBlocks (loopSelectedLabelsSplit a) p.2 p.1 = σ := by
  let E := loopSelectedLabelsSplit a
  have hB (i : Fin (N - k)) : ∃ j : Fin (N - k), σ (E (.inl i)) = E (.inl j) := by
    apply (not_selected_iff_exists_inl a _).mp
    exact fun h ↦ (not_selected_iff_exists_inl a _).mpr ⟨i, rfl⟩ ((hσ _).mp h)
  have hC (i : Fin k) : ∃ j : Fin k, σ (E (.inr i)) = E (.inr j) := by
    apply (selected_iff_exists_inr a _).mp
    exact (hσ _).mpr (loopSelectedLabelsSplit_inr_mem a i)
  let τFun (i : Fin (N - k)) := Classical.choose (hB i)
  let κFun (i : Fin k) := Classical.choose (hC i)
  have hτ : Function.Injective τFun := by
    intro i j h
    apply Sum.inl_injective
    apply E.injective
    apply σ.injective
    exact (Classical.choose_spec (hB i)).trans
      ((congrArg (fun l ↦ E (.inl l)) h).trans (Classical.choose_spec (hB j)).symm)
  have hκ : Function.Injective κFun := by
    intro i j h
    apply Sum.inr_injective
    apply E.injective
    apply σ.injective
    exact (Classical.choose_spec (hC i)).trans
      ((congrArg (fun l ↦ E (.inr l)) h).trans (Classical.choose_spec (hC j)).symm)
  let τ := Equiv.ofBijective τFun ⟨hτ, Finite.surjective_of_injective hτ⟩
  let κ := Equiv.ofBijective κFun ⟨hκ, Finite.surjective_of_injective hκ⟩
  refine ⟨(κ, τ), Equiv.ext fun i ↦ ?_⟩
  obtain ⟨j, rfl⟩ := E.surjective i
  cases j with
  | inl j =>
    rw [loopPermutationOfBlocks_apply_inl]
    exact (Classical.choose_spec (hB j)).symm
  | inr j =>
    rw [loopPermutationOfBlocks_apply_inr]
    exact (Classical.choose_spec (hC j)).symm

/-- Each preserving closing permutation occurs exactly once when the
permutations on the selected labels and the bath are enumerated. -/
def loopInvariantPermutationEquiv {N k : ℕ} (a : loopSelectedLabels N k) :
    Equiv.Perm (Fin k) × Equiv.Perm (Fin (N - k)) ≃
      {σ : Equiv.Perm (Fin N) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val} := by
  refine Equiv.ofBijective (fun p ↦ ⟨loopPermutationOfBlocks (loopSelectedLabelsSplit a) p.2 p.1,
    loopPermutationOfBlocks_preserves_selected a p.2 p.1⟩) ⟨?_, ?_⟩
  · intro p q h
    exact loopPermutationOfBlocks_injective (loopSelectedLabelsSplit a) (congrArg Subtype.val h)
  · intro σ
    obtain ⟨p, hp⟩ := exists_loopPermutationOfBlocks a σ.val σ.property
    exact ⟨p, Subtype.ext hp⟩

@[simp]
theorem loopInvariantPermutationEquiv_apply_val {N k : ℕ} (a : loopSelectedLabels N k)
    (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin (N - k))) :
    (loopInvariantPermutationEquiv a p).val = loopPermutationOfBlocks (loopSelectedLabelsSplit a) p.2 p.1 :=
  rfl

theorem sum_loopInvariantPermutations {M : Type*} [AddCommMonoid M] {N k : ℕ}
    (a : loopSelectedLabels N k) (f : Equiv.Perm (Fin N) → Equiv.Perm (Fin k) → M) :
    (∑ σ : {σ : Equiv.Perm (Fin N) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val},
      f σ.val ((loopInvariantPermutationEquiv a).symm σ).1) =
      ∑ κ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin (N - k)),
        f (loopPermutationOfBlocks (loopSelectedLabelsSplit a) τ κ) κ := by
  let E := loopInvariantPermutationEquiv a
  calc
    _ = ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin (N - k)), f (E q).val (E.symm (E q)).1 :=
      (E.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [E, Equiv.symm_apply_apply, loopInvariantPermutationEquiv_apply_val]

set_option maxHeartbeats 650000 in
/-- This is the cycle-deletion bound written as a sum over the physical
closing permutations and their invariant selected-label sets. -/
theorem sum_invariantSelectedLoopTests_le_bathPartition (b : Box) (v : Interaction) (T : Temperature)
    {k : ℕ} (hk : k ≤ b.particles)
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (hTest : ∀ κ, Measurable (test κ)) :
    (k.factorial : ℝ≥0∞) *
      (∑ a : loopSelectedLabels b.particles k,
        ∑ σ : {σ : Equiv.Perm (Fin b.particles) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val},
          ∫⁻ p, test ((loopInvariantPermutationEquiv a).symm σ).1
              (splitLoopPathSample b (loopSelectedLabelsSplit a) p).2
            ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ.val) ≤
    (b.particles.factorial : ℝ≥0∞) *
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) *
        ∑ κ : Equiv.Perm (Fin k),
          ∫⁻ q, test κ q ∂freePermutationLoopMeasure (b.withParticles k) (T.val⁻¹ / 2) κ := by
  classical
  have h (a : loopSelectedLabels b.particles k) :
      (∑ σ : {σ : Equiv.Perm (Fin b.particles) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val},
          ∫⁻ p, test ((loopInvariantPermutationEquiv a).symm σ).1
              (splitLoopPathSample b (loopSelectedLabelsSplit a) p).2
            ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ.val) =
        ∑ κ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin (b.particles - k)),
          ∫⁻ p, test κ (splitLoopPathSample b (loopSelectedLabelsSplit a) p).2
            ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2)
              (loopPermutationOfBlocks (loopSelectedLabelsSplit a) τ κ) :=
    sum_loopInvariantPermutations a (fun σ κ ↦
      ∫⁻ p, test κ (splitLoopPathSample b (loopSelectedLabelsSplit a) p).2
        ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ)
  simp_rw [h]
  exact sum_selectedLoopTests_le_bathPartition b v T hk test hTest

end
end BoseEinstein
