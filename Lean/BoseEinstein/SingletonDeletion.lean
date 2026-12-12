import BoseEinstein.SingletonFactorization
import BoseEinstein.SingletonPermutation
import BoseEinstein.FiniteCycleInsertion

/-!
# The canonical singleton insertion and deletion identity

The marked deletion sum runs over every fixed label. For each label,
the permutation on the remaining bath is uniquely determined. The
number of labels cancels the adjacent-sector factorial ratio.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal Nat

noncomputable section

/-- The marked bath and inserted path obtained by splitting the fixed label. -/
def singletonDeletionMark (b : Box) (m : ℕ) (i : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) (p : LoopPathSample (b.withParticles (m + 1))) :
    CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles 1) :=
  let q := splitLoopPathSample (b.withParticles (m + 1)) (singletonLabelSplit i) p
  ((τ, q.1), q.2)

theorem measurable_singletonDeletionMark (b : Box) (m : ℕ) (i : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)) : Measurable (singletonDeletionMark b m i τ) := by
  let E := splitLoopPathSample (b.withParticles (m + 1)) (singletonLabelSplit i)
  exact (measurable_const.prodMk E.measurable.fst).prodMk E.measurable.snd

/-- Sum a test over the deletions of a singleton from a closed path sample. -/
def singletonDeletionSum (b : Box) (m : ℕ)
    (Φ : CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles 1) → ℝ≥0∞)
    (p : CanonicalLoopSample (b.withParticles (m + 1))) : ℝ≥0∞ :=
  ∑ i : Fin (m + 1), ∑ τ : Equiv.Perm (Fin m),
    if p.1 = adjoinSingletonPermutation i τ then Φ (singletonDeletionMark b m i τ p.2) else 0

theorem measurable_singletonDeletionSum (b : Box) (m : ℕ)
    {Φ : CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles 1) → ℝ≥0∞}
    (hΦ : Measurable Φ) : Measurable (singletonDeletionSum b m Φ) := by
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro τ _
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (hΦ.comp ((measurable_singletonDeletionMark b m i τ).comp measurable_snd)) measurable_const

theorem singletonDeletionSum_mono_on_marks (b : Box) (m : ℕ)
    {Φ Ψ : CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles 1) → ℝ≥0∞}
    (p : CanonicalLoopSample (b.withParticles (m + 1)))
    (h : ∀ i τ, p.1 = adjoinSingletonPermutation i τ →
      Φ (singletonDeletionMark b m i τ p.2) ≤ Ψ (singletonDeletionMark b m i τ p.2)) :
    singletonDeletionSum b m Φ p ≤ singletonDeletionSum b m Ψ p := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro τ _
  split_ifs with he
  · exact h i τ he
  · exact le_rfl

theorem singletonDeletionSum_eq_count_mul (b : Box) (m : ℕ)
    {Φ : CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles 1) → ℝ≥0∞}
    (p : CanonicalLoopSample (b.withParticles (m + 1))) (c : ℝ≥0∞)
    (hΦ : ∀ i τ, p.1 = adjoinSingletonPermutation i τ → Φ (singletonDeletionMark b m i τ p.2) = c) :
    singletonDeletionSum b m Φ p = (singletonCount p.1 : ℝ≥0∞) * c := by
  have h (i : Fin (m + 1)) :
      (∑ τ : Equiv.Perm (Fin m),
        if p.1 = adjoinSingletonPermutation i τ then Φ (singletonDeletionMark b m i τ p.2) else 0) =
        if p.1 i = i then c else 0 := by
    by_cases hi : p.1 i = i
    · obtain ⟨τ, hτ⟩ := exists_adjoinSingletonPermutation i p.1 hi
      rw [Finset.sum_eq_single τ, ite_eq_left hτ.symm, hΦ i τ hτ.symm, ite_eq_left hi]
      · intro υ _ hne
        have hneq : p.1 ≠ adjoinSingletonPermutation i υ :=
          fun hv ↦ hne (adjoinSingletonPermutation_injective i (hv.symm.trans hτ.symm))
        rw [ite_eq_right hneq]
      · simp
    · rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro τ _
      have hneq : p.1 ≠ adjoinSingletonPermutation i τ := by
        intro he
        apply hi
        rw [he, adjoinSingletonPermutation_fixed]
      rw [ite_eq_right hneq]
  unfold singletonDeletionSum singletonCount
  simp_rw [h, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
private theorem lintegral_singletonDeletionMark (b : Box) (w : BoundedRepulsion)
    (t : ℝ) (m : ℕ) (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    {Φ : CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles 1) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    (∫⁻ p, Φ (singletonDeletionMark b m i τ p)
      ∂fixedPermutationLoopMeasure (b.withParticles (m + 1)) (.bounded w) t
        (adjoinSingletonPermutation i τ)) =
      ∫⁻ p, ∫⁻ η, singletonCrossWeight (b.withParticles m) w t (τ, p) η * Φ ((τ, p), η)
        ∂freeSingletonLoopMeasure b t ∂fixedPermutationLoopMeasure (b.withParticles m) (.bounded w) t τ := by
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let C := b.withParticles 1
  let Q := LoopPathSample A × LoopPathSample C
  let σ := adjoinSingletonPermutation i τ
  let e := singletonLabelSplit i
  let E := splitLoopPathSample B e
  let μ := fixedPermutationLoopMeasure A (.bounded w) t τ
  let ν := freeSingletonLoopMeasure b t
  let H (q : Q) : CanonicalLoopSample A × LoopPathSample C := ((τ, q.1), q.2)
  let W (q : Q) := singletonCrossWeight A w t (τ, q.1) q.2
  have hH : Measurable H := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  let W' (q : CanonicalLoopSample A × LoopPathSample C) := singletonCrossWeight A w t q.1 q.2
  have hW' : Measurable W' := measurable_singletonCrossWeight A w t
  have hW : Measurable W := by
    change Measurable (W' ∘ H)
    exact hW'.comp hH
  have hP : Measurable (Φ ∘ H) := hΦ.comp hH
  have hb (j : Fin m) : σ (e (.inl j)) = e (.inl (τ j)) := adjoinSingletonPermutation_bath i τ j
  have hc : σ (e (.inr 0)) = e (.inr 0) := by
    simp only [e, σ, singletonLabelSplit_inr, adjoinSingletonPermutation_fixed]
  have hMap : (fixedPermutationLoopMeasure B (.bounded w) t σ).map E = (μ.prod ν).withDensity W :=
    map_fixedPermutationLoopMeasure_split_singleton B w t e σ τ hb hc
  change (∫⁻ p, (Φ ∘ H) (E p) ∂fixedPermutationLoopMeasure B (.bounded w) t σ) = _
  rw [← lintegral_map hP E.measurable, hMap,
    lintegral_withDensity_eq_lintegral_mul _ hW hP, lintegral_prod _ (hW.mul hP).aemeasurable]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The canonical marked singleton identity follows from the fixed-permutation identities. -/
theorem singletonDeletion_expectation_of_fixedPermutation (b : Box) (v : Interaction)
    (T : Temperature) (m : ℕ)
    (hZ₁ : 0 < interactionPartitionFunction (b.withParticles m) v T)
    (hZ₂ : 0 < interactionPartitionFunction (b.withParticles (m + 1)) v T)
    {Φ : CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles 1) → ℝ≥0∞}
    {G : CanonicalLoopSample (b.withParticles m) → ℝ≥0∞} (hΦ : Measurable Φ) (hG : Measurable G)
    (hFactor : ∀ (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)),
      (∫⁻ p, Φ (singletonDeletionMark b m i τ p)
        ∂fixedPermutationLoopMeasure (b.withParticles (m + 1)) v (T.val⁻¹ / 2)
          (adjoinSingletonPermutation i τ)) =
      ∫⁻ p, G (τ, p) ∂fixedPermutationLoopMeasure (b.withParticles m) v (T.val⁻¹ / 2) τ) :
    ENNReal.ofReal (interactionPartitionFunction (b.withParticles (m + 1)) v T) *
      (∫⁻ p, singletonDeletionSum b m Φ p ∂canonicalLoopMeasure (b.withParticles (m + 1)) v T) =
    ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) v T) *
      (∫⁻ p, G p ∂canonicalLoopMeasure (b.withParticles m) v T) := by
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let t := T.val⁻¹ / 2
  let D := singletonDeletionSum b m Φ
  let Z₁ := ENNReal.ofReal (interactionPartitionFunction A v T)
  let Z₂ := ENNReal.ofReal (interactionPartitionFunction B v T)
  let F₁ (τ : Equiv.Perm (Fin m)) := fixedPermutationLoopMeasure A v t τ
  let F₂ (σ : Equiv.Perm (Fin (m + 1))) := fixedPermutationLoopMeasure B v t σ
  let K := ((m + 1).factorial : ℝ≥0∞)
  have hK₀ : K ≠ 0 := by
    change ((m + 1).factorial : ℝ≥0∞) ≠ 0
    exact_mod_cast Nat.factorial_ne_zero (m + 1)
  have hKt : K ≠ ∞ := ENNReal.natCast_ne_top _
  have hK : (↑(m + 1) : ℝ≥0∞) * (m.factorial : ℝ≥0∞) = K := by
    change ((m + 1 : ℕ) : ℝ≥0∞) * (m.factorial : ℝ≥0∞) = ((m + 1).factorial : ℝ≥0∞)
    exact_mod_cast (Nat.factorial_succ m).symm
  have hD : Measurable D := measurable_singletonDeletionSum b m hΦ
  let H (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (σ : Equiv.Perm (Fin (m + 1))) :=
    if σ = adjoinSingletonPermutation i τ then
      ∫⁻ p, Φ (singletonDeletionMark b m i τ p) ∂F₂ σ else 0
  have he (σ : Equiv.Perm (Fin (m + 1))) :
      (∫⁻ p, D (σ, p) ∂F₂ σ) = ∑ i, ∑ τ, H i τ σ := by
    let f (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (p : LoopPathSample B) :=
      if σ = adjoinSingletonPermutation i τ then Φ (singletonDeletionMark b m i τ p) else 0
    have hf (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) : Measurable (f i τ) := by
      by_cases heq : σ = adjoinSingletonPermutation i τ
      · have hMark : Measurable (fun p : LoopPathSample B ↦ Φ (singletonDeletionMark b m i τ p)) :=
          hΦ.comp (measurable_singletonDeletionMark b m i τ)
        simpa only [f, ite_eq_left heq] using hMark
      · simpa only [f, ite_eq_right heq] using (measurable_const : Measurable (fun _ : LoopPathSample B ↦ (0 : ℝ≥0∞)))
    change (∫⁻ p, ∑ i, ∑ τ, f i τ p ∂F₂ σ) = _
    rw [lintegral_finsetSum _ (fun i _ ↦ Finset.measurable_sum _ (fun τ _ ↦ hf i τ))]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [lintegral_finsetSum _ (fun τ _ ↦ hf i τ)]
    refine Finset.sum_congr rfl (fun τ _ ↦ ?_)
    by_cases heq : σ = adjoinSingletonPermutation i τ <;> simp [f, H, heq]
  have he' (i : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
      (∑ σ, H i τ σ) = ∫⁻ p, G (τ, p) ∂F₁ τ := by
    rw [Finset.sum_eq_single (adjoinSingletonPermutation i τ)]
    · simpa only [H, ite_eq_left rfl] using hFactor i τ
    · intro σ _ hne
      simp only [H, ite_eq_right hne]
    · simp
  change Z₂ * (∫⁻ p, D p ∂canonicalLoopMeasure B v T) =
    Z₁ * (∫⁻ p, G p ∂canonicalLoopMeasure A v T)
  apply (ENNReal.mul_right_inj hK₀ hKt).mp
  calc
    _ = ∑ σ, ∫⁻ p, D (σ, p) ∂F₂ σ := factorial_partition_mul_lintegral_canonicalLoopMeasure B v T hZ₂ hD
    _ = ∑ σ, ∑ i, ∑ τ, H i τ σ := Finset.sum_congr rfl (fun σ _ ↦ he σ)
    _ = ∑ i, ∑ τ, ∑ σ, H i τ σ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
    _ = ∑ _i : Fin (m + 1), ∑ τ, ∫⁻ p, G (τ, p) ∂F₁ τ := by simp only [he']
    _ = (↑(m + 1) : ℝ≥0∞) * ((m.factorial : ℝ≥0∞) *
          (Z₁ * ∫⁻ p, G p ∂canonicalLoopMeasure A v T)) := by
      have hSum : (m.factorial : ℝ≥0∞) * (Z₁ * ∫⁻ p, G p ∂canonicalLoopMeasure A v T) =
          ∑ τ, ∫⁻ p, G (τ, p) ∂F₁ τ := factorial_partition_mul_lintegral_canonicalLoopMeasure A v T hZ₁ hG
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hSum]
    _ = _ := by rw [← mul_assoc, hK]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Exact canonical expectation for insertion and deletion of a singleton. -/
theorem singletonDeletion_expectation (b : Box) (w : BoundedRepulsion) (T : Temperature) (m : ℕ)
    {Φ : CanonicalLoopSample (b.withParticles m) × LoopPathSample (b.withParticles 1) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ENNReal.ofReal (interactionPartitionFunction (b.withParticles (m + 1)) (.bounded w) T) *
      (∫⁻ p, singletonDeletionSum b m Φ p ∂canonicalLoopMeasure (b.withParticles (m + 1)) (.bounded w) T) =
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) (.bounded w) T) *
        (∫⁻ p, ∫⁻ η, singletonCrossWeight (b.withParticles m) w (T.val⁻¹ / 2) p η * Φ (p, η)
          ∂freeSingletonLoopMeasure b (T.val⁻¹ / 2) ∂canonicalLoopMeasure (b.withParticles m) (.bounded w) T) := by
  let A := b.withParticles m
  let B := b.withParticles (m + 1)
  let t := T.val⁻¹ / 2
  let G (p : CanonicalLoopSample A) :=
    ∫⁻ η, singletonCrossWeight A w t p η * Φ (p, η) ∂freeSingletonLoopMeasure b t
  have hG : Measurable G := ((measurable_singletonCrossWeight A w t).mul hΦ).lintegral_prod_right'
  exact singletonDeletion_expectation_of_fixedPermutation b (.bounded w) T m
    (boundedPartitionFunction_pos A w T) (boundedPartitionFunction_pos B w T) hΦ hG
    (fun i τ ↦ lintegral_singletonDeletionMark b w t m i τ hΦ)

end
end BoseEinstein
