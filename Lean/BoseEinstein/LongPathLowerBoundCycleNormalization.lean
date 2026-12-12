import BoseEinstein.LongPathLowerBoundCycleSelection

/-!
# Canonical normalization of a selected cycle family

The observable for a selected label set vanishes unless the closing
permutation preserves that set. Its canonical expectation carries the
full-sector factorial and partition normalization. After deletion and
summation, only the sector partition ratio and the selected factorial remain.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private def selectedClosingTest (b : Box) {k : ℕ} (a : loopSelectedLabels b.particles k)
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (σ : {σ : Equiv.Perm (Fin b.particles) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val}) :
    CanonicalLoopSample b → ℝ≥0∞ :=
  {p : CanonicalLoopSample b | p.1 = σ.val}.indicator
    (fun p ↦ test ((loopInvariantPermutationEquiv a).symm σ).1
      (splitLoopPathSample b (loopSelectedLabelsSplit a) p.2).2)

private theorem measurable_selectedClosingTest (b : Box) {k : ℕ} (a : loopSelectedLabels b.particles k)
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (hTest : ∀ κ, Measurable (test κ))
    (σ : {σ : Equiv.Perm (Fin b.particles) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val}) :
    Measurable (selectedClosingTest b a test σ) := by
  apply ((hTest _).comp ((splitLoopPathSample b (loopSelectedLabelsSplit a)).measurable.snd.comp
    measurable_snd)).indicator
  exact measurable_fst (measurableSet_singleton σ.val)

/-- A test of the paths and permutation on a selected label set, with zero
weight when the set is not invariant under the closing permutation. -/
def canonicalSelectedLoopTest (b : Box) {k : ℕ} (a : loopSelectedLabels b.particles k)
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (p : CanonicalLoopSample b) : ℝ≥0∞ :=
  ∑ σ : {σ : Equiv.Perm (Fin b.particles) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val},
    selectedClosingTest b a test σ p

theorem measurable_canonicalSelectedLoopTest (b : Box) {k : ℕ} (a : loopSelectedLabels b.particles k)
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (hTest : ∀ κ, Measurable (test κ)) : Measurable (canonicalSelectedLoopTest b a test) :=
  Finset.measurable_sum _ (fun σ _ ↦ measurable_selectedClosingTest b a test hTest σ)

theorem canonicalSelectedLoopTest_of_preserving (b : Box) {k : ℕ} (a : loopSelectedLabels b.particles k)
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (p : CanonicalLoopSample b) (hp : ∀ i, p.1 i ∈ a.val ↔ i ∈ a.val) :
    canonicalSelectedLoopTest b a test p =
      test ((loopInvariantPermutationEquiv a).symm ⟨p.1, hp⟩).1
        (splitLoopPathSample b (loopSelectedLabelsSplit a) p.2).2 := by
  let τ : {σ : Equiv.Perm (Fin b.particles) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val} := ⟨p.1, hp⟩
  rw [canonicalSelectedLoopTest, Finset.sum_eq_single τ]
  · exact Set.indicator_of_mem (show p ∈ {q : CanonicalLoopSample b | q.1 = τ.val} from rfl) _
  · intro σ _ hσ
    exact Set.indicator_of_notMem
      (show p ∉ {q : CanonicalLoopSample b | q.1 = σ.val} from
        fun h ↦ hσ (Subtype.ext h.symm)) _
  · simp

theorem canonicalSelectedLoopTest_of_not_preserving (b : Box) {k : ℕ} (a : loopSelectedLabels b.particles k)
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (p : CanonicalLoopSample b) (hp : ¬ ∀ i, p.1 i ∈ a.val ↔ i ∈ a.val) :
    canonicalSelectedLoopTest b a test p = 0 := by
  apply Finset.sum_eq_zero
  intro σ _
  exact Set.indicator_of_notMem
    (show p ∉ {q : CanonicalLoopSample b | q.1 = σ.val} from
      fun h ↦ hp (h.symm ▸ σ.property)) _

set_option maxHeartbeats 600000 in
private theorem lintegral_selectedClosingTest (b : Box) (v : Interaction) (T : Temperature)
    {k : ℕ} (a : loopSelectedLabels b.particles k)
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (hTest : ∀ κ, Measurable (test κ))
    (σ : {σ : Equiv.Perm (Fin b.particles) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val}) :
    (∫⁻ p, selectedClosingTest b a test σ p ∂canonicalLoopMeasure b v T) =
      (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ p, test ((loopInvariantPermutationEquiv a).symm σ).1
          (splitLoopPathSample b (loopSelectedLabelsSplit a) p).2
          ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ.val := by
  classical
  let F := selectedClosingTest b a test σ
  let t := T.val⁻¹ / 2
  let τMass := fixedPermutationLoopMeasure b v t
  let g (p : LoopPathSample b) := test ((loopInvariantPermutationEquiv a).symm σ).1
    (splitLoopPathSample b (loopSelectedLabelsSplit a) p).2
  have hF : Measurable F := measurable_selectedClosingTest b a test hTest σ
  have hfac : 0 < (b.particles.factorial : ℝ) := by positivity
  change (∫⁻ p, F p ∂canonicalLoopMeasure b v T) = _ * ∫⁻ p, g p ∂τMass σ.val
  rw [canonicalLoopMeasure, lintegral_smul_measure, smul_eq_mul, permutationLoopMeasure,
    lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure,
    ENNReal.ofReal_inv_of_pos hfac, ENNReal.ofReal_natCast, ← mul_assoc]
  congr 1
  have hmap (τ : Equiv.Perm (Fin b.particles)) :
      (∫⁻ p, F p ∂(τMass τ).map (fun p ↦ (τ, p))) =
        ∫⁻ p, F (τ, p) ∂τMass τ := by
    have hpair : Measurable (fun p : LoopPathSample b ↦ (τ, p)) :=
      measurable_const.prodMk measurable_id
    exact lintegral_map hF hpair
  change (∑ τ : Equiv.Perm (Fin b.particles),
      ∫⁻ p, F p ∂(τMass τ).map (fun p ↦ (τ, p))) = ∫⁻ p, g p ∂τMass σ.val
  simp_rw [hmap]
  rw [Finset.sum_eq_single σ.val]
  · apply lintegral_congr
    intro p
    exact Set.indicator_of_mem (show (σ.val, p) ∈ {p : CanonicalLoopSample b | p.1 = σ.val} from rfl) _
  · intro τ _ hτ
    have hz (p : LoopPathSample b) : F (τ, p) = 0 :=
      Set.indicator_of_notMem (show (τ, p) ∉ {p : CanonicalLoopSample b | p.1 = σ.val} from hτ) _
    simp only [hz, lintegral_zero]
  · simp

set_option maxHeartbeats 600000 in
/-- The canonical expectation is the sum over invariant closing permutations
with its physical partition and permutation normalization. -/
theorem lintegral_canonicalSelectedLoopTest (b : Box) (v : Interaction) (T : Temperature)
    {k : ℕ} (a : loopSelectedLabels b.particles k)
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (hTest : ∀ κ, Measurable (test κ)) :
    (∫⁻ p, canonicalSelectedLoopTest b a test p ∂canonicalLoopMeasure b v T) =
      (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹ *
        ∑ σ : {σ : Equiv.Perm (Fin b.particles) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val},
          ∫⁻ p, test ((loopInvariantPermutationEquiv a).symm σ).1
              (splitLoopPathSample b (loopSelectedLabelsSplit a) p).2
            ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ.val := by
  unfold canonicalSelectedLoopTest
  rw [lintegral_finsetSum _ (fun σ _ ↦ measurable_selectedClosingTest b a test hTest σ),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ lintegral_selectedClosingTest b v T a test hTest σ

set_option maxHeartbeats 650000 in
/-- The term of the canonical expansion selecting `k` particle labels is
bounded by their free cycle integral divided by `k!`, times an upper bound
on the physical bath-to-full partition ratio. -/
theorem sum_canonicalSelectedLoopTest_le_of_partitionRatio (b : Box) (v : Interaction) (T : Temperature)
    {k : ℕ} (hk : k ≤ b.particles) (hZ : 0 < interactionPartitionFunction b v T) (gain : ℝ≥0∞)
    (hRatio : ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) ≤
      gain * ENNReal.ofReal (interactionPartitionFunction b v T))
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (hTest : ∀ κ, Measurable (test κ)) :
    (∑ a : loopSelectedLabels b.particles k,
      ∫⁻ p, canonicalSelectedLoopTest b a test p ∂canonicalLoopMeasure b v T) ≤
      gain * (k.factorial : ℝ≥0∞)⁻¹ *
        ∑ κ : Equiv.Perm (Fin k),
          ∫⁻ q, test κ q ∂freePermutationLoopMeasure (b.withParticles k) (T.val⁻¹ / 2) κ := by
  let N := b.particles
  let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
  let D : ℝ≥0∞ := N.factorial
  let d : ℝ≥0∞ := k.factorial
  let Y := ENNReal.ofReal (interactionPartitionFunction (b.withParticles (N - k)) v T)
  let Q := ∑ κ : Equiv.Perm (Fin k), ∫⁻ q, test κ q
    ∂freePermutationLoopMeasure (b.withParticles k) (T.val⁻¹ / 2) κ
  let R := ∑ a : loopSelectedLabels N k,
    ∑ σ : {σ : Equiv.Perm (Fin N) // ∀ i, σ i ∈ a.val ↔ i ∈ a.val},
      ∫⁻ p, test ((loopInvariantPermutationEquiv a).symm σ).1
          (splitLoopPathSample b (loopSelectedLabelsSplit a) p).2
        ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ.val
  have hdz : d ≠ 0 := by dsimp [d]; positivity
  have hDz : D ≠ 0 := by dsimp [D, N]; positivity
  have hz : Z ≠ 0 := (ENNReal.ofReal_pos.mpr hZ).ne'
  have hdt : d ≠ ∞ := ENNReal.natCast_ne_top _
  have hDt : D ≠ ∞ := ENNReal.natCast_ne_top _
  have hzt : Z ≠ ∞ := ENNReal.ofReal_ne_top
  have hR : d * R ≤ D * Y * Q := sum_invariantSelectedLoopTests_le_bathPartition b v T hk test hTest
  have hY : Y ≤ gain * Z := hRatio
  simp_rw [lintegral_canonicalSelectedLoopTest b v T _ test hTest]
  rw [← Finset.mul_sum]
  change Z⁻¹ * D⁻¹ * R ≤ gain * d⁻¹ * Q
  calc
    _ = (Z⁻¹ * D⁻¹) * ((d⁻¹ * d) * R) := by rw [ENNReal.inv_mul_cancel hdz hdt, one_mul]
    _ = (Z⁻¹ * D⁻¹ * d⁻¹) * (d * R) := by ac_rfl
    _ ≤ (Z⁻¹ * D⁻¹ * d⁻¹) * (D * Y * Q) := mul_le_mul' le_rfl hR
    _ ≤ (Z⁻¹ * D⁻¹ * d⁻¹) * (D * (gain * Z) * Q) :=
      mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hY) le_rfl)
    _ = ((Z⁻¹ * Z) * (D⁻¹ * D)) * (gain * d⁻¹ * Q) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hz hzt, ENNReal.inv_mul_cancel hDz hDt, one_mul, one_mul]

end
end BoseEinstein
