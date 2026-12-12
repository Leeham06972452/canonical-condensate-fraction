import BoseEinstein.LongPathLowerBoundCycleDeletion

/-!
# Deleting selected closed cycles in the presence of a repulsive field

After splitting the bath coordinates from the selected cycles, keep the
bath field weight and drop the field on the deleted cycles. This preserves
the perturbed bath partition function in the deletion bound.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Deletion separates the field-weighted bath from the free cycle test. -/
theorem longProbe_lintegral_weightedLoopDeletion_le (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i)))
    (fullWeight : LoopPathSample b → ℝ≥0∞)
    (bathWeight : LoopPathSample (b.withParticles m) → ℝ≥0∞) (hBath : Measurable bathWeight)
    (hweight : ∀ p, fullWeight p ≤ bathWeight (splitLoopPathSample b e p).1)
    (test : LoopPathSample (b.withParticles k) → ℝ≥0∞) (hTest : Measurable test) :
    (∫⁻ p, fullWeight p * test (splitLoopPathSample b e p).2 ∂fixedPermutationLoopMeasure b v t σ) ≤
      (∫⁻ p, bathWeight p ∂fixedPermutationLoopMeasure (b.withParticles m) v t τ) *
        (∫⁻ q, test q ∂freePermutationLoopMeasure (b.withParticles k) t κ) := by
  let E := splitLoopPathSample b e
  let μ := fixedPermutationLoopMeasure b v t σ
  let bath := fixedPermutationLoopMeasure (b.withParticles m) v t τ
  let free := freePermutationLoopMeasure (b.withParticles k) t κ
  let joint (p : LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles k)) :=
    bathWeight p.1 * test p.2
  have hJoint : Measurable joint := (hBath.comp measurable_fst).mul (hTest.comp measurable_snd)
  let _ := sfinite_loopPathReference (b.withParticles k)
  let _ : SFinite free := by dsimp [free, freePermutationLoopMeasure]; infer_instance
  calc
    _ ≤ ∫⁻ p, joint (E p) ∂μ := lintegral_mono (fun p ↦ mul_le_mul' (hweight p) le_rfl)
    _ = ∫⁻ p, joint p ∂μ.map E := (lintegral_map hJoint E.measurable).symm
    _ ≤ ∫⁻ p, joint p ∂bath.prod free := lintegral_mono'
      (map_fixedPermutationLoopMeasure_le_bath_prod_free b v ht e σ τ κ hb hc) (fun _ ↦ le_rfl)
    _ = _ := by
      rw [lintegral_prod _ hJoint.aemeasurable]
      simp_rw [joint, lintegral_const_mul _ hTest]
      exact lintegral_mul_const _ hBath

/-- The path partition function obtained by reweighting every closing
permutation by the corresponding external field action. -/
def longProbe_weightedPathPartition (b : Box) (v : Interaction) (T : Temperature)
    (weight : Equiv.Perm (Fin b.particles) → LoopPathSample b → ℝ≥0∞) : ℝ≥0∞ :=
  (b.particles.factorial : ℝ≥0∞)⁻¹ *
    ∑ σ, ∫⁻ p, weight σ p ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ

set_option maxHeartbeats 550000 in
/-- Summing the field-weighted deletion over the removed labels and both
closing permutations leaves the perturbed partition function of the bath. -/
theorem longProbe_sum_weightedLoopDeletions_le (b : Box) (v : Interaction) (T : Temperature)
    {k : ℕ} (hk : k ≤ b.particles)
    (weight : Equiv.Perm (Fin b.particles) → LoopPathSample b → ℝ≥0∞)
    (bathWeight : Equiv.Perm (Fin (b.particles - k)) → LoopPathSample (b.withParticles (b.particles - k)) → ℝ≥0∞)
    (hBath : ∀ τ, Measurable (bathWeight τ))
    (hweight : ∀ (a : loopSelectedLabels b.particles k) (τ : Equiv.Perm (Fin (b.particles - k)))
      (κ : Equiv.Perm (Fin k)) p,
      weight (loopPermutationOfBlocks (loopSelectedLabelsSplit a) τ κ) p ≤
        bathWeight τ (splitLoopPathSample b (loopSelectedLabelsSplit a) p).1)
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (hTest : ∀ κ, Measurable (test κ)) :
    (k.factorial : ℝ≥0∞) *
      (∑ a : loopSelectedLabels b.particles k, ∑ κ : Equiv.Perm (Fin k),
        ∑ τ : Equiv.Perm (Fin (b.particles - k)),
          ∫⁻ p, weight (loopPermutationOfBlocks (loopSelectedLabelsSplit a) τ κ) p *
            test κ (splitLoopPathSample b (loopSelectedLabelsSplit a) p).2
            ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2)
              (loopPermutationOfBlocks (loopSelectedLabelsSplit a) τ κ)) ≤
    (b.particles.factorial : ℝ≥0∞) *
      longProbe_weightedPathPartition (b.withParticles (b.particles - k)) v T bathWeight *
      ∑ κ : Equiv.Perm (Fin k),
        ∫⁻ q, test κ q ∂freePermutationLoopMeasure (b.withParticles k) (T.val⁻¹ / 2) κ := by
  classical
  let m := b.particles - k
  let t := T.val⁻¹ / 2
  let A := b.withParticles m
  let B := b.withParticles k
  let S (τ : Equiv.Perm (Fin m)) := ∫⁻ p, bathWeight τ p ∂fixedPermutationLoopMeasure A v t τ
  let V (κ : Equiv.Perm (Fin k)) := ∫⁻ q, test κ q ∂freePermutationLoopMeasure B t κ
  let Z := longProbe_weightedPathPartition A v T bathWeight
  have ht : 0 ≤ t := div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num)
  have hZ : (∑ τ, S τ) = (m.factorial : ℝ≥0∞) * Z := by
    have hfac : (m.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    dsimp only [Z, longProbe_weightedPathPartition]
    change _ = (m.factorial : ℝ≥0∞) * ((m.factorial : ℝ≥0∞)⁻¹ * ∑ τ, S τ)
    rw [← mul_assoc, ENNReal.mul_inv_cancel hfac (ENNReal.natCast_ne_top _), one_mul]
  have hCard : Fintype.card (loopSelectedLabels b.particles k) = b.particles.choose k := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hFac : ((b.particles.choose k : ℕ) : ℝ≥0∞) * (k.factorial : ℝ≥0∞) * (m.factorial : ℝ≥0∞) =
      (b.particles.factorial : ℝ≥0∞) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  calc
    _ ≤ (k.factorial : ℝ≥0∞) * ∑ _a : loopSelectedLabels b.particles k,
        ∑ κ, ∑ τ, S τ * V κ := by
      apply mul_le_mul' le_rfl
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro κ _
      apply Finset.sum_le_sum
      intro τ _
      let e := loopSelectedLabelsSplit a
      exact longProbe_lintegral_weightedLoopDeletion_le b v ht e
        (loopPermutationOfBlocks e τ κ) τ κ (loopPermutationOfBlocks_apply_inl e τ κ)
        (loopPermutationOfBlocks_apply_inr e τ κ) _ _ (hBath τ) (hweight a τ κ) _ (hTest κ)
    _ = _ := by
      simp_rw [← Finset.sum_mul, hZ, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        hCard, nsmul_eq_mul]
      change _ = (b.particles.factorial : ℝ≥0∞) * Z * ∑ κ, V κ
      rw [← hFac]
      ac_rfl

end
end BoseEinstein
