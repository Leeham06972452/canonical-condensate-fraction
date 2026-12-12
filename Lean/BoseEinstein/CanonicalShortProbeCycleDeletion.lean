import BoseEinstein.CanonicalShortProbeCycleExpansion
import BoseEinstein.LongPathLowerBoundCycleDeletion
import BoseEinstein.SingletonInteraction

/-! Exact transport of short-cycle profile weights when selected labels are removed. -/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The original labels of the selected block in a bath/selection split. -/
def probeSelectedEmbedding {N m n : ℕ} (e : Fin m ⊕ Fin n ≃ Fin N) : Fin n ↪ Fin N :=
  ⟨fun i ↦ e (.inr i), fun _ _ h ↦ Sum.inr.inj (e.injective h)⟩

private theorem restrict_canonicalLoopHalfPath_selected (b : Box) (T : Temperature) {m n : ℕ}
    (e : Fin m ⊕ Fin n ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles)) (κ : Equiv.Perm (Fin n))
    (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i))) (p : LoopPathSample b) (i : Bool) :
    restrictConfigurationPath b (probeSelectedEmbedding e) (canonicalLoopHalfPath b T i (σ, p)) =
      canonicalLoopHalfPath (b.withParticles n) T i (κ, (splitLoopPathSample b e p).2) := by
  let A := b.withParticles n
  let J := probeSelectedEmbedding e
  let t := T.val⁻¹ / 2
  let P : LabelledEndpoints b := (p.1.1, relabelConfiguration b σ p.1.2)
  have hP : restrictEndpoints b J P =
      ((splitLoopEndpoints b e p.1).2.1, relabelConfiguration A κ (splitLoopEndpoints b e p.1).2.2) := by
    rw [splitLoopEndpoints_snd]
    exact Prod.ext rfl (restrictConfiguration_relabel b J σ κ hc p.1.2)
  cases i
  · change restrictConfigurationPath b J (loopBranchPath b t p.1 p.2.1) =
      loopBranchPath A t (splitLoopEndpoints b e p.1).2 (splitLoopBranch b e p.2.1).2
    rw [splitLoopEndpoints_snd, splitLoopBranch_snd, loopBranchPath_restrict]
    rfl
  · change restrictConfigurationPath b J (loopBranchPath b t P p.2.2) =
      loopBranchPath A t ((splitLoopEndpoints b e p.1).2.1,
        relabelConfiguration A κ (splitLoopEndpoints b e p.1).2.2) (splitLoopBranch b e p.2.2).2
    rw [splitLoopBranch_snd, loopBranchPath_restrict, hP]
    rfl

/-- The occupation of every selected cycle is read unchanged after
restricting to the union of the selected closed cycles. -/
theorem canonicalCycleProbeCount_map_selected_eq (b : Box) (T : Temperature)
    (D : Set (Torus b.side)) {m n : ℕ} (e : Fin m ⊕ Fin n ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (κ : Equiv.Perm (Fin n))
    (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i))) (p : LoopPathSample b) (S : Finset (Fin n)) :
    canonicalCycleProbeCount b T D (S.map (probeSelectedEmbedding e)) (σ, p) =
      canonicalCycleProbeCount (b.withParticles n) T D S (κ, (splitLoopPathSample b e p).2) := by
  unfold canonicalCycleProbeCount
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  rw [← restrict_canonicalLoopHalfPath_selected b T e σ κ hc p false,
    ← restrict_canonicalLoopHalfPath_selected b T e σ κ hc p true]
  rfl

/-- On each fixed permutation branch, deletion keeps the exact interacting
bath weight and leaves the complete selected short-cycle product under
the free law on the selected labels. -/
theorem lintegral_shortProbeCycleProduct_le_bath_mul_free (b : Box) (v : Interaction) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (field : ℝ) {m n : ℕ}
    (e : Fin m ⊕ Fin n ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin n))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i)))
    (C : Finset (Finset (Fin n))) :
    (∫⁻ p, ∏ S ∈ C, ENNReal.ofReal
      (Real.exp (field * canonicalCycleProbeCount b T D (S.map (probeSelectedEmbedding e)) (σ, p)) - 1)
      ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ) ≤
      fixedPermutationLoopMeasure (b.withParticles m) v (T.val⁻¹ / 2) τ univ *
        ∫⁻ q, ∏ S ∈ C, ENNReal.ofReal (Real.exp
          (field * canonicalCycleProbeCount (b.withParticles n) T D S (κ, q)) - 1)
          ∂freePermutationLoopMeasure (b.withParticles n) (T.val⁻¹ / 2) κ := by
  let A := b.withParticles n
  let test (q : LoopPathSample A) := ∏ S ∈ C,
    ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount A T D S (κ, q)) - 1)
  have hHalf (i : Bool) : Measurable (fun q : LoopPathSample A ↦ canonicalLoopHalfPath A T i (κ, q)) :=
    (measurable_canonicalLoopHalfPath A T i).comp (measurable_const.prodMk measurable_id)
  have hTest : Measurable test := by
    apply Finset.measurable_fun_prod
    intro S _
    apply Measurable.ennreal_ofReal
    apply Measurable.sub_const _ 1
    apply Measurable.exp
    apply Measurable.const_mul _ _
    apply Finset.measurable_fun_sum
    intro i _
    exact (((measurable_branchProbeOccupation A hD i).comp (hHalf false)).add
      ((measurable_branchProbeOccupation A hD i).comp (hHalf true))).div_const 2
  simp_rw [canonicalCycleProbeCount_map_selected_eq b T D e σ κ hc]
  exact lintegral_fixedPermutationLoopMeasure_deleted_test_le b v
    (div_nonneg (inv_nonneg.mpr T.property.le) (by norm_num)) e σ τ κ hb hc test hTest

end
end BoseEinstein
