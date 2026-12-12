import BoseEinstein.CanonicalShortProbeSingleCycleActivity
import BoseEinstein.LongPathLowerBoundFreeCycles

/-! Independent occupation excess factors on disjoint free closed-cycle blocks. -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem splitLoopPathSample_sumComm_snd (b : Box) {m n : ℕ}
    (e : Fin m ⊕ Fin n ≃ Fin b.particles) (p : LoopPathSample b) :
    (splitLoopPathSample b ((Equiv.sumComm (Fin n) (Fin m)).trans e) p).2 =
      (splitLoopPathSample b e p).1 := by
  change ((splitLoopEndpoints b ((Equiv.sumComm (Fin n) (Fin m)).trans e) p.1).2,
    (splitLoopBranch b ((Equiv.sumComm (Fin n) (Fin m)).trans e) p.2.1).2,
    (splitLoopBranch b ((Equiv.sumComm (Fin n) (Fin m)).trans e) p.2.2).2) =
      ((splitLoopEndpoints b e p.1).1, (splitLoopBranch b e p.2.1).1, (splitLoopBranch b e p.2.2).1)
  simp only [splitLoopEndpoints_snd, Equiv.trans_apply,
    splitLoopBranch_snd, splitLoopEndpoints_fst, splitLoopBranch_fst]
  rfl

private theorem canonicalCycleProbeCount_map_bath_eq (b : Box) (T : Temperature)
    (D : Set (Torus b.side)) {m n : ℕ} (e : Fin m ⊕ Fin n ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (p : LoopPathSample b) (S : Finset (Fin m)) :
    canonicalCycleProbeCount b T D (S.map (bathLabelEmbedding e)) (σ, p) =
      canonicalCycleProbeCount (b.withParticles m) T D S (τ, (splitLoopPathSample b e p).1) := by
  let e' := (Equiv.sumComm (Fin n) (Fin m)).trans e
  have hJ : probeSelectedEmbedding e' = bathLabelEmbedding e := rfl
  have h := canonicalCycleProbeCount_map_selected_eq b T D e' σ τ hb p S
  rw [hJ, splitLoopPathSample_sumComm_snd b e p] at h
  exact h

/-- The product of the occupation excesses of two invariant families on
a free permutation branch factors exactly into its two separate closed
loop integrals. Neither factor carries any Gibbs partition normalization. -/
theorem lintegral_shortProbeFreeCycleProducts_eq_mul (b : Box) (T : Temperature)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (field : ℝ) {m n : ℕ}
    (e : Fin m ⊕ Fin n ≃ Fin b.particles) (σ : Equiv.Perm (Fin b.particles))
    (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin n))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i)))
    (C : Finset (Finset (Fin m))) (S : Finset (Finset (Fin n))) :
    (∫⁻ p, (∏ c ∈ C, ENNReal.ofReal
      (Real.exp (field * canonicalCycleProbeCount b T D (c.map (bathLabelEmbedding e)) (σ, p)) - 1)) *
      (∏ s ∈ S, ENNReal.ofReal
        (Real.exp (field * canonicalCycleProbeCount b T D (s.map (probeSelectedEmbedding e)) (σ, p)) - 1))
      ∂freePermutationLoopMeasure b (T.val⁻¹ / 2) σ) =
      (∫⁻ p, ∏ c ∈ C, ENNReal.ofReal
        (Real.exp (field * canonicalCycleProbeCount (b.withParticles m) T D c (τ, p)) - 1)
        ∂freePermutationLoopMeasure (b.withParticles m) (T.val⁻¹ / 2) τ) *
      ∫⁻ p, ∏ s ∈ S, ENNReal.ofReal
        (Real.exp (field * canonicalCycleProbeCount (b.withParticles n) T D s (κ, p)) - 1)
        ∂freePermutationLoopMeasure (b.withParticles n) (T.val⁻¹ / 2) κ := by
  let F (r : ℕ) (rperm : Equiv.Perm (Fin r)) (R : Finset (Finset (Fin r)))
      (p : LoopPathSample (b.withParticles r)) :=
    ∏ s ∈ R, ENNReal.ofReal (Real.exp (field * canonicalCycleProbeCount (b.withParticles r) T D s (rperm, p)) - 1)
  have hF (r : ℕ) (rperm : Equiv.Perm (Fin r)) (R : Finset (Finset (Fin r))) : Measurable (F r rperm R) := by
    let A := b.withParticles r
    have hHalf (i : Bool) : Measurable (fun q : LoopPathSample A ↦ canonicalLoopHalfPath A T i (rperm, q)) :=
      (measurable_canonicalLoopHalfPath A T i).comp (measurable_const.prodMk measurable_id)
    apply Finset.measurable_fun_prod
    intro s _
    apply Measurable.ennreal_ofReal
    apply Measurable.sub_const _ 1
    apply Measurable.exp
    apply Measurable.const_mul _ _
    apply Finset.measurable_fun_sum
    intro i _
    exact (((measurable_branchProbeOccupation A hD i).comp (hHalf false)).add
      ((measurable_branchProbeOccupation A hD i).comp (hHalf true))).div_const 2
  simp_rw [canonicalCycleProbeCount_map_bath_eq b T D e σ τ hb,
    canonicalCycleProbeCount_map_selected_eq b T D e σ κ hc]
  exact lintegral_freePermutationLoopMeasure_prod_test b (T.val⁻¹ / 2) e σ τ κ hb hc
    (F m τ C) (F n κ S) (hF m τ C) (hF n κ S)

end
end BoseEinstein
