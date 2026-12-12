import BoseEinstein.ClosedCycleInsertion

/-!
# Independence of free loops on disjoint permutation blocks

The free loop law at a fixed closing permutation splits exactly over
invariant blocks. Repeated splitting gives the product of the individual
free closed-cycle laws after the cycle family has been removed.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

private theorem freeLoopBranchWeight_eq_split (b : Box) (t : ℝ)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (p : LabelledEndpoints b) (r : LoopBranch b) :
    freeLoopBranchWeight b t p r =
      freeLoopBranchWeight (b.withParticles m) t (splitLoopEndpoints b e p).1
          (splitLoopBranch b e r).1 *
        freeLoopBranchWeight (b.withParticles k) t (splitLoopEndpoints b e p).2
          (splitLoopBranch b e r).2 := by
  change displacementPDF b t (windingDisplacement b p r.1) =
    displacementPDF (b.withParticles m) t
      (windingDisplacement (b.withParticles m) (splitLoopEndpoints b e p).1
        (splitPi (directionPartition e) r.1).1) *
    displacementPDF (b.withParticles k) t
      (windingDisplacement (b.withParticles k) (splitLoopEndpoints b e p).2
        (splitPi (directionPartition e) r.1).2)
  simpa only [splitLoopEndpoints_fst, splitLoopEndpoints_snd] using
    displacementPDF_split b e t p r.1

set_option maxHeartbeats 500000 in
private theorem freeLoopSampleWeight_eq_split (b : Box) (t : ℝ)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i)))
    (p : LoopPathSample b) :
    freeLoopSampleWeight b t σ p =
      freeLoopSampleWeight (b.withParticles m) t τ (splitLoopPathSample b e p).1 *
        freeLoopSampleWeight (b.withParticles k) t κ (splitLoopPathSample b e p).2 := by
  let P : LabelledEndpoints b := (p.1.1, relabelConfiguration b σ p.1.2)
  let E := splitLoopEndpoints b e
  let F := splitLoopBranch b e
  let A := b.withParticles m
  let B := b.withParticles k
  have h₁ := freeLoopBranchWeight_eq_split b t e p.1 p.2.1
  have h₂ := freeLoopBranchWeight_eq_split b t e P p.2.2
  have hB : (E P).1 = ((E p.1).1.1, relabelConfiguration A τ (E p.1).1.2) := by
    simp only [E, splitLoopEndpoints_fst, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b (fun i ↦ e (.inl i)) σ τ hb]
  have hC : (E P).2 = ((E p.1).2.1, relabelConfiguration B κ (E p.1).2.2) := by
    simp only [E, splitLoopEndpoints_snd, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b (fun i ↦ e (.inr i)) σ κ hc]
  change freeLoopBranchWeight b t p.1 p.2.1 * freeLoopBranchWeight b t P p.2.2 =
    (freeLoopBranchWeight A t (E p.1).1 (F p.2.1).1 *
      freeLoopBranchWeight A t ((E p.1).1.1, relabelConfiguration A τ (E p.1).1.2) (F p.2.2).1) *
    (freeLoopBranchWeight B t (E p.1).2 (F p.2.1).2 *
      freeLoopBranchWeight B t ((E p.1).2.1, relabelConfiguration B κ (E p.1).2.2) (F p.2.2).2)
  rw [h₁, h₂, hB, hC]
  ac_rfl

set_option maxHeartbeats 550000 in
/-- Splitting an invariant block from a free closed loop law gives the
product of the two free loop laws, including their unnormalized mass. -/
theorem map_freePermutationLoopMeasure_eq_prod (b : Box) (t : ℝ)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i))) :
    (freePermutationLoopMeasure b t σ).map (splitLoopPathSample b e) =
      (freePermutationLoopMeasure (b.withParticles m) t τ).prod
        (freePermutationLoopMeasure (b.withParticles k) t κ) := by
  let E := splitLoopPathSample b e
  let F (p : LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles k)) :=
    freeLoopSampleWeight (b.withParticles m) t τ p.1 * freeLoopSampleWeight (b.withParticles k) t κ p.2
  let μ := loopPathReference b
  let ν := (loopPathReference (b.withParticles m)).prod (loopPathReference (b.withParticles k))
  have hE : MeasurePreserving E μ ν := measurePreserving_splitLoopPathSample b e
  let _ := sfinite_loopPathReference (b.withParticles m)
  let _ := sfinite_loopPathReference (b.withParticles k)
  have hProd : (freePermutationLoopMeasure (b.withParticles m) t τ).prod
      (freePermutationLoopMeasure (b.withParticles k) t κ) = ν.withDensity F :=
    prod_withDensity (μ := loopPathReference (b.withParticles m)) (ν := loopPathReference (b.withParticles k))
      (measurable_freeLoopSampleWeight (b.withParticles m) t τ)
      (measurable_freeLoopSampleWeight (b.withParticles k) t κ)
  refine Measure.ext fun S hS ↦ ?_
  rw [hProd, Measure.map_apply E.measurable hS, freePermutationLoopMeasure,
    withDensity_apply _ (E.measurable hS), withDensity_apply _ hS,
    ← lintegral_indicator (E.measurable hS), ← lintegral_indicator hS]
  change (∫⁻ p, (E ⁻¹' S).indicator (freeLoopSampleWeight b t σ) p ∂μ) =
    (∫⁻ p, S.indicator F p ∂ν)
  rw [← hE.lintegral_comp_emb E.measurableEmbedding]
  apply lintegral_congr
  intro p
  by_cases hp : E p ∈ S
  · rw [Set.indicator_of_mem (show p ∈ E ⁻¹' S from hp), Set.indicator_of_mem hp]
    exact freeLoopSampleWeight_eq_split b t e σ τ κ hb hc p
  · rw [Set.indicator_of_notMem (show p ∉ E ⁻¹' S from hp), Set.indicator_of_notMem hp]

set_option maxHeartbeats 500000 in
/-- The product of two tests on disjoint free closed-loop blocks has the
product of their integrals. -/
theorem lintegral_freePermutationLoopMeasure_prod_test (b : Box) (t : ℝ)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i)))
    (f : LoopPathSample (b.withParticles m) → ℝ≥0∞) (g : LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, f (splitLoopPathSample b e p).1 * g (splitLoopPathSample b e p).2
        ∂freePermutationLoopMeasure b t σ) =
      (∫⁻ p, f p ∂freePermutationLoopMeasure (b.withParticles m) t τ) *
        (∫⁻ p, g p ∂freePermutationLoopMeasure (b.withParticles k) t κ) := by
  let E := splitLoopPathSample b e
  let A := freePermutationLoopMeasure (b.withParticles m) t τ
  let B := freePermutationLoopMeasure (b.withParticles k) t κ
  let _ := sfinite_loopPathReference (b.withParticles m)
  let _ := sfinite_loopPathReference (b.withParticles k)
  let _ : SFinite A := by dsimp [A, freePermutationLoopMeasure]; infer_instance
  let _ : SFinite B := by dsimp [B, freePermutationLoopMeasure]; infer_instance
  have h : Measurable (fun p : LoopPathSample (b.withParticles m) ×
      LoopPathSample (b.withParticles k) ↦ f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    _ = ∫⁻ p, f p.1 * g p.2 ∂(freePermutationLoopMeasure b t σ).map E :=
      (lintegral_map h E.measurable).symm
    _ = ∫⁻ p, f p.1 * g p.2 ∂A.prod B := by
      rw [map_freePermutationLoopMeasure_eq_prod b t e σ τ κ hb hc]
    _ = _ := lintegral_prod_mul hf.aemeasurable hg.aemeasurable

end
end BoseEinstein
