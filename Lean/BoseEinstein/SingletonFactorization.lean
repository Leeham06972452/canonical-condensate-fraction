import BoseEinstein.SingletonInteraction

/-!
# Pushing the interacting singleton weight through the label split
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Exact pushforward under deletion of a singleton in a fixed permutation sector. -/
theorem map_fixedPermutationLoopMeasure_split_singleton (b : Box) (w : BoundedRepulsion) (t : ℝ)
    {m : ℕ} (e : Fin m ⊕ Fin 1 ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : σ (e (.inr 0)) = e (.inr 0)) :
    (fixedPermutationLoopMeasure b (.bounded w) t σ).map (splitLoopPathSample b e) =
      ((fixedPermutationLoopMeasure (b.withParticles m) (.bounded w) t τ).prod
        (freeSingletonLoopMeasure b t)).withDensity
        (fun q ↦ singletonCrossWeight (b.withParticles m) w t (τ, q.1) q.2) := by
  let A := b.withParticles m
  let B := b.withParticles 1
  let E := splitLoopPathSample b e
  let Q := LoopPathSample A × LoopPathSample B
  let F (q : Q) := loopSampleWeight A (.bounded w) t τ q.1 * freeLoopSampleWeight B t 1 q.2
  let W (q : Q) := singletonCrossWeight A w t (τ, q.1) q.2
  have hF : Measurable F :=
    ((measurable_loopSampleWeight A (.bounded w) t τ).comp measurable_fst).mul
      ((measurable_freeLoopSampleWeight B t 1).comp measurable_snd)
  let M (q : Q) : CanonicalLoopSample A × LoopPathSample B := ((τ, q.1), q.2)
  have hM : Measurable M := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  let W' (q : CanonicalLoopSample A × LoopPathSample B) := singletonCrossWeight A w t q.1 q.2
  have hW' : Measurable W' := measurable_singletonCrossWeight A w t
  have hW : Measurable W := by
    change Measurable (W' ∘ M)
    exact hW'.comp hM
  have hE : MeasurePreserving E (loopPathReference b) ((loopPathReference A).prod (loopPathReference B)) :=
    measurePreserving_splitLoopPathSample b e
  have hSplit : loopSampleWeight b (.bounded w) t σ = (F * W) ∘ E := by
    funext p
    change loopSampleWeight b (.bounded w) t σ p = F (E p) * W (E p)
    exact loopSampleWeight_singleton_factorization b w t e σ τ hb hc p
  let _ := sfinite_loopPathReference A
  let _ := sfinite_loopPathReference B
  let μ := loopPathReference b
  let ν := (loopPathReference A).prod (loopPathReference B)
  have hProd : (fixedPermutationLoopMeasure A (.bounded w) t τ).prod
      (freeSingletonLoopMeasure b t) = ν.withDensity F :=
    prod_withDensity (μ := loopPathReference A) (ν := loopPathReference B)
      (measurable_loopSampleWeight A (.bounded w) t τ) (measurable_freeLoopSampleWeight B t 1)
  have hMap : (μ.withDensity ((F * W) ∘ E)).map E = ν.withDensity (F * W) :=
    map_withDensity_comp_of_preserving hE (hF.mul hW)
  change (μ.withDensity (loopSampleWeight b (.bounded w) t σ)).map E =
    ((fixedPermutationLoopMeasure A (.bounded w) t τ).prod (freeSingletonLoopMeasure b t)).withDensity W
  rw [hSplit, hMap, hProd]
  exact withDensity_mul _ hF hW

end
end BoseEinstein
