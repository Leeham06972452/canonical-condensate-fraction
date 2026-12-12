import BoseEinstein.HalfPeriodBranchMarginal
import BoseEinstein.MarkedSegmentCounting
import BoseEinstein.CuttingMultipliers

/-! # The physical closed path law with two independent cut assignments -/

namespace BoseEinstein

open MeasureTheory OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- Assign a permutation to each half-period, with the positions at both
cuts and the two lifted branches still present. -/
def fixedTwoCutLoopMeasure (b : Box) (v : Interaction) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) : Measure (LoopPathSample b) :=
  ((EndpointVolume b).prod ((loopBranchReference b).prod (loopBranchReference b))).withDensity
    (fun p ↦ loopBranchWeight b v t (p.1.1, relabelConfiguration b τ p.1.2) p.2.1 *
      loopBranchWeight b v t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2)

/-- Absorb the first permutation into the labels of the second cut. -/
def loopSampleRelabelSecondCut (b : Box) (τ : Equiv.Perm (Fin b.particles)) :
    LoopPathSample b ≃ᵐ LoopPathSample b :=
  ((MeasurableEquiv.refl (Configuration b)).prodCongr (relabelConfiguration b τ)).prodCongr
    (MeasurableEquiv.refl (LoopBranch b × LoopBranch b))

set_option maxHeartbeats 600000 in
theorem map_fixedTwoCutLoopMeasure (b : Box) (v : Interaction) (t : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) :
    (fixedTwoCutLoopMeasure b v t τ σ).map (loopSampleRelabelSecondCut b τ) =
      fixedPermutationLoopMeasure b v t (τ.symm * σ) := by
  let μ := (EndpointVolume b).prod ((loopBranchReference b).prod (loopBranchReference b))
  let e := loopSampleRelabelSecondCut b τ
  have he : MeasurePreserving e μ μ :=
    ((MeasurePreserving.id _).prod (measurePreserving_relabelConfiguration b τ)).prod
      (MeasurePreserving.id _)
  have hRel (u : Configuration b) : relabelConfiguration b (τ.symm * σ) (relabelConfiguration b τ u) =
      relabelConfiguration b σ u := by
    funext i
    simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  have hWeight (p : LoopPathSample b) : loopSampleWeight b v t (τ.symm * σ) (e p) =
      loopBranchWeight b v t (p.1.1, relabelConfiguration b τ p.1.2) p.2.1 *
        loopBranchWeight b v t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2 := by
    change loopBranchWeight b v t (p.1.1, relabelConfiguration b τ p.1.2) p.2.1 * loopBranchWeight b v t
      (p.1.1, relabelConfiguration b (τ.symm * σ) (relabelConfiguration b τ p.1.2)) p.2.2 = _
    rw [hRel]
  let g := loopSampleWeight b v t (τ.symm * σ)
  let f (p : LoopPathSample b) :=
    loopBranchWeight b v t (p.1.1, relabelConfiguration b τ p.1.2) p.2.1 *
      loopBranchWeight b v t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2
  have hfg : g ∘ e = f := funext hWeight
  have hmap : (μ.withDensity (g ∘ e)).map e = μ.withDensity g :=
    map_withDensity_comp_of_preserving he (measurable_loopSampleWeight b v t (τ.symm * σ))
  change (μ.withDensity f).map e = μ.withDensity g
  exact (congrArg (fun w : LoopPathSample b → ℝ≥0∞ ↦ (μ.withDensity w).map e) hfg).symm.trans hmap

/-- The canonical closed law is recovered from the two independently summed
permutations with one factor of `1 / N!` per cut, even with the paths retained. -/
theorem canonicalLoopMeasure_eq_twoCutSum (b : Box) (v : Interaction) (T : Temperature) :
    let t := T.val⁻¹ / 2
    let Nf := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
    let P := Equiv.Perm (Fin b.particles)
    canonicalLoopMeasure b v T =
      (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ • Nf • Nf •
      ∑ τ : P, ∑ σ : P, (fixedTwoCutLoopMeasure b v t τ σ).map
        (fun p ↦ (τ.symm * σ, loopSampleRelabelSecondCut b τ p)) := by
  intro t Nf P
  let F (σ : P) := (fixedPermutationLoopMeasure b v t σ).map (fun p ↦ (σ, p))
  have hMap (τ σ : P) : (fixedTwoCutLoopMeasure b v t τ σ).map
      (fun p ↦ (τ.symm * σ, loopSampleRelabelSecondCut b τ p)) = F (τ.symm * σ) := by
    unfold F
    let record (p : LoopPathSample b) := (τ.symm * σ, p)
    have hRecord : Measurable record := measurable_const.prodMk measurable_id
    change (fixedTwoCutLoopMeasure b v t τ σ).map (record ∘ loopSampleRelabelSecondCut b τ) = _
    rw [← Measure.map_map hRecord (loopSampleRelabelSecondCut b τ).measurable,
      map_fixedTwoCutLoopMeasure]
  have hPerm (τ : P) : (∑ σ : P, F (τ.symm * σ)) = ∑ σ : P, F σ :=
    Equiv.sum_comp (Equiv.mulLeft τ.symm) F
  have hN : Nf * (b.particles.factorial : ℝ≥0∞) = 1 := by
    rw [show (b.particles.factorial : ℝ≥0∞) = ENNReal.ofReal (b.particles.factorial : ℝ) by simp,
      show Nf = ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) from rfl,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity : (b.particles.factorial : ℝ) ≠ 0),
      ENNReal.ofReal_one]
  change (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ • Nf • (∑ σ : P, F σ) = _
  simp_rw [hMap, hPerm]
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card P = b.particles.factorial by
    dsimp only [P]; rw [Fintype.card_perm, Fintype.card_fin]]
  have hNsmul (μ : Measure (CanonicalLoopSample b)) : b.particles.factorial • μ =
      (b.particles.factorial : ℝ≥0∞) • μ := by
    ext S hS
    rw [Measure.smul_apply, nsmul_eq_mul]
    rfl
  rw [hNsmul, smul_smul Nf (b.particles.factorial : ℝ≥0∞), hN, one_smul]

/-- Independently marked physical closed paths. -/
def canonicalMarkedLoopMeasure (b : Box) (v : Interaction) (T : Temperature)
    (α : Set.Icc (0 : ℝ) 1) : Measure (CanonicalLoopSample b × (Fin b.particles → Bool)) :=
  (canonicalLoopMeasure b v T).prod (MarkedSegment.markLaw α)

/-- The closed law uses the same finite Bernoulli masses as the forced-mark
representation of the physical open kernel. -/
theorem markLaw_singleton_eq_cuttingLabelProbability {J : Type*} [Fintype J]
    (α : Set.Icc (0 : ℝ) 1) (s : J → Bool) :
    MarkedSegment.markLaw α {s} = ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ (α : ℝ)) s) := by
  classical
  have h : {m : J → Bool | ∀ j ∈ (Finset.univ : Finset J), m j = s j} = {s} := by
    ext m
    simp only [Finset.mem_univ, true_implies, Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
  rw [← h, MarkedSegment.markLaw_pattern, cuttingLabelProbability, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro j _
    have hReal (a : Set.Icc (0 : ℝ) 1) : (unitInterval.toNNReal a : ℝ≥0∞) = ENNReal.ofReal (a : ℝ) := by
      rw [← unitInterval.coe_toNNReal a, ENNReal.ofReal_coe_nnreal]
    cases s j
    · exact hReal (unitInterval.symm α)
    · exact hReal α
  · exact fun j _ ↦ ite_nonneg α.property.1 (sub_nonneg.mpr α.property.2)

/-- Requiring a fixed closed label to be marked and dividing by its mark
probability preserves the entire original path law after forgetting marks. -/
theorem map_canonicalMarkedLoopMeasure_root (b : Box) (v : Interaction) (T : Temperature)
    (α : Set.Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ)) (root : Fin b.particles) :
    ((ENNReal.ofReal (α : ℝ))⁻¹ •
      (canonicalMarkedLoopMeasure b v T α).restrict {p | p.2 root = true}).map Prod.fst =
      canonicalLoopMeasure b v T := by
  let τ : Measure (Fin b.particles → Bool) := MarkedSegment.markLaw α
  let B : Set (Fin b.particles → Bool) := {s | s root = true}
  have hFinite : IsFiniteMeasure (canonicalLoopMeasure b v T) := by
    constructor
    have ht : 0 < T.val⁻¹ / 2 := div_pos (inv_pos.mpr T.property) (by positivity)
    rw [canonicalLoopMeasure, Measure.smul_apply, smul_eq_mul, permutationLoopMeasure_univ b v ht,
      ← interactionPartitionFunction_eq_symmetrizedCycleTrace b v T]
    by_cases hz : ENNReal.ofReal (interactionPartitionFunction b v T) = 0
    · simp [hz]
    · rw [ENNReal.inv_mul_cancel hz ENNReal.ofReal_ne_top]
      exact ENNReal.one_lt_top
  have hτ : IsProbabilityMeasure τ := by unfold τ MarkedSegment.markLaw; infer_instance
  have hMass : τ B = ENNReal.ofReal (α : ℝ) := by
    have h := MarkedSegment.markLaw_all_marked α ({root} : Finset (Fin b.particles))
    have hReal : (unitInterval.toNNReal α : ℝ≥0∞) = ENNReal.ofReal (α : ℝ) := by
      rw [← unitInterval.coe_toNNReal α, ENNReal.ofReal_coe_nnreal]
    simpa [τ, B, hReal] using h
  have hSet : {p : CanonicalLoopSample b × (Fin b.particles → Bool) | p.2 root = true} =
      Set.univ ×ˢ B := by ext p; simp [B]
  rw [hSet, canonicalMarkedLoopMeasure]
  change ((ENNReal.ofReal (α : ℝ))⁻¹ • ((canonicalLoopMeasure b v T).prod τ).restrict
    (Set.univ ×ˢ B)).map Prod.fst = _
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_fst_prod, Measure.restrict_apply_univ, hMass, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top, one_smul]

end
end BoseEinstein
