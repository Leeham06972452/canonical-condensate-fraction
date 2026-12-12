import BoseEinstein.LoopSplit
import BoseEinstein.CycleInsertionWeight

/-!
# The closed insertion inequality for a partition of the labels

For a fixed closing permutation, the separated part of the loop measure
contains the product of the interacting bath and the free inserted loop.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

private theorem measurable_windingDisplacement_pair (b : Box) :
    Measurable (fun q : LabelledEndpoints b × (Direction b → ℤ) ↦ windingDisplacement b q.1 q.2) := by
  apply measurable_pi_iff.mpr
  intro i
  have hX : Measurable (fun q : LabelledEndpoints b × (Direction b → ℤ) ↦
      liftedCoordinate b.side (configurationFlat b (q.1.2 - q.1.1) i)) :=
    (measurable_liftedCoordinate b.side).comp ((measurable_pi_apply i).comp
      ((configurationFlat b).measurable.comp (measurable_fst.snd.sub measurable_fst.fst)))
  have hn : Measurable (fun q : LabelledEndpoints b × (Direction b → ℤ) ↦ (q.2 i : ℝ) * b.side.val) :=
    ((measurable_of_countable (fun n : ℤ ↦ (n : ℝ))).comp
      ((measurable_pi_apply i).comp measurable_snd)).mul_const _
  exact hX.add hn

theorem measurable_loopBranchPath (b : Box) (t : ℝ) :
    Measurable (fun q : LabelledEndpoints b × LoopBranch b ↦ loopBranchPath b t q.1 q.2) :=
  (continuous_bridgeTrajectory b t).measurable.comp
    ((((measurable_windingDisplacement_pair b).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd).prodMk measurable_fst.fst)

/-- A free branch contributes its unfolded Gaussian displacement density. -/
def freeLoopBranchWeight (b : Box) (t : ℝ) (p : LabelledEndpoints b) (r : LoopBranch b) : ℝ≥0∞ :=
  displacementPDF b t (windingDisplacement b p r.1)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private theorem measurable_freeLoopBranchWeight (b : Box) (t : ℝ) :
    Measurable (fun q : LabelledEndpoints b × LoopBranch b ↦ freeLoopBranchWeight b t q.1 q.2) := by
  let P := LabelledEndpoints b × LoopBranch b
  have hE : Measurable (fun q : P ↦ (q.1, q.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hD : Measurable (fun q : P ↦ windingDisplacement b q.1 q.2.1) :=
    (measurable_windingDisplacement_pair b).comp hE
  change Measurable (fun q : P ↦ displacementPDF b t (windingDisplacement b q.1 q.2.1))
  exact (measurable_displacementPDF b t).comp hD

/-- The two independent free branches at the cuts of a fixed permutation. -/
def freeLoopSampleWeight (b : Box) (t : ℝ) (σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) : ℝ≥0∞ :=
  freeLoopBranchWeight b t p.1 p.2.1 *
    freeLoopBranchWeight b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
theorem measurable_freeLoopSampleWeight (b : Box) (t : ℝ) (σ : Equiv.Perm (Fin b.particles)) :
    Measurable (freeLoopSampleWeight b t σ) := by
  let P := LoopPathSample b
  let A (p : P) : LabelledEndpoints b × LoopBranch b := (p.1, p.2.1)
  let B (p : P) : LabelledEndpoints b × LoopBranch b :=
    ((p.1.1, relabelConfiguration b σ p.1.2), p.2.2)
  have hA : Measurable A := measurable_fst.prodMk measurable_snd.fst
  have hR : Measurable (fun p : P ↦ relabelConfiguration b σ p.1.2) :=
    (relabelConfiguration b σ).measurable.comp measurable_fst.snd
  have hB : Measurable B := (measurable_fst.fst.prodMk hR).prodMk measurable_snd.snd
  let W (q : LabelledEndpoints b × LoopBranch b) := freeLoopBranchWeight b t q.1 q.2
  have hW : Measurable W := measurable_freeLoopBranchWeight b t
  have h := (hW.comp hA).mul (hW.comp hB)
  change Measurable (fun p : P ↦ W (A p) * W (B p))
  exact h

def freePermutationLoopMeasure (b : Box) (t : ℝ) (σ : Equiv.Perm (Fin b.particles)) :
    Measure (LoopPathSample b) :=
  (loopPathReference b).withDensity (freeLoopSampleWeight b t σ)

/-- Both branches avoid all contacts involving an inserted label. -/
def separatedLoopInsertion (b : Box) (v : Interaction) (t : ℝ) (σ : Equiv.Perm (Fin b.particles))
    {m : ℕ} (a : Fin m ↪ Fin b.particles) : Set (LoopPathSample b) :=
  {p | loopBranchPath b t p.1 p.2.1 ∈ avoidsRemovedPaths b v a ∧
    loopBranchPath b t (p.1.1, relabelConfiguration b σ p.1.2) p.2.2 ∈ avoidsRemovedPaths b v a}

theorem measurableSet_separatedLoopInsertion (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) {m : ℕ} (a : Fin m ↪ Fin b.particles) :
    MeasurableSet (separatedLoopInsertion b v t σ a) := by
  have hR := (relabelConfiguration b σ).measurable.comp (measurable_fst.snd :
    Measurable (fun p : LoopPathSample b ↦ p.1.2))
  have h₁ := (measurable_loopBranchPath b t).comp
    (measurable_fst.prodMk (measurable_snd.fst : Measurable (fun p : LoopPathSample b ↦ p.2.1)))
  have h₂ := (measurable_loopBranchPath b t).comp ((measurable_fst.fst.prodMk hR).prodMk measurable_snd.snd)
  have hA := measurableSet_avoidsRemovedPaths b v a
  exact (h₁ hA).inter (h₂ hA)

/-- The inclusion of the bath labels into the split system. -/
def bathLabelEmbedding {N m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N) : Fin m ↪ Fin N :=
  ⟨fun i ↦ e (.inl i), e.injective.comp Sum.inl_injective⟩

set_option maxHeartbeats 450000 in
private theorem loopBranchWeight_eq_bath_mul_free_of_separated (b : Box) (v : Interaction) (t : ℝ)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles) (p : LabelledEndpoints b) (r : LoopBranch b)
    (h : loopBranchPath b t p r ∈ avoidsRemovedPaths b v (bathLabelEmbedding e)) :
    loopBranchWeight b v t p r =
      loopBranchWeight (b.withParticles m) v t (splitLoopEndpoints b e p).1 (splitLoopBranch b e r).1 *
        freeLoopBranchWeight (b.withParticles k) t (splitLoopEndpoints b e p).2 (splitLoopBranch b e r).2 := by
  let a := bathLabelEmbedding e
  let A := b.withParticles m
  let B := b.withParticles k
  let E := splitLoopEndpoints b e
  let F := splitLoopBranch b e
  have hRest : restrictConfigurationPath b a (loopBranchPath b t p r) =
      loopBranchPath A t (E p).1 (F r).1 := by
    rw [loopBranchPath, restrict_bridgeTrajectory, loopBranchPath]
    change bridgeTrajectory A t
      (((fun i ↦ windingDisplacement b p r.1 (a i.1, i.2)), (fun i ↦ r.2 (a i.1, i.2))),
        restrictConfiguration b a p.1) =
      bridgeTrajectory A t ((windingDisplacement A (E p).1 (F r).1.1, (F r).1.2), (E p).1.1)
    have hE : (E p).1 = restrictEndpoints b a p := splitLoopEndpoints_fst b e p
    have hF : (F r).1 = (fun i ↦ r.1 (a i.1, i.2), fun i ↦ r.2 (a i.1, i.2)) :=
      splitLoopBranch_fst b e r
    rw [hE, hF]
    have hW := funext (restrict_windingDisplacement b a p r.1)
    rw [hW]
    rfl
  have hPath := interactionPathWeight_eq_bath_of_avoids b v t a _ h
  rw [hRest] at hPath
  have hPDF : displacementPDF b t (windingDisplacement b p r.1) =
      displacementPDF A t (windingDisplacement A (E p).1 (F r).1.1) *
        displacementPDF B t (windingDisplacement B (E p).2 (F r).2.1) := by
    have hF₁ : (F r).1.1 = (splitPi (directionPartition e) r.1).1 := rfl
    have hF₂ : (F r).2.1 = (splitPi (directionPartition e) r.1).2 := rfl
    rw [hF₁, hF₂]
    simpa only [A, B, E, splitLoopEndpoints_fst, splitLoopEndpoints_snd] using displacementPDF_split b e t p r.1
  unfold loopBranchWeight freeLoopBranchWeight
  rw [hPDF, hPath]
  ac_rfl

set_option maxHeartbeats 550000 in
private theorem loopSampleWeight_eq_bath_mul_free_of_separated (b : Box) (v : Interaction) (t : ℝ)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i)))
    (p : LoopPathSample b) (h : p ∈ separatedLoopInsertion b v t σ (bathLabelEmbedding e)) :
    loopSampleWeight b v t σ p =
      loopSampleWeight (b.withParticles m) v t τ (splitLoopPathSample b e p).1 *
        freeLoopSampleWeight (b.withParticles k) t κ (splitLoopPathSample b e p).2 := by
  let P : LabelledEndpoints b := (p.1.1, relabelConfiguration b σ p.1.2)
  let E := splitLoopEndpoints b e
  let F := splitLoopBranch b e
  let A := b.withParticles m
  let B := b.withParticles k
  have h₁ := loopBranchWeight_eq_bath_mul_free_of_separated b v t e p.1 p.2.1 h.1
  have h₂ := loopBranchWeight_eq_bath_mul_free_of_separated b v t e P p.2.2 h.2
  have hB : (E P).1 = ((E p.1).1.1, relabelConfiguration A τ (E p.1).1.2) := by
    simp only [E, splitLoopEndpoints_fst, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b (fun i ↦ e (.inl i)) σ τ hb]
  have hC : (E P).2 = ((E p.1).2.1, relabelConfiguration B κ (E p.1).2.2) := by
    simp only [E, splitLoopEndpoints_snd, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b (fun i ↦ e (.inr i)) σ κ hc]
  change loopBranchWeight b v t p.1 p.2.1 * loopBranchWeight b v t P p.2.2 =
    (loopBranchWeight A v t (E p.1).1 (F p.2.1).1 *
      loopBranchWeight A v t ((E p.1).1.1, relabelConfiguration A τ (E p.1).1.2) (F p.2.2).1) *
    (freeLoopBranchWeight B t (E p.1).2 (F p.2.1).2 *
      freeLoopBranchWeight B t ((E p.1).2.1, relabelConfiguration B κ (E p.1).2.2) (F p.2.2).2)
  rw [h₁, h₂, hB, hC]
  ac_rfl

set_option synthInstance.maxHeartbeats 100000 in
theorem sfinite_loopPathReference (b : Box) : SFinite (loopPathReference b) := by
  let ρ := (volume : Measure (Configuration b))
  let γ := (Measure.count : Measure (Direction b → ℤ))
  let ξ := coordinateBridge b.particles
  let _ : IsFiniteMeasure ρ := ⟨by
    change (volume : Measure (Configuration b)) univ < ∞
    rw [configuration_volume_univ b]
    exact ENNReal.ofReal_lt_top⟩
  let _ : SFinite (EndpointVolume b) := Measure.prod.instSFinite (μ := ρ) (ν := ρ)
  let _ : SFinite γ := inferInstanceAs (SFinite (Measure.count : Measure (Direction b → ℤ)))
  let _ : SFinite ξ := inferInstanceAs (SFinite (coordinateBridge b.particles))
  let _ : SFinite (loopBranchReference b) := Measure.prod.instSFinite (μ := γ) (ν := ξ)
  let _ : SFinite ((loopBranchReference b).prod (loopBranchReference b)) :=
    Measure.prod.instSFinite (μ := loopBranchReference b) (ν := loopBranchReference b)
  exact Measure.prod.instSFinite (μ := EndpointVolume b)
    (ν := (loopBranchReference b).prod (loopBranchReference b))

set_option maxHeartbeats 550000 in
/-- On a separated set, the bath and free inserted loop have exactly the full loop weight. -/
theorem prod_freePermutationLoopMeasure_apply_eq_of_separated (b : Box) (v : Interaction) (t : ℝ)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i)))
    {S : Set (LoopPathSample b)} (hS : MeasurableSet S)
    (hSep : S ⊆ separatedLoopInsertion b v t σ (bathLabelEmbedding e)) :
    ((fixedPermutationLoopMeasure (b.withParticles m) v t τ).prod
      (freePermutationLoopMeasure (b.withParticles k) t κ)) ((splitLoopPathSample b e).symm ⁻¹' S) =
      fixedPermutationLoopMeasure b v t σ S := by
  let E := splitLoopPathSample b e
  let F (p : LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles k)) :=
    loopSampleWeight (b.withParticles m) v t τ p.1 * freeLoopSampleWeight (b.withParticles k) t κ p.2
  let μ := loopPathReference b
  let ν := (loopPathReference (b.withParticles m)).prod (loopPathReference (b.withParticles k))
  have hE : MeasurePreserving E μ ν := measurePreserving_splitLoopPathSample b e
  have hU : MeasurableSet (E.symm ⁻¹' S) := E.symm.measurable hS
  let _ := sfinite_loopPathReference (b.withParticles m)
  let _ := sfinite_loopPathReference (b.withParticles k)
  have hProd : (fixedPermutationLoopMeasure (b.withParticles m) v t τ).prod
      (freePermutationLoopMeasure (b.withParticles k) t κ) = ν.withDensity F :=
    prod_withDensity (μ := loopPathReference (b.withParticles m)) (ν := loopPathReference (b.withParticles k))
      (measurable_loopSampleWeight (b.withParticles m) v t τ)
      (measurable_freeLoopSampleWeight (b.withParticles k) t κ)
  rw [hProd, withDensity_apply _ hU, ← lintegral_indicator hU]
  change (∫⁻ p, (E.symm ⁻¹' S).indicator F p ∂ν) = _
  rw [← hE.lintegral_comp_emb E.measurableEmbedding, fixedPermutationLoopMeasure,
    withDensity_apply _ hS, ← lintegral_indicator hS]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ S
  · have hEp : E p ∈ E.symm ⁻¹' S := by simpa only [mem_preimage, MeasurableEquiv.symm_apply_apply] using hp
    rw [Set.indicator_of_mem hEp, Set.indicator_of_mem hp]
    exact (loopSampleWeight_eq_bath_mul_free_of_separated b v t e σ τ κ hb hc p (hSep hp)).symm
  · have hEp : E p ∉ E.symm ⁻¹' S := by simpa only [mem_preimage, MeasurableEquiv.symm_apply_apply] using hp
    rw [Set.indicator_of_notMem hEp, Set.indicator_of_notMem hp]

/-- The separated product of a bath loop and a free inserted loop has mass at most the full loop weight. -/
theorem prod_freePermutationLoopMeasure_le_of_separated (b : Box) (v : Interaction) (t : ℝ)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i)))
    {S : Set (LoopPathSample b)} (hS : MeasurableSet S)
    (hSep : S ⊆ separatedLoopInsertion b v t σ (bathLabelEmbedding e)) :
    ((fixedPermutationLoopMeasure (b.withParticles m) v t τ).prod
      (freePermutationLoopMeasure (b.withParticles k) t κ)) ((splitLoopPathSample b e).symm ⁻¹' S) ≤
      fixedPermutationLoopMeasure b v t σ univ := by
  rw [prod_freePermutationLoopMeasure_apply_eq_of_separated b v t e σ τ κ hb hc hS hSep]
  exact measure_mono (subset_univ _)

end
end BoseEinstein
