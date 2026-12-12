import BoseEinstein.ClosedCycleInsertion
import Mathlib.Data.Finset.Powerset

/-!
# Deleting a selected family of closed cycles

At a fixed closing permutation, the labels of a family of whole cycles
form a block invariant under the permutation. Splitting this block off
and discarding its pair interactions bounds the loop law by the product
of the interacting bath law and the free law on the selected block.
-/

namespace BoseEinstein

open MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 550000 in
private theorem loopBranchWeight_le_bath_mul_free (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (p : LabelledEndpoints b) (r : LoopBranch b) :
    loopBranchWeight b v t p r ≤
      loopBranchWeight (b.withParticles m) v t (splitLoopEndpoints b e p).1 (splitLoopBranch b e r).1 *
        freeLoopBranchWeight (b.withParticles k) t (splitLoopEndpoints b e p).2
          (splitLoopBranch b e r).2 := by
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
    rw [show (E p).1 = restrictEndpoints b a p from splitLoopEndpoints_fst b e p,
      show (F r).1 = (fun i ↦ r.1 (a i.1, i.2), fun i ↦ r.2 (a i.1, i.2)) from
        splitLoopBranch_fst b e r,
      funext (restrict_windingDisplacement b a p r.1)]
    rfl
  have hPath := interactionPathWeight_le_restrict b v ht a (loopBranchPath b t p r)
  rw [hRest] at hPath
  have hPDF : displacementPDF b t (windingDisplacement b p r.1) =
      displacementPDF A t (windingDisplacement A (E p).1 (F r).1.1) *
        displacementPDF B t (windingDisplacement B (E p).2 (F r).2.1) := by
    change displacementPDF b t (windingDisplacement b p r.1) =
      displacementPDF A t (windingDisplacement A (E p).1 (splitPi (directionPartition e) r.1).1) *
        displacementPDF B t (windingDisplacement B (E p).2 (splitPi (directionPartition e) r.1).2)
    simpa only [A, B, E, splitLoopEndpoints_fst, splitLoopEndpoints_snd] using
      displacementPDF_split b e t p r.1
  let aPDF := displacementPDF A t (windingDisplacement A (E p).1 (F r).1.1)
  let bPDF := displacementPDF B t (windingDisplacement B (E p).2 (F r).2.1)
  let bathAction := interactionPathWeight A v t (loopBranchPath A t (E p).1 (F r).1)
  unfold loopBranchWeight freeLoopBranchWeight
  rw [hPDF]
  change (aPDF * bPDF) * interactionPathWeight b v t (loopBranchPath b t p r) ≤
    (aPDF * bathAction) * bPDF
  calc
    _ ≤ (aPDF * bPDF) * bathAction := mul_le_mul' le_rfl hPath
    _ = _ := by ac_rfl

set_option maxHeartbeats 550000 in
private theorem loopSampleWeight_le_bath_mul_free (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i)))
    (p : LoopPathSample b) :
    loopSampleWeight b v t σ p ≤
      loopSampleWeight (b.withParticles m) v t τ (splitLoopPathSample b e p).1 *
        freeLoopSampleWeight (b.withParticles k) t κ (splitLoopPathSample b e p).2 := by
  let P : LabelledEndpoints b := (p.1.1, relabelConfiguration b σ p.1.2)
  let E := splitLoopEndpoints b e
  let F := splitLoopBranch b e
  let A := b.withParticles m
  let B := b.withParticles k
  have h₁ := loopBranchWeight_le_bath_mul_free b v ht e p.1 p.2.1
  have h₂ := loopBranchWeight_le_bath_mul_free b v ht e P p.2.2
  have hB : (E P).1 = ((E p.1).1.1, relabelConfiguration A τ (E p.1).1.2) := by
    simp only [E, splitLoopEndpoints_fst, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b (fun i ↦ e (.inl i)) σ τ hb]
  have hC : (E P).2 = ((E p.1).2.1, relabelConfiguration B κ (E p.1).2.2) := by
    simp only [E, splitLoopEndpoints_snd, restrictEndpoints, P]
    rw [restrictConfiguration_relabel b (fun i ↦ e (.inr i)) σ κ hc]
  change loopBranchWeight b v t p.1 p.2.1 * loopBranchWeight b v t P p.2.2 ≤
    (loopBranchWeight A v t (E p.1).1 (F p.2.1).1 *
      loopBranchWeight A v t ((E p.1).1.1, relabelConfiguration A τ (E p.1).1.2) (F p.2.2).1) *
    (freeLoopBranchWeight B t (E p.1).2 (F p.2.1).2 *
      freeLoopBranchWeight B t ((E p.1).2.1, relabelConfiguration B κ (E p.1).2.2) (F p.2.2).2)
  rw [← hB, ← hC]
  exact (mul_le_mul' h₁ h₂).trans_eq (by ac_rfl)

set_option maxHeartbeats 550000 in
/-- Dropping the interactions that meet a union of cycles gives domination
on the joint space of the bath and the selected loops. -/
theorem map_fixedPermutationLoopMeasure_le_bath_prod_free (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i))) :
    (fixedPermutationLoopMeasure b v t σ).map (splitLoopPathSample b e) ≤
      (fixedPermutationLoopMeasure (b.withParticles m) v t τ).prod
        (freePermutationLoopMeasure (b.withParticles k) t κ) := by
  let E := splitLoopPathSample b e
  let F (p : LoopPathSample (b.withParticles m) × LoopPathSample (b.withParticles k)) :=
    loopSampleWeight (b.withParticles m) v t τ p.1 * freeLoopSampleWeight (b.withParticles k) t κ p.2
  let μ := loopPathReference b
  let ν := (loopPathReference (b.withParticles m)).prod (loopPathReference (b.withParticles k))
  have hE : MeasurePreserving E μ ν := measurePreserving_splitLoopPathSample b e
  let _ := sfinite_loopPathReference (b.withParticles m)
  let _ := sfinite_loopPathReference (b.withParticles k)
  have hProd : (fixedPermutationLoopMeasure (b.withParticles m) v t τ).prod
      (freePermutationLoopMeasure (b.withParticles k) t κ) = ν.withDensity F :=
    prod_withDensity (μ := loopPathReference (b.withParticles m)) (ν := loopPathReference (b.withParticles k))
      (measurable_loopSampleWeight (b.withParticles m) v t τ)
      (measurable_freeLoopSampleWeight (b.withParticles k) t κ)
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [hProd, Measure.map_apply E.measurable hS, fixedPermutationLoopMeasure,
    withDensity_apply _ (E.measurable hS), withDensity_apply _ hS,
    ← lintegral_indicator (E.measurable hS), ← lintegral_indicator hS]
  change (∫⁻ p, (E ⁻¹' S).indicator (loopSampleWeight b v t σ) p ∂μ) ≤
    (∫⁻ p, S.indicator F p ∂ν)
  rw [← hE.lintegral_comp_emb E.measurableEmbedding]
  apply lintegral_mono
  intro p
  change (E ⁻¹' S).indicator (loopSampleWeight b v t σ) p ≤ S.indicator F (E p)
  by_cases hp : E p ∈ S
  · rw [Set.indicator_of_mem (show p ∈ E ⁻¹' S from hp), Set.indicator_of_mem hp]
    exact loopSampleWeight_le_bath_mul_free b v ht e σ τ κ hb hc p
  · simp only [Set.indicator_of_notMem (show p ∉ E ⁻¹' S from hp),
      Set.indicator_of_notMem hp, le_refl]

set_option maxHeartbeats 550000 in
/-- Each nonnegative weight of a selected cycle family has mass bounded by
the bath partition integral times its free cycle-family integral. -/
theorem lintegral_fixedPermutationLoopMeasure_deleted_test_le (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 ≤ t) {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles)
    (σ : Equiv.Perm (Fin b.particles)) (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k))
    (hb : ∀ i, σ (e (.inl i)) = e (.inl (τ i))) (hc : ∀ i, σ (e (.inr i)) = e (.inr (κ i)))
    (test : LoopPathSample (b.withParticles k) → ℝ≥0∞) (hTest : Measurable test) :
    (∫⁻ p, test (splitLoopPathSample b e p).2 ∂fixedPermutationLoopMeasure b v t σ) ≤
      fixedPermutationLoopMeasure (b.withParticles m) v t τ univ *
        ∫⁻ q, test q ∂freePermutationLoopMeasure (b.withParticles k) t κ := by
  let E := splitLoopPathSample b e
  let μ := fixedPermutationLoopMeasure b v t σ
  let bath := fixedPermutationLoopMeasure (b.withParticles m) v t τ
  let free := freePermutationLoopMeasure (b.withParticles k) t κ
  have hM : Measurable (fun p : LoopPathSample (b.withParticles m) ×
      LoopPathSample (b.withParticles k) ↦ test p.2) := hTest.comp measurable_snd
  let _ := sfinite_loopPathReference (b.withParticles k)
  let _ : SFinite free := by dsimp [free, freePermutationLoopMeasure]; infer_instance
  calc
    _ = ∫⁻ p, test p.2 ∂μ.map E := (lintegral_map hM E.measurable).symm
    _ ≤ ∫⁻ p, test p.2 ∂bath.prod free :=
      lintegral_mono' (map_fixedPermutationLoopMeasure_le_bath_prod_free b v ht e σ τ κ hb hc)
        (fun _ ↦ le_rfl)
    _ = _ := by
      rw [lintegral_prod _ hM.aemeasurable]
      change (∫⁻ _p, (∫⁻ q, test q ∂free) ∂bath) = bath univ * ∫⁻ q, test q ∂free
      rw [lintegral_const, mul_comm]

/-- Join a bath permutation and a selected-cycle permutation in the
original label coordinates. -/
def loopPermutationOfBlocks {N m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N)
    (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin N) :=
  (e.symm.trans (Equiv.sumCongr τ κ)).trans e

@[simp]
theorem loopPermutationOfBlocks_apply_inl {N m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N)
    (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k)) (i : Fin m) :
    loopPermutationOfBlocks e τ κ (e (.inl i)) = e (.inl (τ i)) := by
  simp [loopPermutationOfBlocks]

@[simp]
theorem loopPermutationOfBlocks_apply_inr {N m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin N)
    (τ : Equiv.Perm (Fin m)) (κ : Equiv.Perm (Fin k)) (i : Fin k) :
    loopPermutationOfBlocks e τ κ (e (.inr i)) = e (.inr (κ i)) := by
  simp [loopPermutationOfBlocks]

set_option maxHeartbeats 550000 in
private theorem sum_bathLoopMass (b : Box) (v : Interaction) (T : Temperature) :
    (∑ τ : Equiv.Perm (Fin b.particles), fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) τ univ) =
      (b.particles.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T) := by
  let d := (b.particles.factorial : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.factorial_pos b.particles)
  have ht : 0 < T.val⁻¹ / 2 := div_pos (inv_pos.mpr T.property) (by positivity)
  have h := permutationLoopMeasure_univ b v ht
  rw [← interactionPartitionFunction_eq_symmetrizedCycleTrace b v T, permutationLoopMeasure,
    Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, ENNReal.ofReal_inv_of_pos hd] at h
  have hmap (τ : Equiv.Perm (Fin b.particles)) :
      ((fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) τ).map
        (fun p ↦ (τ, p))) univ = fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) τ univ := by
    have hpair : Measurable (fun p : LoopPathSample b ↦ (τ, p)) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_apply hpair MeasurableSet.univ, preimage_univ]
  simp only [hmap] at h
  rw [← ENNReal.ofReal_natCast, ← h, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top, one_mul]

set_option maxHeartbeats 550000 in
/-- With the selected labels and their closing permutation fixed, summing
over the bath permutations supplies its factorial-normalized physical
partition function. -/
theorem sum_deletedLoopTest_le_bathPartition (b : Box) (v : Interaction) (T : Temperature)
    {m k : ℕ} (e : Fin m ⊕ Fin k ≃ Fin b.particles) (κ : Equiv.Perm (Fin k))
    (test : LoopPathSample (b.withParticles k) → ℝ≥0∞) (hTest : Measurable test) :
    (∑ τ : Equiv.Perm (Fin m),
      ∫⁻ p, test (splitLoopPathSample b e p).2
        ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) (loopPermutationOfBlocks e τ κ)) ≤
      (m.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) v T) *
        ∫⁻ q, test q ∂freePermutationLoopMeasure (b.withParticles k) (T.val⁻¹ / 2) κ := by
  let t := T.val⁻¹ / 2
  let A := b.withParticles m
  let B := b.withParticles k
  let V := ∫⁻ q, test q ∂freePermutationLoopMeasure B t κ
  have ht : 0 ≤ t := div_nonneg (inv_nonneg.mpr T.property.le) (by positivity)
  calc
    _ ≤ ∑ τ : Equiv.Perm (Fin m), (fixedPermutationLoopMeasure A v t τ) univ * V := by
      apply Finset.sum_le_sum
      intro τ _
      exact lintegral_fixedPermutationLoopMeasure_deleted_test_le b v ht e
        (loopPermutationOfBlocks e τ κ) τ κ (loopPermutationOfBlocks_apply_inl e τ κ)
        (loopPermutationOfBlocks_apply_inr e τ κ) test hTest
    _ = _ := by rw [← Finset.sum_mul, sum_bathLoopMass A v T]

/-- The choices of removed labels when precisely `k` particles are removed. -/
abbrev loopSelectedLabels (N k : ℕ) :=
  ↥((Finset.univ : Finset (Fin N)).powersetCard k)

/-- Put the unselected labels in the bath and the selected labels in the
removed block. Both branches are indexed in the original torus. -/
def loopSelectedLabelsSplit {N k : ℕ} (a : loopSelectedLabels N k) :
    Fin (N - k) ⊕ Fin k ≃ Fin N := by
  classical
  let U := (a.val : Set (Fin N))
  have ha : Fintype.card U = k := (Fintype.card_coe a.val).trans
    (Finset.mem_powersetCard.mp a.property).2
  have hb : Fintype.card (Uᶜ : Set (Fin N)) = N - k := by
    have h := Fintype.card_congr (Equiv.Set.sumCompl U)
    rw [Fintype.card_sum, Fintype.card_fin, ha] at h
    omega
  exact ((Fintype.equivFinOfCardEq hb).symm.sumCongr (Fintype.equivFinOfCardEq ha).symm).trans
    ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl U))

theorem loopSelectedLabelsSplit_inr_mem {N k : ℕ} (a : loopSelectedLabels N k) (i : Fin k) :
    loopSelectedLabelsSplit a (.inr i) ∈ a.val := by
  exact (show {j : Fin N // j ∈ a.val} from (Fintype.equivFinOfCardEq
    ((Fintype.card_coe a.val).trans (Finset.mem_powersetCard.mp a.property).2)).symm i).property

set_option maxHeartbeats 650000 in
/-- Sum the removal bound over the choices of selected labels and over the
two induced permutations. After the factorials cancel, the only partition
function on the right is that of the interacting bath. A test may vanish
when the selected permutation contains cycles exceeding the cutoff. -/
theorem sum_selectedLoopTests_le_bathPartition (b : Box) (v : Interaction) (T : Temperature)
    {k : ℕ} (hk : k ≤ b.particles)
    (test : Equiv.Perm (Fin k) → LoopPathSample (b.withParticles k) → ℝ≥0∞)
    (hTest : ∀ κ, Measurable (test κ)) :
    (k.factorial : ℝ≥0∞) *
      (∑ a : loopSelectedLabels b.particles k, ∑ κ : Equiv.Perm (Fin k),
        ∑ τ : Equiv.Perm (Fin (b.particles - k)),
          ∫⁻ p, test κ (splitLoopPathSample b (loopSelectedLabelsSplit a) p).2
            ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2)
              (loopPermutationOfBlocks (loopSelectedLabelsSplit a) τ κ)) ≤
    (b.particles.factorial : ℝ≥0∞) *
      ENNReal.ofReal (interactionPartitionFunction (b.withParticles (b.particles - k)) v T) *
        ∑ κ : Equiv.Perm (Fin k),
          ∫⁻ q, test κ q ∂freePermutationLoopMeasure (b.withParticles k) (T.val⁻¹ / 2) κ := by
  let N := b.particles
  let m := N - k
  let Z := ENNReal.ofReal (interactionPartitionFunction (b.withParticles m) v T)
  let V (κ : Equiv.Perm (Fin k)) :=
    ∫⁻ q, test κ q ∂freePermutationLoopMeasure (b.withParticles k) (T.val⁻¹ / 2) κ
  have hCard : Fintype.card (loopSelectedLabels N k) = N.choose k := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hFac : ((N.choose k : ℕ) : ℝ≥0∞) * (k.factorial : ℝ≥0∞) * (m.factorial : ℝ≥0∞) =
      (N.factorial : ℝ≥0∞) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  calc
    _ ≤ (k.factorial : ℝ≥0∞) *
        ∑ _a : loopSelectedLabels N k, ∑ κ : Equiv.Perm (Fin k), (m.factorial : ℝ≥0∞) * Z * V κ := by
      apply mul_le_mul' le_rfl
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro κ _
      exact sum_deletedLoopTest_le_bathPartition b v T (loopSelectedLabelsSplit a) κ (test κ) (hTest κ)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul]
      calc
        _ = (((N.choose k : ℕ) : ℝ≥0∞) * (k.factorial : ℝ≥0∞) * (m.factorial : ℝ≥0∞)) *
            Z * (∑ κ : Equiv.Perm (Fin k), V κ) := by ac_rfl
        _ = _ := by rw [hFac]

end
end BoseEinstein
