import BoseEinstein.WarmInclusiveSegmentOrderedSum
import BoseEinstein.FiniteCycleInsertion

/-! # Canonical normalization of the inclusive diameter coefficient -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

noncomputable section

open private not_pow_apply_eq_of_lt_rootedCycleLength from BoseEinstein.CanonicalTerminalLongMarkMass

theorem measurable_canonicalWholePeriodMarkPieces (b : Box) (T : Temperature) (k : ℕ)
    (i : Fin b.particles) :
    Measurable (canonicalWholePeriodMarkPieces b T k i) := by
  apply measurable_pi_iff.mpr
  intro n
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  apply measurable_pi_iff.mpr
  intro _j
  apply measurable_from_prod_countable_right
  intro σ
  let q := wholePeriodPieceSlot σ k i n.val
  change Measurable (fun p : LoopPathSample b ↦ canonicalLoopHalfPath b T (!q.1) (σ, p)
    (if q.1 then reverseTime s else s) q.2)
  exact (measurable_pi_apply q.2).comp
    ((ContinuousMap.measurable_eval _).comp
      ((measurable_canonicalLoopHalfPath b T (!q.1)).comp (measurable_const.prodMk measurable_id)))

/-- Before reading positions, eligibility for the coefficient depends only
on the cycle lengths and the physical inclusive segment windows. -/
def wholePeriodDiameterFamily (b : Box) (Q k : ℕ)
    (σ : Equiv.Perm (Fin b.particles)) (S : Finset (Fin b.particles)) : Prop :=
  (∀ i ∈ S, Q < rootedCycleLength σ i) ∧
    (S : Set (Fin b.particles)).PairwiseDisjoint (orbitWindow σ (k + 1) (halfPieces k + 1))

theorem wholePeriodDiameterFamily_inclusive (b : Box) {Q k : ℕ} (hPQ : halfPieces k ≤ Q)
    (σ : Equiv.Perm (Fin b.particles)) (S : Finset (Fin b.particles))
    (h : wholePeriodDiameterFamily b Q k σ S) :
    Function.Injective (fun q : S × Fin (2 * halfPieces k + 1) ↦ wholeCut σ k q.1.val q.2.val) := by
  have hA : S ∈ admissibleCollections σ (halfPieces k + 1) (k + 1) Finset.univ S.card :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, h.2⟩
  apply injective_wholeCut_of_mem_inclusive_admissible hA
  intro i hi j hj hjP
  exact not_pow_apply_eq_of_lt_rootedCycleLength σ i hj ((hjP.trans hPQ).trans_lt (h.1 i hi))

theorem mem_admissibleCollections_long_univ (b : Box) (Q k n : ℕ) (p : CanonicalLoopSample b)
    (S : Finset (Fin b.particles)) :
    S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1) (canonicalTerminalLongLabels b univ Q p) n ↔
      S ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard n ∧ wholePeriodDiameterFamily b Q k p.1 S := by
  simp only [admissibleCollections, Finset.mem_filter, Finset.mem_powersetCard, wholePeriodDiameterFamily]
  have h (i : Fin b.particles) : i ∈ canonicalTerminalLongLabels b univ Q p ↔ Q < rootedCycleLength p.1 i := by
    simp [canonicalTerminalLongLabels]
  constructor
  · rintro ⟨⟨hSub, hCard⟩, hDisjoint⟩
    exact ⟨⟨Finset.subset_univ _, hCard⟩, fun i hi ↦ (h i).mp (hSub hi), hDisjoint⟩
  · rintro ⟨⟨_, hCard⟩, hLong, hDisjoint⟩
    exact ⟨⟨fun i hi ↦ (h i).mpr (hLong i hi), hCard⟩, hDisjoint⟩

/-- The chronological diameter product at a fixed permutation and
unordered family of original labels. -/
def wholePeriodDiameterBranchWeight (b : Box) (v : Interaction) (T : Temperature)
    (A : Set (Torus b.side)) (k : ℕ) (R : ℝ) (α : Icc (0 : ℝ) 1)
    (σ : Equiv.Perm (Fin b.particles)) (S : Finset (Fin b.particles)) : ℝ≥0∞ :=
  ∫⁻ q, ∏ i ∈ S, wholePeriodMarkPieceWeight b.side k A R α
      (canonicalWholePeriodMarkPieces b T k i (σ, q))
    ∂fixedPermutationLoopMeasure b v (T.val⁻¹ / 2) σ

set_option maxHeartbeats 1250000 in
/-- Undo the normalization of the actual canonical coefficient and read
each admissible family in its original permutation branch. -/
theorem factorial_partition_mul_wholePeriodDiameterCoefficient_eq_branchSum
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (Q k : ℕ) (R : ℝ)
    (α : Icc (0 : ℝ) 1) (n : ℕ) :
    (b.particles.factorial : ℝ≥0∞) * (ENNReal.ofReal (interactionPartitionFunction b v T) *
      ∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
          (canonicalTerminalLargeDiameterLabels b T A Q k R p) n,
        ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T) =
    ∑ σ : Equiv.Perm (Fin b.particles), ∑ S ∈ (Finset.univ : Finset (Fin b.particles)).powersetCard n,
      if wholePeriodDiameterFamily b Q k σ S then wholePeriodDiameterBranchWeight b v T A k R α σ S else 0 := by
  let P := (Finset.univ : Finset (Fin b.particles)).powersetCard n
  let W (i : Fin b.particles) (p : CanonicalLoopSample b) :=
    wholePeriodMarkPieceWeight b.side k A R α (canonicalWholePeriodMarkPieces b T k i p)
  let F (S : Finset (Fin b.particles)) (p : CanonicalLoopSample b) :=
    if wholePeriodDiameterFamily b Q k p.1 S then ∏ i ∈ S, W i p else 0
  have hF (S : Finset (Fin b.particles)) : Measurable (F S) := by
    apply Measurable.ite
    · exact measurable_fst (MeasurableSet.of_discrete (s := {σ | wholePeriodDiameterFamily b Q k σ S}))
    · exact Finset.measurable_fun_prod _ fun i _ ↦
        (measurable_wholePeriodMarkPieceWeight b.side k hA R α).comp (measurable_canonicalWholePeriodMarkPieces b T k i)
    · exact measurable_const
  rw [lintegral_canonicalWholePeriodDiameterCoefficient_eq_pieceWeights]
  have hSum (p : CanonicalLoopSample b) :
      (∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
        (canonicalTerminalLongLabels b univ Q p) n, ∏ i ∈ S, W i p) = ∑ S ∈ P, F S p := by
    have he : admissibleCollections p.1 (halfPieces k + 1) (k + 1) (canonicalTerminalLongLabels b univ Q p) n =
        P.filter (wholePeriodDiameterFamily b Q k p.1) := by
      ext S
      exact (mem_admissibleCollections_long_univ b Q k n p S).trans Finset.mem_filter.symm
    rw [he, Finset.sum_filter]
  rw [lintegral_congr (μ := canonicalLoopMeasure b v T) hSum]
  rw [factorial_partition_mul_lintegral_canonicalLoopMeasure b v T hZ
    (Finset.measurable_fun_sum _ fun S _ ↦ hF S)]
  apply Finset.sum_congr rfl
  intro σ _
  rw [lintegral_finsetSum P (f := fun S q ↦ F S (σ, q))
    (fun S _ ↦ (hF S).comp (measurable_const.prodMk measurable_id))]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : wholePeriodDiameterFamily b Q k σ S <;> simp [F, h, wholePeriodDiameterBranchWeight, W]

end
end BoseEinstein
