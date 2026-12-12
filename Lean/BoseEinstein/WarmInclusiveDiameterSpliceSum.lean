import BoseEinstein.WarmInclusiveDiameterCoefficient

/-! # Simultaneous bath bound for the canonical diameter coefficient -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 2200000 in
/-- The normalized canonical diameter coefficient is bounded by the sum
of simultaneous open bath splices with the exact removed-label factor. -/
theorem factorial_partition_mul_wholePeriodDiameterCoefficient_le_bathSplice
    (b : Box) (v : Interaction) (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) {Q k : ℕ} (hPQ : halfPieces k ≤ Q) (R : ℝ)
    (α : Icc (0 : ℝ) 1) (n : ℕ) :
    let B := b.withParticles (b.particles - n * halfPieces k)
    let K := Function.uncurry (wholePeriodCenteredPinMass b.side T k A R α)
    (b.particles.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T) *
      ((n.factorial : ℝ≥0∞) * ∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
          (canonicalTerminalLargeDiameterLabels b T A Q k R p) n,
        ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T) ≤
      (b.particles.descFactorial (n * halfPieces k) : ℝ≥0∞) *
        ∑ e : Fin n ↪ Fin B.particles, ∑ σ : Equiv.Perm (Fin B.particles),
          wholePeriodOpenBathSplice B v T e σ K := by
  intro B K
  let valid := wholePeriodDiameterFamily b Q k
  let f := wholePeriodDiameterBranchWeight b v T A k R α
  let g (e : Fin n ↪ Fin B.particles) (σ : Equiv.Perm (Fin B.particles)) :=
    wholePeriodOpenBathSplice B v T e σ K
  have hLocal (p : CenteredInclusiveOrder b.particles k n) (hv : valid p.val.1 (Finset.univ.map p.val.2)) :
      f p.val.1 (Finset.univ.map p.val.2) ≤ g p.asOpenFamily.rawRoot
        (p.asOpenFamily.rawPerm (by unfold halfPieces; omega)) := by
    let S := Finset.univ.map p.val.2
    have hCuts := wholePeriodDiameterFamily_inclusive b hPQ p.val.1 S hv
    let C := wholePeriodCenteredCollection p.val.1 k S hCuts
    let hInclusive := wholePeriodCenteredCollection_inclusive p.val.1 k S hCuts
    let e : Fin n ≃ S :=
      Equiv.ofBijective (fun i ↦ ⟨p.val.2 i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun _ _ h ↦ p.val.2.injective (congrArg Subtype.val h), by
          intro i
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
          exact ⟨j, Subtype.ext hj⟩⟩
    let a : Fin n ≃ C.starts := e.trans (Finset.equivMap (wholePeriodCenteredStart p.val.1 k).toEmbedding S)
    have hSame : C.openFamily a hInclusive = p.asOpenFamily := Subtype.ext rfl
    have hWeight := wholePeriodDiameterBranchWeight_le_rawBathSplice b v T p.val.1 k S hCuts hA R α a
    change f p.val.1 S ≤ g (C.openFamily a hInclusive).rawRoot ((C.openFamily a hInclusive).rawPerm C.length_pos) at hWeight
    rw [hSame] at hWeight
    exact hWeight
  have hBound := factorial_mul_sum_centeredInclusive_le_bath valid
    (wholePeriodDiameterFamily_inclusive b hPQ) f g hLocal
  let I := ∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k + 1) (k + 1)
        (canonicalTerminalLargeDiameterLabels b T A Q k R p) n,
      ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T
  change (b.particles.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T) *
    ((n.factorial : ℝ≥0∞) * I) ≤ _
  rw [show (b.particles.factorial : ℝ≥0∞) * ENNReal.ofReal (interactionPartitionFunction b v T) *
      ((n.factorial : ℝ≥0∞) * I) = (n.factorial : ℝ≥0∞) *
        ((b.particles.factorial : ℝ≥0∞) * (ENNReal.ofReal (interactionPartitionFunction b v T) * I)) by ac_rfl]
  rw [factorial_partition_mul_wholePeriodDiameterCoefficient_eq_branchSum b v T hZ hA Q k R α n]
  exact hBound

end
end BoseEinstein
