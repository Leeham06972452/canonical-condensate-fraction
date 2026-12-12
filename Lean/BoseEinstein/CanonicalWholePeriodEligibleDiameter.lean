import BoseEinstein.CanonicalLongOccupationTerminalCount
import BoseEinstein.MarkedSegmentWholePeriodExtraction

/-! Physical diameter failures of eligible odd-period segments. -/

namespace BoseEinstein

open Classical MeasureTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open MarkedSegment
open scoped ENNReal
open private measurableSet_canonicalTerminalLongLabel from BoseEinstein.CanonicalTerminalLongMarkMass

noncomputable section

private def wholePeriodPieceFromHalves (b : Box) (σ : Equiv.Perm (Fin b.particles)) (k : ℕ)
    (i : Fin b.particles) (n : Fin (2 * halfPieces k)) (u : Time)
    (ω : Bool → ConfigurationPath b.particles b.side) : Torus b.side :=
  let slot := wholePeriodPieceSlot σ k i n.val
  ω (!slot.1) u slot.2

/-- Some pair of points of the actual odd-period segment is farther apart
than the torus distance cutoff. Each piece is read from its midpoint, which
preserves its set of positions when it is traversed in reverse. -/
def canonicalWholePeriodDiameterFail (b : Box) (T : Temperature) (k : ℕ) (R : ℝ)
    (i : Fin b.particles) (p : CanonicalLoopSample b) : Prop :=
  ∃ n m : Fin (2 * halfPieces k), ∃ s u : Time,
    R < torusDistance b.side
      (wholePeriodPieceFromHalves b p.1 k i n s (fun a ↦ canonicalLoopHalfPath b T a p))
      (wholePeriodPieceFromHalves b p.1 k i m u (fun a ↦ canonicalLoopHalfPath b T a p))

set_option maxHeartbeats 1200000 in
theorem measurableSet_canonicalWholePeriodDiameterFail (b : Box) (T : Temperature)
    (k : ℕ) (R : ℝ) (i : Fin b.particles) :
    MeasurableSet {p | canonicalWholePeriodDiameterFail b T k R i p} := by
  let H := Bool → ConfigurationPath b.particles b.side
  let F (p : CanonicalLoopSample b) (a : Bool) := canonicalLoopHalfPath b T a p
  let U (σ : Equiv.Perm (Fin b.particles)) : Set H := {ω |
    ∃ n m : Fin (2 * halfPieces k), ∃ s u : Time,
      R < torusDistance b.side (wholePeriodPieceFromHalves b σ k i n s ω)
        (wholePeriodPieceFromHalves b σ k i m u ω)}
  have hF : Measurable F := Measurable.of_eval (measurable_canonicalLoopHalfPath b T)
  have hU (σ) : IsOpen (U σ) := by
    have hPiece (n : Fin (2 * halfPieces k)) (s : Time) :
        Continuous (wholePeriodPieceFromHalves b σ k i n s) :=
      (continuous_apply _).comp ((continuous_eval_const s).comp (continuous_apply _))
    have hUnion : U σ = ⋃ n, ⋃ m, ⋃ s, ⋃ u, {ω : H | R < torusDistance b.side
        (wholePeriodPieceFromHalves b σ k i n s ω) (wholePeriodPieceFromHalves b σ k i m u ω)} := by
      ext ω
      simp only [U, mem_ofPred_eq, mem_iUnion]
    rw [hUnion]
    refine isOpen_iUnion fun n ↦ isOpen_iUnion fun m ↦ isOpen_iUnion fun s ↦ isOpen_iUnion fun u ↦ ?_
    let xy (ω : H) : Torus b.side × Torus b.side :=
      (wholePeriodPieceFromHalves b σ k i n s ω, wholePeriodPieceFromHalves b σ k i m u ω)
    have hxy : Continuous xy := (hPiece n s).prodMk (hPiece m u)
    have hd : Continuous (fun ω : H ↦ torusDistance b.side (xy ω).1 (xy ω).2) :=
      (continuous_torusDistance b.side).comp hxy
    change IsOpen {ω : H | (fun _ : H ↦ R) ω < (fun ω : H ↦ torusDistance b.side (xy ω).1 (xy ω).2) ω}
    exact isOpen_lt continuous_const hd
  have hUnion : {p | canonicalWholePeriodDiameterFail b T k R i p} =
      ⋃ σ : Equiv.Perm (Fin b.particles), Prod.fst ⁻¹' {σ} ∩ F ⁻¹' U σ := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · exact fun h ↦ ⟨p.1, rfl, h⟩
    · rintro ⟨σ, hσ, h⟩
      subst σ
      exact h
  rw [hUnion]
  exact MeasurableSet.iUnion fun σ ↦ (measurable_fst (measurableSet_singleton σ)).inter
    (hF (hU σ).measurableSet)

/-- The actual phase-zero candidates whose selected odd-period segment
fails the physical diameter cutoff. -/
def canonicalTerminalLargeDiameterLabels (b : Box) (T : Temperature) (A : Set (Torus b.side))
    (Q k : ℕ) (R : ℝ) (p : CanonicalLoopSample b) : Finset (Fin b.particles) :=
  (canonicalTerminalLongLabels b A Q p).filter fun i ↦ canonicalWholePeriodDiameterFail b T k R i p

/-- Eligible phase-zero marks whose full odd-period segment passes the diameter cutoff. -/
def canonicalTerminalShortDiameterEligibleLabels (b : Box) (T : Temperature) (A : Set (Torus b.side))
    (Q k : ℕ) (R : ℝ) (p : CanonicalMarkedLoopSample b) : Finset (Fin b.particles) :=
  (eligibleCenters p.1.1 (halfPieces k) (canonicalTerminalLongLabels b A Q p.1) p.2).filter
    fun i ↦ ¬canonicalWholePeriodDiameterFail b T k R i p.1

/-- The actual eligible population splits into short- and large-diameter
segments at the prescribed cutoff, including the equality boundary. -/
theorem canonicalTerminalEligibleCount_eq_short_add_large (b : Box) (T : Temperature)
    (A : Set (Torus b.side)) (Q k : ℕ) (R : ℝ) (p : CanonicalMarkedLoopSample b) :
    canonicalTerminalEligibleCount b A Q (halfPieces k) p =
      (canonicalTerminalShortDiameterEligibleLabels b T A Q k R p).card +
      (eligibleCenters p.1.1 (halfPieces k) (canonicalTerminalLargeDiameterLabels b T A Q k R p.1) p.2).card := by
  rw [canonicalTerminalEligibleCount_eq_card, ← Nat.cast_add]
  let S := eligibleCenters p.1.1 (halfPieces k) (canonicalTerminalLongLabels b A Q p.1) p.2
  let F i := canonicalWholePeriodDiameterFail b T k R i p.1
  change (S.card : ℝ) = _
  have hLarge : eligibleCenters p.1.1 (halfPieces k)
      (canonicalTerminalLargeDiameterLabels b T A Q k R p.1) p.2 = S.filter F := by
    ext i
    unfold S F canonicalTerminalLargeDiameterLabels
    simp [and_right_comm]
  rw [hLarge, canonicalTerminalShortDiameterEligibleLabels]
  exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (p := F)).symm.trans
    (Nat.add_comm _ _)

/-- The exact canonical factorial expression controlling too many
large-diameter eligible segments before the free-string comparison. -/
theorem canonicalMarkedLoop_measure_manyEligibleLargeDiameter_le (b : Box) (v : Interaction)
    (T : Temperature) {A : Set (Torus b.side)} (hA : MeasurableSet A) (Q k offset : ℕ)
    (R : ℝ) (α : Icc (0 : ℝ) 1) (n : ℕ) :
    canonicalMarkedLoopMeasure b v T α {p | n ≤ (eligibleCenters p.1.1 (halfPieces k)
      (canonicalTerminalLargeDiameterLabels b T A Q k R p.1) p.2).card} ≤
      ∫⁻ p, ∑ S ∈ admissibleCollections p.1 (halfPieces k) offset
        (canonicalTerminalLargeDiameterLabels b T A Q k R p) n,
        ∏ _i ∈ S, (unitInterval.toNNReal α : ℝ≥0∞) ∂canonicalLoopMeasure b v T := by
  let C := canonicalTerminalLargeDiameterLabels b T A Q k R
  apply prod_markLaw_manyEligible_le
  let E (i : Fin b.particles) : Set (CanonicalMarkedLoopSample b) :=
    {p | i ∈ C p.1 ∧ Eligible p.1.1 (halfPieces k) p.2 i}
  have hE (i : Fin b.particles) : MeasurableSet (E i) := by
    have hC : MeasurableSet {p | i ∈ C p} := by
      simp only [C, canonicalTerminalLargeDiameterLabels, Finset.mem_filter, ofPred_and]
      exact (measurableSet_canonicalTerminalLongLabel b hA Q i).inter
        (measurableSet_canonicalWholePeriodDiameterFail b T k R i)
    exact (measurable_fst hC).inter ((measurable_fst.fst.prodMk measurable_snd)
      (MeasurableSet.of_discrete (s := {q : Equiv.Perm (Fin b.particles) × (Fin b.particles → Bool) |
        Eligible q.1 (halfPieces k) q.2 i})))
  have hCount (p : CanonicalMarkedLoopSample b) :
      (eligibleCenters p.1.1 (halfPieces k) (C p.1) p.2).card = ∑ i, if p ∈ E i then 1 else 0 := by
    have hFilter : eligibleCenters p.1.1 (halfPieces k) (C p.1) p.2 =
        Finset.univ.filter (fun i ↦ p ∈ E i) := by
      ext i
      simp [E]
    rw [hFilter, Finset.card_filter]
  change MeasurableSet {p : CanonicalMarkedLoopSample b |
    n ≤ (eligibleCenters p.1.1 (halfPieces k) (C p.1) p.2).card}
  simp_rw [hCount]
  exact measurableSet_le measurable_const
    (Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.ite (hE i) measurable_const)

end
end BoseEinstein
