import BoseEinstein.CanonicalSubperiodTerminalRootFreeSum
import BoseEinstein.CanonicalSubperiodTerminalUnaryIntegrability

/-! # The normalized terminal profile as a root-free assignment sum -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Pos" => Torus b.side
local notation "Ω" => SubperiodRemainder b
local notation "labelLaw" => canonicalSubperiodTerminalAssignmentUnaryDeletion v l hr radius regularity
  clearance anchorCap visitorCap baseline fill

set_option maxHeartbeats 1800000 in
/-- The normalized terminal unary profile is the global root-free
assignment sum. Each nominated label carries the endpoint-cell
normalization once, and the original canonical factor multiplies the sum. -/
theorem canonicalSubperiodTerminalUnaryRemainderMeasure_eq_rootFreeSum
    (hl : 0 < l) (T : Temperature) (keep : SubperiodTerminalRetention b)
    (hKeep : ∀ t (a : SubperiodTerminalAssignment t), MeasurableSet {p | a ∈ keep t p})
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (width : ℝ) {α : ℝ} (hα : 0 < α)
    (Q : Set Pos) (hVol : 0 < (volume : Measure Pos).real Q) :
    let scale := (ENNReal.ofReal (α * (volume : Measure Pos).real Q))⁻¹
    let normalization := (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
      (b.particles.factorial : ℝ≥0∞)⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹
    canonicalSubperiodTerminalUnaryRemainderMeasure v l hr radius regularity clearance anchorCap visitorCap
      baseline fill T keep q width α Q =
      normalization • ∑ p : SubperiodRootFreeAssignment b, ∑ i : SubperiodRootFreeLabel b p,
        let t := subperiodRootFreeAssignment_tag b p i
        let a := subperiodRootFreeAssignment_assign b p i
        (labelLaw t a q width Q {z | a ∈ keep t z} scale).map (Sigma.mk t) := by
  intro scale normalization
  rw [canonicalSubperiodTerminalUnaryRemainderMeasure_eq_labelSum v l hr radius regularity clearance
    anchorCap visitorCap baseline fill hl T keep hKeep q width hα Q hVol
    (fun p a _ ↦ integrable_subperiodTerminalAssignmentWeight b v l hr radius regularity clearance
      anchorCap visitorCap baseline fill hl hq hq₁ p.1 a p.2)
    (fun p a _ ↦ integrable_subperiodTerminalRetainedUnaryRaw b v hr radius regularity clearance
      anchorCap visitorCap baseline fill p.1 a p.2 width)]
  dsimp only
  change scale • (normalization • ∑ t : SubperiodRemainderTag b,
      (∑ a : SubperiodTerminalAssignment t, labelLaw t a q width Q {z | a ∈ keep t z} 1).map
        (Sigma.mk t)) = _
  rw [smul_comm scale normalization]
  congr 1
  rw [← sum_subperiodTaggedTerminalAssignment_eq_rootFree b (fun t a ↦
    (labelLaw t a q width Q {z | a ∈ keep t z} scale).map (Sigma.mk t))]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have he : Measurable (Sigma.mk t : SubperiodRemainderFibre b t → Ω) :=
    Measurable.of_le_map (iInf_le _ t)
  ext A hA
  rw [Measure.smul_apply, Measure.map_apply he hA, Measure.finsetSum_apply, Measure.finsetSum_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Measure.map_apply he hA]
  simp only [canonicalSubperiodTerminalAssignmentUnaryDeletion, Measure.smul_apply, one_smul, smul_eq_mul]

end
end BoseEinstein
