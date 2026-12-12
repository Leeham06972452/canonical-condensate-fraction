import BoseEinstein.WarmTransportGlobalNamedDeletion

/-! Total variation of the reserved-name loss under the original terminal law. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere
open scoped ENNReal

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "law" => warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors
local notation "moving" => warmTransportGlobalMovingNamedDeletion (T := T) (k := k) v r reg clearance cap visitors
local notation "reserved" => warmTransportGlobalReservedNamedDeletion (T := T) (k := k) v r reg clearance cap visitors

/-- Removing the reserved mark from the original canonical terminal law
costs exactly the mass of its reserved-name contribution. -/
theorem warmTransportGlobalMovingNamedDeletion_totalVariation {α q ρ : ℝ} {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) [IsFiniteMeasure (law α q home U ρ)] :
    ∃ (hMoving : IsFiniteMeasure (moving α q ρ home U)),
      letI := hMoving
      ((law α q home U ρ).toSignedMeasure - (moving α q ρ home U).toSignedMeasure).totalVariation univ =
        reserved α q ρ home U univ := by
  let L := law α q home U ρ
  let M := moving α q ρ home U
  let R := reserved α q ρ home U
  have hEq : L = M + R := warmTransportTerminalDeletionLaw_eq_moving_add_reserved v r reg clearance cap visitors
    α q ρ hHome hU
  let hM : IsFiniteMeasure M := isFiniteMeasure_of_le L (by rw [hEq]; exact Measure.le_add_right le_rfl)
  let hR : IsFiniteMeasure R := isFiniteMeasure_of_le L (by rw [hEq]; exact Measure.le_add_left le_rfl)
  let _ := hR
  refine ⟨hM, ?_⟩
  let _ := hM
  have hSignedEq : L.toSignedMeasure = (M + R).toSignedMeasure := by
    ext S hS
    rw [Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS]
    exact congrArg (fun μ : Measure (WholePeriodCanonicalRemainder b T k) ↦ μ.real S) hEq
  have hSigned : L.toSignedMeasure - M.toSignedMeasure = R.toSignedMeasure := by
    rw [hSignedEq, Measure.toSignedMeasure_add]
    abel
  change (L.toSignedMeasure - M.toSignedMeasure).totalVariation univ = R univ
  rw [hSigned, SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]

/-- The difference from the moving law is bounded by one reserved mark
under the original weighted physical probability law. -/
theorem warmTransportGlobalMovingNamedDeletion_totalVariation_le {α q ρ : ℝ} (hα : 0 < α)
    {home U : Set X} (hHome : MeasurableSet home) (hU : MeasurableSet U)
    [IsFiniteMeasure (law α q home U ρ)]
    (hProb : IsProbabilityMeasure (warmTransportClosedEnvironmentMeasure b T k v r reg clearance cap visitors α q)) :
    ∃ (hMoving : IsFiniteMeasure (moving α q ρ home U)),
      letI := hMoving
      ((law α q home U ρ).toSignedMeasure - (moving α q ρ home U).toSignedMeasure).totalVariation univ ≤
        (ENNReal.ofReal ρ)⁻¹ * ((volume : Measure X) U)⁻¹ * (ENNReal.ofReal α)⁻¹ := by
  obtain ⟨hMoving, hTV⟩ := warmTransportGlobalMovingNamedDeletion_totalVariation (T := T) (k := k)
    v r reg clearance cap visitors (α := α) (q := q) (ρ := ρ) hHome hU
  exact ⟨hMoving, hTV.trans_le
    (warmTransportGlobalReservedNamedDeletion_univ_le v r reg clearance cap visitors hα q ρ home U hProb)⟩

end
end BoseEinstein
