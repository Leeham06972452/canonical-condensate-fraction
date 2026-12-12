import BoseEinstein.WarmTransportProfileMeasure
import BoseEinstein.WarmTransportTaggedDeletion

/-! The normalized endpoint law is a scalar multiple of exact tagged deletion. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere
open scoped ENNReal

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Rem" => WholePeriodCanonicalRemainder b T k
local notation "κ" => wholePeriodCanonicalRemainderReference b T k v
local notation "profile" => wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors
local notation "tagged" => wholePeriodCanonicalTerminalDeletion b T k v r reg clearance cap visitors
local notation "law" => warmTransportTerminalDeletionLaw b T k v r reg clearance cap visitors

/-- Endpoint averaging and density-one scaling give the exact factors
multiplying the selected-record pushforward. -/
theorem warmTransportTerminalDeletionLaw_eq_smul_tagged (α q : ℝ) (home U : Set X)
    (hHome : MeasurableSet home) (hU : MeasurableSet U) (ρ : ℝ) :
    law α q home U ρ = ((ENNReal.ofReal ρ)⁻¹ * ((volume : Measure X) U)⁻¹) • tagged α q home U := by
  let mass (p : Rem) := ∫⁻ x in U, profile q home x p
  have hMass : Measurable mass :=
    (measurable_wholePeriodCanonicalTerminalProfile_joint b T k v r reg clearance cap visitors q home hHome).lintegral_prod_right'
  rw [wholePeriodCanonicalTerminalDeletion_eq_withDensity b T k v r reg clearance cap visitors α q home U hHome hU]
  unfold warmTransportTerminalDeletionLaw
  have hLin (p : Rem) : (∫⁻ x, profile q home x p ∂terminalEndpointMeasure volume U) =
      ((volume : Measure X) U)⁻¹ * mass p := by
    rw [terminalEndpointMeasure, lintegral_smul_measure]
    rfl
  simp_rw [hLin, ← mul_assoc]
  exact withDensity_smul _ hMass

end
end BoseEinstein
