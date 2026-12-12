import BoseEinstein.OpenArmWholePeriodOpenRootFactorization
import BoseEinstein.OpenArmSplitSubperiodAssignmentMass

/-! The affinity of one physical whole-period recorded branch. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OAI.HardSphere
open scoped ENNReal Classical

open private rpow_half_mul_le_arithmeticMean from BoseEinstein.OpenArmSplitSubperiodAssignmentMass

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
variable [Fintype s.Exterior] [Fintype s.Exposed]

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "ν" => s.rootRemovedFreezeRecordMeasure t.frozen t.root
local notation "weight" => fun x y q ↦ s.openRootPositiveBranchWeight t v x y r reg clearance cap visitors fill q t.selection

omit [Fintype s.Exposed] in
/-- Exact product identity for the physical branch on the crossed open
ends and on the two closed diagonals. -/
theorem openRootPositiveBranchWeight_mul_swap (q : ℝ) (x y : Torus b.side) (z : Z) :
    weight x x q z * weight y y q z = weight x y q z * weight y x q z := by
  simp only [s.openRootPositiveBranchWeight_eq_common_mul_endpointFactors]
  ac_rfl

/-- The diagonal weight on one physical record fibre has affinity bounded
by the mean of the two original crossed open selected branch masses. -/
theorem lintegral_openRootPositiveBranchWeight_affinity_le (q : ℝ) (x y : Torus b.side) :
    (∫⁻ z, (weight x x q z * weight y y q z) ^ (1 / 2 : ℝ) ∂ν) ≤
      (2 : ℝ≥0∞)⁻¹ * ((∫⁻ z, weight x y q z ∂ν) + ∫⁻ z, weight y x q z ∂ν) := by
  have hXY := s.measurable_openRootPositiveBranchWeight t v x y r reg clearance cap visitors fill q t.selection
  have hYX := s.measurable_openRootPositiveBranchWeight t v y x r reg clearance cap visitors fill q t.selection
  calc
    _ ≤ ∫⁻ z, (2 : ℝ≥0∞)⁻¹ * (weight x y q z + weight y x q z) ∂ν := by
      apply lintegral_mono
      intro z
      change (weight x x q z * weight y y q z) ^ (1 / 2 : ℝ) ≤ (2 : ℝ≥0∞)⁻¹ * (weight x y q z + weight y x q z)
      rw [s.openRootPositiveBranchWeight_mul_swap t v r reg clearance cap visitors fill q x y z]
      exact rpow_half_mul_le_arithmeticMean _ _
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ z, weight x y q z + weight y x q z ∂ν := lintegral_const_mul _ (hXY.add hYX)
    _ = _ := congrArg ((2 : ℝ≥0∞)⁻¹ * ·) (lintegral_add_left hXY _)

end
end BoseEinstein.OpenArmWholePeriodStitch
