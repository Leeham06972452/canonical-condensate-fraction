import BoseEinstein.SparseFieldWholePeriodSmoothing

/-! The exact short-cycle heat return cost at a whole-period clock. -/
namespace BoseEinstein

open OAI.HardSphere
open scoped ENNReal

noncomputable section

/-- The short-cycle cost includes the fugacity of all removed labels in each return. -/
def wholePeriodShortReturnCost (L : SideLength) (T : Temperature) (μ : ℝ) (p : ℕ) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range p, ENNReal.ofReal (Real.exp (μ * (n + 1 : ℕ) / T.val)) *
    freeTorusHeatKernel L ((n + 1 : ℕ) * T.val⁻¹) 0 0

end
end BoseEinstein
