import BoseEinstein.ExchangeFillingManyChartGradedColumns
import BoseEinstein.LocalExchangeOutputMarginalTests

/-! Rank-one measurements of a native arm are independent of the spectator basis. -/
namespace BoseEinstein

open MeasureTheory
open scoped InnerProductSpace
noncomputable section

open private basis_hasSum_norm_sq from BoseEinstein.LocalExchangeOutputMarginal

variable {X Y I J K : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Exact Parseval mass on a probe of the retained arm. The complete
spectator family contributes the norm of one partial inner product. -/
theorem hasSum_localExchangeOutputColumn_probe (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (f : Lp ℂ 2 (μ.prod ν)) (u : Lp ℂ 2 μ) :
    HasSum (fun j ↦ ‖⟪u, localExchangeOutputColumn f (B j)⟫_ℂ‖ ^ 2) (‖partialInnerProductL u f‖ ^ 2) := by
  simpa only [inner_localExchangeOutputColumn, cutProductL2_partialInnerProductL] using
    basis_hasSum_norm_sq B (partialInnerProductL u f)

/-- Rank-one state measurements are intrinsic to the retained wave,
and can use any complete spectator basis. -/
theorem localExchangeOutputMarginal_rankOne_eq [Countable I]
    (A : HilbertBasis I ℂ (Lp ℂ 2 μ)) (B : HilbertBasis J ℂ (Lp ℂ 2 ν))
    (C : HilbertBasis K ℂ (Lp ℂ 2 ν)) (f : Lp ℂ 2 (μ.prod ν)) (u : Lp ℂ 2 μ) :
    (localExchangeOutputMarginal B f (localExchangeRankOne u)).re =
      (localExchangeOutputMarginal C f (localExchangeRankOne u)).re := by
  rw [localExchangeOutputMarginal_rankOne A B, localExchangeOutputMarginal_rankOne A C]
  simp_rw [← inner_localExchangeOutputColumn]
  exact (hasSum_localExchangeOutputColumn_probe B f u).tsum_eq.trans
    (hasSum_localExchangeOutputColumn_probe C f u).tsum_eq.symm

end
end BoseEinstein
