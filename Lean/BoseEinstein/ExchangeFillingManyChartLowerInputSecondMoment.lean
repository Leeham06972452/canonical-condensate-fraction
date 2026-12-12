import BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
import BoseEinstein.ExchangeFillingManyChartInputNumber
import BoseEinstein.CanonicalHusimiFockLift

/-! Sector number squares in the native product exchange. -/
namespace BoseEinstein

open scoped Classical BigOperators
noncomputable section

/-- Resolving the eigenvectors within each sector preserves summability
of the particle number square. -/
theorem FockSpectralTrial.summable_fullSpectralWeight_number_sq {L : SideLength} {v : Interaction}
    (s : FockSpectralTrial L v) (h : Summable (fun n ↦ s.numberWeight n * (n : ℝ) ^ 2)) :
    Summable (fun i : s.FullSpectralIndex ↦ s.fullSpectralWeight i * (i.1.val : ℝ) ^ 2) := by
  have hPositive := h.subtype (fun n ↦ 0 < s.numberWeight n)
  refine (hasSum_sigma_of_nonneg_rows
    (fun i ↦ mul_nonneg (s.fullSpectralWeight_nonneg i) (sq_nonneg _)) (fun n ↦ ?_)
    hPositive.hasSum).summable
  simpa only [FockSpectralTrial.fullSpectralWeight, Function.comp_apply, mul_one] using
    (((s.sector n.val n.property).weight_sum.mul_left (s.numberWeight n.val)).mul_right ((n.val : ℝ) ^ 2))

/-- A fixed canonical sector has finite particle number square. -/
theorem SectorSpectralTrial.asFockTrial_summable_numberWeight_sq {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) :
    Summable (fun n ↦ s.asFockTrial.numberWeight n * (n : ℝ) ^ 2) := by
  refine (hasSum_ite_eq b.particles ((b.particles : ℝ) ^ 2)).summable.congr ?_
  intro n
  by_cases h : n = b.particles <;> simp [h]

namespace ExchangeFillingNativeChartFamily

/-- Finite square moments of the input factors supply the exact square
moment of the total number on the native exchange product labels. -/
theorem summable_nativeGibbsTotalCount_sq {C : Type} [Fintype C]
    (L M : SideLength) (v : Option C → Interaction)
    (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))
    (h : ∀ s, Summable (fun n ↦ (input s).numberWeight n * (n : ℝ) ^ 2)) :
    Summable (fun x : ∀ s, (input s).FullSpectralIndex ↦
      (∏ s, (input s).fullSpectralWeight (x s)) * (nativeGibbsTotalCount L M v input x : ℝ) ^ 2) :=
  summable_exchangeFillingFiniteProductNumber_sq (fun s ↦ (input s).fullSpectralWeight)
    (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
    (fun _ i ↦ i.1.val) (fun s ↦ (input s).summable_fullSpectralWeight_number_sq (h s))

end ExchangeFillingNativeChartFamily
end
end BoseEinstein
