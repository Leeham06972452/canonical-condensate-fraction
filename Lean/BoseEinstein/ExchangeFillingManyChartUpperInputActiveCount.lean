import BoseEinstein.ExchangeFillingManyChartInputRegionNumber
import BoseEinstein.ExchangeFillingNativeManyChartUpperNumberDeviation

/-! The active labels comprise physical chart particles and auxiliary input particles. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (k : Option C → ℕ) {N : ℕ}

local notation "InputPoint" => ExchangeFillingManyChartInputPoint C L M
local notation "ν" => Measure.pi (fun _ : Fin N ↦ inputVolume C L M)
local notation "B" => inputSpeciesBox L M k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 380000 in
/-- The exact active population is the chart population of the physical
factor plus the complete particle number of the auxiliary factors. -/
theorem lintegral_symmetricProduct_inputActiveNumber_eq (E : (Σ s, Fin (k s)) ≃ Fin N)
    (u : ∀ s, Jet (B s)) (hBos : ∀ s, IsBosonic (B s) (u s).1) (hNorm : ∀ s, ‖(u s).1‖ = 1) :
    let U := symmetricProductInputRepresentative L M k E u
    (∫⁻ z, ENNReal.ofReal (‖U z‖ ^ 2) *
      ENNReal.ofReal ((N : ℝ) - ∑ i, (F.remotePhysicalFeature (z i) : ℝ)) ∂ν) =
      (∫⁻ X : Configuration (B none), localExchangePositionCount F.physicalChartUnion ⟨k none, X⟩
        ∂inputJetPositionLaw L M k none (u none)) + ∑ c : C, (k (some c) : ℝ≥0∞) := by
  intro U
  let A (s : Option C) : Set (Torus (inputSpeciesSide L M s)) := match s with
    | none => F.physicalChartUnion
    | some _ => univ
  have hA (s : Option C) : MeasurableSet (A s) := by
    cases s with
    | none => exact F.measurableSet_physicalChartUnion
    | some _ => exact MeasurableSet.univ
  have hFeature (z : InputPoint) : (inputRegionFeature L M A z : ℝ) =
      1 - (F.remotePhysicalFeature z : ℝ) := by
    rcases z with x | ⟨c, x⟩
    · by_cases hx : x ∈ F.physicalChartUnion <;>
        simp [A, inputRegionFeature, remotePhysicalFeature, hx]
    · simp [A, inputRegionFeature, remotePhysicalFeature]
  have hCount (z : Fin N → InputPoint) : ENNReal.ofReal ((N : ℝ) - ∑ i, (F.remotePhysicalFeature (z i) : ℝ)) =
      ∑ i, (inputRegionFeature L M A (z i) : ℝ≥0∞) := by
    have hn : (N : ℝ) - ∑ i, (F.remotePhysicalFeature (z i) : ℝ) =
        ∑ i, (inputRegionFeature L M A (z i) : ℝ) := by
      simp only [hFeature, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hn, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  simp_rw [hCount]
  change nativeCountMass ν U (inputRegionFeature L M A) = _
  rw [nativeCountMass_symmetricProduct_inputRegion_eq L M k E u hBos hNorm A hA, Fintype.sum_option]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro c _
  let : IsProbabilityMeasure (inputJetPositionLaw L M k (some c) (u (some c))) :=
    isProbabilityMeasure_inputJetPositionLaw L M k (some c) (u (some c)) (hNorm (some c))
  have hConst (x : Configuration (B (some c))) :
      localExchangePositionCount (A (some c)) ⟨k (some c), x⟩ = (k (some c) : ℝ≥0∞) := by
    simp [A, localExchangePositionCount]
  simp only [hConst, lintegral_const, measure_univ, mul_one]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
