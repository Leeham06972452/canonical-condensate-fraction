import BoseEinstein.ExchangeFillingManyChartIdealWeightedEnergy

/-! Summing the native pure production estimates and applying the exact marginal entropy bound. -/
namespace BoseEinstein

open MeasureTheory ExchangeFillingNativeChartFamily
open scoped Classical BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) {M : SideLength} (w : BoundedRepulsion)
variable (F : ExchangeFillingNativeChartFamily C b.side M) (K r : ℝ) (hb : 0 < b.particles)

local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide b.side M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))
local notation "Label" => ManyChartIdealInputLabel s C

set_option maxHeartbeats 1800000 in
/-- A pure native energy bound, together with its exact physical and
selected-arm spectral readouts, gives the actual upper Gibbs free energy. -/
theorem manyChartIdealUpper_kineticFreeEnergy_le_of_pureEnergy {β u : ℝ} (hβ : 0 < β) (hu : 0 < u)
    (vout : S → Interaction) (out : ∀ t, FockSpectralTrial (side t) (vout t))
    (hOut : ∀ t, Summable (out t).weightedSectorEnergy)
    (hProbe : ∀ t n (g : ConfigurationL2 ⟨n, side t⟩),
      ((out t).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j : Label, manyChartIdealInputWeight s M β u j * ∑' d,
          exchangeFillingGradedArmProbe η t
            (auxiliaryPhysicalOccupationWave (manyChartIdealInputLastLabel (b := b) j.2 + 1)
              (manyChartIdealUpperOutput F K r s w hb j)) n g d)
    (E : S → Label → ℝ) (saved cost : Label → ℝ)
    (hE₀ : ∀ t j, 0 ≤ E t j) (hSaved₀ : ∀ j, 0 ≤ saved j)
    (hCost : Summable (fun j ↦ manyChartIdealInputWeight s M β u j * cost j))
    (hPure : ∀ j, (∑ t, E t j) + saved j ≤ manyChartIdealInputRescaledEnergy s M j + cost j)
    (hPhysical : rescaledKineticCoefficient * (∑' n, (out none).weightedSectorEnergy n) =
      ∑' j, manyChartIdealInputWeight s M β u j * E none j)
    (hAux : ∀ c (d : Bool), rescaledKineticCoefficient *
      (∑' k : GrandOccupation, (out (some (c, d))).modeProbability k * occupationKineticEnergy M k.2) =
        ∑' j : Label, manyChartIdealInputWeight s M β u j * E (some (c, d)) j) :
    (out none).rescaledFreeEnergy hβ +
      (∑ c : C, ((out (some (c, false))).rescaledFreeEnergy hβ - (out (some (c, false))).rescaledEnergyAboveKinetic)) +
      (∑ c : C, ((out (some (c, true))).rescaledFreeEnergy hβ - (out (some (c, true))).rescaledEnergyAboveKinetic)) +
      (∑' j, manyChartIdealInputWeight s M β u j * saved j) + Fintype.card C * u *
        (∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) ≤
      rescaledKineticCoefficient * s.energy - s.entropy / β - Fintype.card C * (massiveIdealLogPartition M β u / β) +
        ∑' j, manyChartIdealInputWeight s M β u j * cost j := by
  have hBudget := (manyChartIdealInput_weightedEnergyBudget s M hβ hu E saved cost hE₀ hSaved₀ hCost hPure).2.2
  refine manyChartIdealUpper_kineticFreeEnergy_le s w F K r hb hβ hu vout out hOut hProbe ?_
  rw [hPhysical, Finset.mul_sum]
  simp only [Finset.mul_sum, hAux]
  simpa only [Fintype.sum_option, Fintype.sum_prod_type] using hBudget

end
end BoseEinstein
