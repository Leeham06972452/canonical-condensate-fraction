import BoseEinstein.ExchangeFillingManyChartIdealFreeEnergy
import BoseEinstein.ExchangeFillingIdealFreeEnergyBalance

/-! The true upper exchange evaluates auxiliary and discarded arms at ideal kinetic free energy. -/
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- For the exact physical Fock probes, the pure energy balance uses the
physical full energy and the ideal kinetic energy of both auxiliary arms.
Comparison-form potentials are removed from the two auxiliary free energies. -/
theorem manyChartIdealUpper_kineticFreeEnergy_le {β u cost saved : ℝ} (hβ : 0 < β) (hu : 0 < u)
    (vout : S → Interaction) (out : ∀ t, FockSpectralTrial (side t) (vout t))
    (hOut : ∀ t, Summable (out t).weightedSectorEnergy)
    (hProbe : ∀ t n (g : ConfigurationL2 ⟨n, side t⟩),
      ((out t).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j : ManyChartIdealInputLabel s C, manyChartIdealInputWeight s M β u j * ∑' d,
          exchangeFillingGradedArmProbe η t
            (auxiliaryPhysicalOccupationWave (manyChartIdealInputLastLabel (b := b) j.2 + 1)
              (manyChartIdealUpperOutput F K r s w hb j)) n g d)
    (hEnergy : rescaledKineticCoefficient * (∑' n, (out none).weightedSectorEnergy n) +
      rescaledKineticCoefficient * (∑ c : C, ∑ d : Bool,
        ∑' k : GrandOccupation, (out (some (c, d))).modeProbability k * occupationKineticEnergy M k.2) + saved ≤
      rescaledKineticCoefficient * s.energy + Fintype.card C *
        (∑' x, displacedThermalWeight M β u x * idealExchangeInputKinetic M x) + cost) :
    (out none).rescaledFreeEnergy hβ +
      (∑ c : C, ((out (some (c, false))).rescaledFreeEnergy hβ - (out (some (c, false))).rescaledEnergyAboveKinetic)) +
      (∑ c : C, ((out (some (c, true))).rescaledFreeEnergy hβ - (out (some (c, true))).rescaledEnergyAboveKinetic)) +
      saved + Fintype.card C * u * (∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) ≤
      rescaledKineticCoefficient * s.energy - s.entropy / β - Fintype.card C * (massiveIdealLogPartition M β u / β) + cost := by
  let Δ := ∑ c : C, ∑ d : Bool, (out (some (c, d))).rescaledEnergyAboveKinetic
  have hSplitEnergy (t : C × Bool) :
      rescaledKineticCoefficient * (∑' n, (out (some t)).weightedSectorEnergy n) =
        rescaledKineticCoefficient * (∑' k : GrandOccupation, (out (some t)).modeProbability k * occupationKineticEnergy M k.2) +
          (out (some t)).rescaledEnergyAboveKinetic := by
    unfold FockSpectralTrial.rescaledEnergyAboveKinetic
    change rescaledKineticCoefficient * (∑' n, (out (some t)).weightedSectorEnergy n) =
      rescaledKineticCoefficient * (∑' k : GrandOccupation, (out (some t)).modeProbability k * occupationKineticEnergy M k.2) +
        rescaledKineticCoefficient * ((∑' n, (out (some t)).weightedSectorEnergy n) -
          ∑' k : GrandOccupation, (out (some t)).modeProbability k * occupationKineticEnergy M k.2)
    ring
  have hTotal : rescaledKineticCoefficient * (∑ t, ∑' n, (out t).weightedSectorEnergy n) =
      rescaledKineticCoefficient * (∑' n, (out none).weightedSectorEnergy n) +
      rescaledKineticCoefficient * (∑ c : C, ∑ d : Bool,
        ∑' k : GrandOccupation, (out (some (c, d))).modeProbability k * occupationKineticEnergy M k.2) + Δ := by
    rw [Fintype.sum_option, Fintype.sum_prod_type, mul_add, Finset.mul_sum]
    simp only [Finset.mul_sum, hSplitEnergy, Finset.sum_add_distrib, Δ]
    ring
  have hFull := manyChartIdealUpper_freeEnergy_le s w F K r hb (cost := cost + Δ) (saved := saved) hβ hu vout out hOut hProbe (by
    rw [hTotal]
    linarith only [hEnergy])
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib] at hFull
  simp only [Δ, Fintype.sum_bool, Finset.sum_add_distrib] at hFull
  simp only [Finset.sum_sub_distrib]
  linarith only [hFull]

end
end BoseEinstein
