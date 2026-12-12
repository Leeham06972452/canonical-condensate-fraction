import BoseEinstein.ExchangeFillingManyChartIdealGibbsSpectralJoin
import BoseEinstein.ExchangeFillingManyChartNativeEntropy

/-! True entropy and free energy of the actual canonical and massive ideal upper exchange. -/
namespace BoseEinstein

open MeasureTheory ExchangeFillingNativeChartFamily
open scoped BigOperators Classical InnerProductSpace
noncomputable section

open private exchangeFillingRescaledFreeEnergy_eq from BoseEinstein.ExchangeFillingEntropyWave

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) {M : SideLength} (w : BoundedRepulsion)
variable (F : ExchangeFillingNativeChartFamily C b.side M) (K r : ℝ) (hb : 0 < b.particles)
local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide b.side M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))

set_option maxHeartbeats 950000 in
/-- Genuine rank-one tests of every physical Fock arm bound the entropy of
the true canonical and massive ideal incident law. -/
theorem manyChartIdealUpper_entropy_le {β u : ℝ} (hβ : 0 < β) (hu : 0 < u)
    (vout : S → Interaction) (out : ∀ t, FockSpectralTrial (side t) (vout t))
    (hOut : ∀ t, Summable (out t).weightedSectorEnergy)
    (hProbe : ∀ t n (g : ConfigurationL2 ⟨n, side t⟩),
      ((out t).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j : ManyChartIdealInputLabel s C, manyChartIdealInputWeight s M β u j * ∑' d,
          exchangeFillingGradedArmProbe η t
            (auxiliaryPhysicalOccupationWave (manyChartIdealInputLastLabel (b := b) j.2 + 1)
              (manyChartIdealUpperOutput F K r s w hb j)) n g d) :
    s.entropy + Fintype.card C * (∑' x, Real.negMulLog (displacedThermalWeight M β u x)) ≤ ∑ t, (out t).entropy := by
  let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩
  have hEnt := hasSum_manyChartIdealInputEntropy (C := C) s M hβ hu
  rw [← hEnt.tsum_eq]
  exact exchangeFillingManyChart_nativeEntropy_le side vout out T _
    (orthonormal_manyChartIdealUpperPhysicalOutput s M w F K r hb) (manyChartIdealInputWeight s M β u)
    (manyChartIdealInputWeight_nonneg s M β u) (manyChartIdealInputWeight_hasSum s M hβ hu) hEnt.summable hOut hProbe

set_option maxHeartbeats 1450000 in
/-- The upper exchange balances the physical canonical free energy and
one massive ideal log partition function per actual auxiliary input torus. -/
theorem manyChartIdealUpper_freeEnergy_le {β u cost saved : ℝ} (hβ : 0 < β) (hu : 0 < u)
    (vout : S → Interaction) (out : ∀ t, FockSpectralTrial (side t) (vout t))
    (hOut : ∀ t, Summable (out t).weightedSectorEnergy)
    (hProbe : ∀ t n (g : ConfigurationL2 ⟨n, side t⟩),
      ((out t).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j : ManyChartIdealInputLabel s C, manyChartIdealInputWeight s M β u j * ∑' d,
          exchangeFillingGradedArmProbe η t
            (auxiliaryPhysicalOccupationWave (manyChartIdealInputLastLabel (b := b) j.2 + 1)
              (manyChartIdealUpperOutput F K r s w hb j)) n g d)
    (hEnergy : rescaledKineticCoefficient * (∑ t, ∑' n, (out t).weightedSectorEnergy n) + saved ≤
      rescaledKineticCoefficient * s.energy + Fintype.card C *
        (∑' x, displacedThermalWeight M β u x * idealExchangeInputKinetic M x) + cost) :
    (∑ t, (out t).rescaledFreeEnergy hβ) + saved + Fintype.card C * u *
      (∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) ≤
      rescaledKineticCoefficient * s.energy - s.entropy / β - Fintype.card C * (massiveIdealLogPartition M β u / β) + cost := by
  have hS := manyChartIdealUpper_entropy_le s w F K r hb hβ hu vout out hOut hProbe
  let E := ∑' x, displacedThermalWeight M β u x * idealExchangeInputKinetic M x
  let H := ∑' x, Real.negMulLog (displacedThermalWeight M β u x)
  let N := ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)
  let d : ℝ := Fintype.card C
  have hIdeal : E - H / β + u * N = -(massiveIdealLogPartition M β u / β) := by
    simpa only [E, H, N, Real.negMulLog, neg_mul] using (idealExchangeInputFreeEnergy_eq M hβ hu).2.2.2
  have hScaledIdeal := congrArg (d * ·) hIdeal
  have hEntropy := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hβ.le)
  change rescaledKineticCoefficient * (∑ t, ∑' n, (out t).weightedSectorEnergy n) + saved ≤
    rescaledKineticCoefficient * s.energy + d * E + cost at hEnergy
  change β⁻¹ * (s.entropy + d * H) ≤ β⁻¹ * (∑ t, (out t).entropy) at hEntropy
  have hFactor : rescaledKineticCoefficient * (β * rescaledKineticCoefficient)⁻¹ = β⁻¹ := by
    field_simp [hβ.ne', rescaledKineticCoefficient_pos.ne']
  simp only [exchangeFillingRescaledFreeEnergy_eq, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← mul_assoc, hFactor]
  change rescaledKineticCoefficient * (∑ t, ∑' n, (out t).weightedSectorEnergy n) -
    β⁻¹ * (∑ t, (out t).entropy) + saved + d * u * N ≤
      rescaledKineticCoefficient * s.energy - s.entropy / β - d * (massiveIdealLogPartition M β u / β) + cost
  simp only [div_eq_mul_inv] at hScaledIdeal ⊢
  nlinarith only [hEnergy, hEntropy, hScaledIdeal]

end
end BoseEinstein
