import BoseEinstein.ExchangeFillingManyChartIdealUpperCostReadout
import BoseEinstein.ExchangeFillingManyChartAuxiliaryKineticReadout
import BoseEinstein.ExchangeFillingManyChartIdealPureFreeEnergy

/-! Canonical and ideal upper exchange free-energy balance from the actual native kinetic. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M a : SideLength} (F : ExchangeFillingNativeChartFamily C b.side M)

local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide b.side M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))

local instance idealHardSphereExactBalanceOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The exact measured hard-sphere physical marginal and auxiliary Fock probes
obey the native upper free-energy balance at the true screen/rotation cost.
The auxiliary and discarded arms are evaluated at ideal kinetic free energy. -/
theorem manyChartIdealUpper_hardSphere_kineticFreeEnergy_le
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (hF : F.IsCanonicalUpper K)
    (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 16) (ha : a.val < 2 * r)
    (s : SectorSpectralTrial b (.hardSphere a)) (w : BoundedRepulsion) (hb : 0 < b.particles)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (vout : S → Interaction)
    (out : ∀ t, FockSpectralTrial (side t) (vout t)) (hOut : ∀ t, Summable (out t).weightedSectorEnergy) :
    let I := ManyChartIdealInputLabel s C
    let N (j : I) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let P := manyChartIdealInputWeight (C := C) s M β u
    let W := manyChartIdealUpperOutput F K r s w hb
    let E (t : S) (j : I) := manyChartPureHardSphereArmEnergy (a := a) (N j) (W j) t
    let cost := manyChartIdealUpperPureCost F K r s w hb
    (∀ t n (g : ConfigurationL2 ⟨n, side t⟩),
      ((out t).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j : I, P j * ∑' d, exchangeFillingGradedArmProbe η t (auxiliaryPhysicalOccupationWave (N j) (W j)) n g d) →
    (rescaledKineticCoefficient * (∑' n, (out none).weightedSectorEnergy n) = ∑' j, P j * E none j) →
    (out none).rescaledFreeEnergy hβ +
      (∑ c : C, ((out (some (c, false))).rescaledFreeEnergy hβ - (out (some (c, false))).rescaledEnergyAboveKinetic)) +
      (∑ c : C, ((out (some (c, true))).rescaledFreeEnergy hβ - (out (some (c, true))).rescaledEnergyAboveKinetic)) +
      (Fintype.card C : ℝ) * u * (∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) ≤
      rescaledKineticCoefficient * s.energy - s.entropy / β - Fintype.card C * (massiveIdealLogPartition M β u / β) +
        ∑' j, P j * cost j := by
  intro I N P W E cost hProbe hPhysical
  have hP₀ : ∀ j, 0 ≤ P j := manyChartIdealInputWeight_nonneg s M β u
  have hRange : 3 * r ≤ K / 4 := hSmall.trans (by linarith)
  have hPure (j : I) := F.manyChartIdealUpper_hardSpherePureEnergyBudget hK hr hF hrL hrM hRange ha s w hb j
  have hCost : Summable (fun j ↦ P j * cost j) :=
    (F.ofReal_tsum_manyChartIdealUpperPureCost_eq s hK hr hF hrL hrM hSmall w hb hβ hu).1
  have hE₀ (t : S) (j : I) : 0 ≤ E t j := (hPure j).2.2.1 t
  have hPureBound (j : I) : (∑ t, E t j) + 0 ≤ manyChartIdealInputRescaledEnergy s M j + cost j :=
    by simpa only [add_zero] using (hPure j).2.2.2
  have hSum := (manyChartIdealInput_weightedEnergyBudget s M hβ hu E (fun _ ↦ 0) cost hE₀ (fun _ ↦ le_rfl) hCost hPureBound).1
  have hAux (c : C) (d : Bool) : rescaledKineticCoefficient *
      (∑' k : GrandOccupation, (out (some (c, d))).modeProbability k * occupationKineticEnergy M k.2) =
        ∑' j : I, P j * E (some (c, d)) j := by
    let T (j : I) (k : ExchangeOccupations S (Fintype.card (Fin (N j)))) := ∑' i, manyChartPureFourierDiagonal (N j) (W j) k (some (c, d)) i
    have hRow (j : I) (k : ExchangeOccupations S (Fintype.card (Fin (N j)))) :
        HasSum (manyChartPureFourierDiagonal (N j) (W j) k (some (c, d))) (T j k) := ((hPure j).2.1 k c d).hasSum
    have hT : Summable (fun j ↦ P j * ∑ k, T j k) := by
      refine ((hSum (some (c, d))).mul_left rescaledKineticCoefficient⁻¹).congr ?_
      intro j
      change rescaledKineticCoefficient⁻¹ * (P j * (rescaledKineticCoefficient * ∑ k, T j k)) = _
      rw [mul_left_comm (P j), ← mul_assoc, inv_mul_cancel₀ rescaledKineticCoefficient_pos.ne', one_mul]
    let t : S := some (c, d)
    have hProbe' (n : ℕ) (g : ConfigurationL2 ⟨n, M⟩) :
        ((out t).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
          ∑' j : I, P j * ∑' d', exchangeFillingGradedArmProbe η t (auxiliaryPhysicalOccupationWave (N j) (W j)) n g d' :=
      hProbe t n g
    change rescaledKineticCoefficient * (∑' k : GrandOccupation, (out t).modeProbability k * occupationKineticEnergy M k.2) =
      ∑' j : I, P j * (rescaledKineticCoefficient * ∑ k, T j k)
    exact exact_auxiliaryMixedKinetic_of_physicalProbes (L := b.side) (M := M) N P hP₀ W c d (out t) T
      (fun j k ↦ hRow j k) hT hProbe'
  simpa only [mul_zero, tsum_zero, add_zero] using
    manyChartIdealUpper_kineticFreeEnergy_le_of_pureEnergy s w F K r hb hβ hu vout out hOut hProbe E
      (fun _ ↦ 0) cost hE₀ (fun _ ↦ le_rfl) hCost hPureBound hPhysical hAux

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

