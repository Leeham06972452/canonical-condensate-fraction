import BoseEinstein.ExchangeFillingManyChartIdealBoundedMarginal
import BoseEinstein.ExchangeFillingManyChartIdealPureFreeEnergy
import BoseEinstein.ExchangeFillingManyChartAuxiliaryKineticReadout
import BoseEinstein.ExchangeFillingManyChartIdealDiscardedFock

/-! Full spectral free-energy balance for bounded physical repulsion in the native upper exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M : SideLength}
local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide b.side M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))
local notation "Rest" => ({t : S // t ≠ (none : S)} → ℕ)

local instance boundedCompleteBalanceOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) :=
  Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2550000 in
/-- The true native upper exchange has a bounded physical Fock output and
both auxiliary marginals. Their exact measured energy and entropy balance
includes the original physical plateau pair savings. -/
theorem exists_manyChartIdealUpper_bounded_completeBalance
    (F : ExchangeFillingNativeChartFamily C b.side M) {K r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hF : F.IsCanonicalUpper K)
    (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 16)
    (v : BoundedRepulsion) (hdr : v.range ≤ 2 * r)
    (s : SectorSpectralTrial b (.bounded v)) (w : BoundedRepulsion) (hb : 0 < b.particles)
    (P : C → Set (Torus b.side)) (hP : ∀ c, MeasurableSet (P c))
    (hPlateau : ∀ c x, x ∈ P c →
      localExchangeLift b.side (F.physicalOrigin c) x ∈ localExchangeInset (5 * K) (3 * K / 2))
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let J := ManyChartIdealInputLabel s C
    let N (j : J) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let q := manyChartIdealInputWeight (C := C) s M β u
    let ψ (j : J) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let saved (j : J) := rescaledKineticCoefficient * manyChartBoundedPlateauPair v b P
      (formEmbedding b (.bounded v) (s.state j.1)).val
    let cost := manyChartIdealUpperPureCost F K r s w hb
    ∃ physical : FockSpectralTrial b.side (.bounded v), ∃ auxiliary : C → Bool → FockSpectralTrial M (.bounded w),
      Summable physical.weightedSectorEnergy ∧
      (∀ c d, Summable (auxiliary c d).weightedSectorEnergy) ∧
      (∀ n, physical.numberWeight n = ∑' jd : J × Rest, q jd.1 *
        ‖ψ jd.1 (exchangeFillingGradedArmCounts (none : S) n jd.2)‖ ^ 2) ∧
      (∀ n (g : ConfigurationL2 ⟨n, b.side⟩),
        (physical.exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
          ∑' j, q j * ∑' d, exchangeFillingGradedArmProbe η (none : S) (ψ j) n g d) ∧
      (∀ c d n (g : ConfigurationL2 ⟨n, M⟩),
        ((auxiliary c d).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
          ∑' j, q j * ∑' e, exchangeFillingGradedArmProbe η (some (c, d)) (ψ j) n g e) ∧
      Summable (fun j ↦ q j * saved j) ∧
      physical.rescaledFreeEnergy hβ +
        (∑ c : C, ((auxiliary c false).rescaledFreeEnergy hβ - (auxiliary c false).rescaledEnergyAboveKinetic)) +
        (∑ c : C, ((auxiliary c true).rescaledFreeEnergy hβ - (auxiliary c true).rescaledEnergyAboveKinetic)) +
        (∑' j, q j * saved j) + (Fintype.card C : ℝ) * u *
          (∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) ≤
        rescaledKineticCoefficient * s.energy - s.entropy / β -
          (Fintype.card C : ℝ) * (massiveIdealLogPartition M β u / β) + ∑' j, q j * cost j := by
  intro J N W q ψ saved cost
  let E (t : S) (j : J) := manyChartPureBoundedArmEnergy v (N j) (W j) t
  let Occ (j : J) := ExchangeOccupations S (Fintype.card (Fin (N j)))
  obtain ⟨physical, hPhysEnergy, hEnergyEq, hCost, hNumbers, hPhysProbe⟩ :=
    F.exists_manyChartIdealUpper_boundedPhysicalFock hK hr hF hrL hrM hSmall v hdr s w hb P hP hPlateau hβ hu
  obtain ⟨D, _, hD⟩ := F.exists_manyChartIdealUpper_auxiliaryKinetic hK hr hF hrL hrM hSmall s w hb
  have hQ : HasSum q 1 := manyChartIdealInputWeight_hasSum s M hβ hu
  have hQ₀ : ∀ j, 0 ≤ q j := manyChartIdealInputWeight_nonneg s M β u
  have hW : ∀ j, ‖W j‖ = 1 := norm_manyChartIdealUpperOutput F K r s w hb
  have hN : Summable (fun j ↦ q j * (N j : ℝ)) :=
    (summable_manyChartIdealInput_totalNumber (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2])
  have hN₂ : Summable (fun j ↦ q j * (N j : ℝ) ^ 2) :=
    (summable_manyChartIdealInput_totalNumber_sq (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2])
  choose auxiliary hAuxEnergy hAuxProbe using fun (c : C) (d : Bool) ↦
    exists_auxiliaryMixedTrial_with_physicalProbes c d N q hQ₀ hQ hN hN₂ W hW w
      (fun z ↦ (hD z.1 c d).1 z.2)
      (summable_manyChartIdealUpperOutput_auxiliaryKinetic F K r s w hb hβ hu c d D 2 (fun j ↦ (hD j c d).2))
  let vOut : S → Interaction
    | none => .bounded v
    | some _ => .bounded w
  let out : ∀ t, FockSpectralTrial (side t) (vOut t)
    | none => physical
    | some (c, d) => auxiliary c d
  have hOut (t : S) : Summable (out t).weightedSectorEnergy := by
    rcases t with _ | ⟨c, d⟩
    · exact hPhysEnergy
    · exact hAuxEnergy c d
  have hProbe (t : S) (n : ℕ) (g : ConfigurationL2 ⟨n, side t⟩) :
      ((out t).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j, q j * ∑' d, exchangeFillingGradedArmProbe η t (ψ j) n g d := by
    rcases t with _ | ⟨c, d⟩
    · exact hPhysProbe n g
    · exact hAuxProbe c d n g
  have hPure (j : J) := F.manyChartIdealUpper_boundedPureEnergyBudget hK hr hF hrL hrM
    (hSmall.trans (by linarith)) v hdr s w hb P hP hPlateau j
  have hE₀ (t : S) (j : J) : 0 ≤ E t j := manyChartPureBoundedArmEnergy_nonneg v (N j) (W j) t
  have hSaved₀ (j : J) : 0 ≤ saved j := mul_nonneg rescaledKineticCoefficient_pos.le
    (manyChartBoundedPlateauPair_nonneg v b P _)
  have hQe := manyChartIdealInput_weightedEnergyBudget s M hβ hu E saved cost hE₀ hSaved₀ hCost (fun j ↦ (hPure j).2)
  have hKinetic (c : C) (d : Bool) : rescaledKineticCoefficient *
      (∑' k : GrandOccupation, (out (some (c, d))).modeProbability k * occupationKineticEnergy M k.2) =
        ∑' j, q j * E (some (c, d)) j := by
    let T (j : J) (k : Occ j) := ∑' i, manyChartPureFourierDiagonal (N j) (W j) k (some (c, d)) i
    have hT : Summable (fun j ↦ q j * ∑ k, T j k) := by
      refine ((hQe.1 (some (c, d))).mul_left rescaledKineticCoefficient⁻¹).congr ?_
      intro j
      change rescaledKineticCoefficient⁻¹ * (q j * (rescaledKineticCoefficient * ((∑ k, T j k) + 0))) = _
      rw [add_zero, mul_left_comm (q j), ← mul_assoc, inv_mul_cancel₀ rescaledKineticCoefficient_pos.ne', one_mul]
    have h := exact_auxiliaryMixedKinetic_of_physicalProbes N q hQ₀ W c d (auxiliary c d) T
      (fun j k ↦ ((hPure j).1 k (some (c, d))).hasSum) hT (hAuxProbe c d)
    refine h.trans ?_
    apply tsum_congr
    intro j
    change q j * (rescaledKineticCoefficient * (∑ k, T j k)) =
      q j * (rescaledKineticCoefficient * ((∑ k, T j k) + 0))
    rw [add_zero]
  refine ⟨physical, auxiliary, hPhysEnergy, hAuxEnergy, hNumbers, hPhysProbe, hAuxProbe, hQe.2.1, ?_⟩
  exact manyChartIdealUpper_kineticFreeEnergy_le_of_pureEnergy s w F K r hb hβ hu vOut out hOut hProbe
    E saved cost hE₀ hSaved₀ hCost (fun j ↦ (hPure j).2) hEnergyEq hKinetic

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
