import BoseEinstein.ExchangeFillingManyChartIdealHardSphereExactBalance
import BoseEinstein.ExchangeFillingManyChartIdealHardSphereMarginal
import BoseEinstein.ExchangeFillingManyChartIdealDiscardedFock

/-! Simultaneous true physical, auxiliary, and discarded marginals in the upper free-energy balance. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M a : SideLength} (F : ExchangeFillingNativeChartFamily C b.side M)
variable (s : SectorSpectralTrial b (.hardSphere a))

local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide b.side M (C := C)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (side t)))
local notation "I" => ManyChartIdealInputLabel s C
local notation "Rest" => ({t : S // t ≠ (none : S)} → ℕ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Once the actual live plateau marginals are read, the upper hard-sphere
exchange has genuine physical and discarded marginals satisfying the
joint free-energy estimate, with the exact physical number distribution. -/
theorem exists_manyChartIdealUpper_hardSphere_completeBalance
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r) (hF : F.IsCanonicalUpper K)
    (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 16) (ha : a.val < 2 * r)
    (w vLive : BoundedRepulsion) (hb : 0 < b.particles) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u)
    (live : C → FockSpectralTrial M (.bounded vLive)) (hLiveE : ∀ c, Summable (live c).weightedSectorEnergy) :
    let N (j : I) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let P := manyChartIdealInputWeight (C := C) s M β u
    let W := manyChartIdealUpperOutput F K r s w hb
    let cost := manyChartIdealUpperPureCost F K r s w hb
    (∀ c n (g : ConfigurationL2 ⟨n, M⟩), ((live c).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
      ∑' j, P j * ∑' d, exchangeFillingGradedArmProbe η (some (c, false))
        (auxiliaryPhysicalOccupationWave (N j) (W j)) n g d) →
    ∃ (physical : FockSpectralTrial b.side (.hardSphere a)) (discarded : C → FockSpectralTrial M (.bounded w)),
      Summable physical.weightedSectorEnergy ∧ (∀ c, Summable (discarded c).weightedSectorEnergy) ∧
      (∀ n, physical.numberWeight n = ∑' jd : I × Rest, P jd.1 *
        ‖auxiliaryPhysicalOccupationWave (N jd.1) (W jd.1) (exchangeFillingGradedArmCounts (none : S) n jd.2)‖ ^ 2) ∧
      (∀ n (g : ConfigurationL2 ⟨n, b.side⟩), (physical.exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j, P j * ∑' d, exchangeFillingGradedArmProbe η (none : S)
          (auxiliaryPhysicalOccupationWave (N j) (W j)) n g d) ∧
      (∀ c n (g : ConfigurationL2 ⟨n, M⟩), ((discarded c).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j, P j * ∑' d, exchangeFillingGradedArmProbe η (some (c, true))
          (auxiliaryPhysicalOccupationWave (N j) (W j)) n g d) ∧
      physical.rescaledFreeEnergy hβ +
        (∑ c : C, ((live c).rescaledFreeEnergy hβ - (live c).rescaledEnergyAboveKinetic)) +
        (∑ c : C, ((discarded c).rescaledFreeEnergy hβ - (discarded c).rescaledEnergyAboveKinetic)) +
        (Fintype.card C : ℝ) * u * (∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) ≤
        rescaledKineticCoefficient * s.energy - s.entropy / β -
          Fintype.card C * (massiveIdealLogPartition M β u / β) + ∑' j, P j * cost j := by
  intro N P W cost hLive
  obtain ⟨E, physical, hDiag, _, _, _, _, hNumber, hPEnergy, hPhysical⟩ :=
    F.exists_manyChartIdealUpper_physicalFock_with_armKinetic s hK hr hF hrL hrM hSmall ha w hb hβ hu
  obtain ⟨discarded, hDiscardedE, hDiscarded⟩ :=
    F.exists_manyChartIdealUpper_discardedFock s hK hr hF hrL hrM hSmall w hb hβ hu
  let vOut : S → Interaction
    | none => .hardSphere a
    | some (_, false) => .bounded vLive
    | some (_, true) => .bounded w
  let out : ∀ t, FockSpectralTrial (side t) (vOut t)
    | none => physical
    | some (c, false) => live c
    | some (c, true) => discarded c
  have hOut (t : S) : Summable (out t).weightedSectorEnergy := by
    rcases t with _ | ⟨c, d⟩
    · exact hPEnergy.summable
    · cases d
      · exact hLiveE c
      · exact hDiscardedE c
  have hOutProbe (t : S) (n : ℕ) (g : ConfigurationL2 ⟨n, side t⟩) :
      ((out t).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j, P j * ∑' d, exchangeFillingGradedArmProbe η t
          (auxiliaryPhysicalOccupationWave (N j) (W j)) n g d := by
    rcases t with _ | ⟨c, d⟩
    · exact hPhysical n g
    · cases d
      · exact hLive c n g
      · exact hDiscarded c n g
  have hEnergy : rescaledKineticCoefficient * (∑' n, (out none).weightedSectorEnergy n) =
      ∑' j, P j * manyChartPureHardSphereArmEnergy (a := a) (N j) (W j) none := by
    change rescaledKineticCoefficient * (∑' n, physical.weightedSectorEnergy n) = _
    rw [hPEnergy.tsum_eq, ← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [mul_left_comm]
    apply congrArg (P j * ·)
    apply congrArg (rescaledKineticCoefficient * ·)
    exact Finset.sum_congr rfl (fun k _ ↦ (hDiag j k).tsum_eq.symm)
  refine ⟨physical, discarded, hPEnergy.summable, hDiscardedE, hNumber, hPhysical, hDiscarded, ?_⟩
  exact F.manyChartIdealUpper_hardSphere_kineticFreeEnergy_le hK hr hF hrL hrM hSmall ha s w hb
    hβ hu vOut out hOut hOutProbe hEnergy

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

