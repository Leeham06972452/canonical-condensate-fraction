import BoseEinstein.ExchangeFillingManyChartAuxiliaryFock
import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryKinetic
import BoseEinstein.ExchangeFillingManyChartIdealOutputKinetic

/-! The actual output discarded from the canonical and ideal upper exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M : SideLength} {v : Interaction}
variable (F : ExchangeFillingNativeChartFamily C b.side M) (s : SectorSpectralTrial b v)

local notation "S" => Option (C × Bool)
local notation "η" => fun t : S ↦ (volume : Measure (Torus (outputSpeciesSide b.side M t)))
local notation "Label" => ManyChartIdealInputLabel s C

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The discarded Fock marginal of every chart exists on the actual upper
exchange, with finite energy and all exact Gibbs output probes. -/
theorem exists_manyChartIdealUpper_discardedFock {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val)
    (hSmall : 3 * r ≤ K / 16) (w : BoundedRepulsion) (hb : 0 < b.particles)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let N (j : Label) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let P := manyChartIdealInputWeight (C := C) s M β u
    ∃ out : C → FockSpectralTrial M (.bounded w), (∀ c, Summable (out c).weightedSectorEnergy) ∧
      ∀ c n (g : ConfigurationL2 ⟨n, M⟩), ((out c).exchangeFillingExpectation (exchangeFillingFockSectorProbe n g)).re =
        ∑' j, P j * ∑' d, exchangeFillingGradedArmProbe η (some (c, true))
          (auxiliaryPhysicalOccupationWave (N j) (W j)) n g d := by
  intro N W P
  obtain ⟨D, _, hD⟩ := F.exists_manyChartIdealUpper_auxiliaryKinetic hK hr hF hrL hrM hSmall s w hb
  have hP : HasSum P 1 := manyChartIdealInputWeight_hasSum s M hβ hu
  have hP₀ : ∀ j, 0 ≤ P j := manyChartIdealInputWeight_nonneg s M β u
  have hW : ∀ j, ‖W j‖ = 1 := norm_manyChartIdealUpperOutput F K r s w hb
  have hN : Summable (fun j ↦ P j * (N j : ℝ)) :=
    (summable_manyChartIdealInput_totalNumber (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2])
  have hN₂ : Summable (fun j ↦ P j * (N j : ℝ) ^ 2) :=
    (summable_manyChartIdealInput_totalNumber_sq (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2])
  choose out hEnergy hProbe using fun c : C ↦
    exists_auxiliaryMixedTrial_with_physicalProbes c true N P hP₀ hP hN hN₂ W hW w
      (fun z ↦ (hD z.1 c true).1 z.2)
      (summable_manyChartIdealUpperOutput_auxiliaryKinetic F K r s w hb hβ hu c true D 2 (fun j ↦ (hD j c true).2))
  exact ⟨out, hEnergy, hProbe⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
