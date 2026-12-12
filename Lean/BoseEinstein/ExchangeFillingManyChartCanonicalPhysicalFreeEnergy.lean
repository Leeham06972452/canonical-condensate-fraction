import BoseEinstein.ExchangeFillingManyChartPhysicalOutput
import BoseEinstein.ExchangeFillingManyChartNativeFreeEnergy

/-! The canonical simultaneous Gibbs exchange uses its actual orthonormal spectrum. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory
open scoped BigOperators Classical InnerProductSpace
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "η" => fun s : S ↦ (volume : Measure (Torus (side s)))

/-- The actual canonical exchange in physical output coordinates, with the selected screening action. -/
def nativeGibbsPhysicalExchangeWave (lower : Bool) (H K r : ℝ) :
    (∀ s, (input s).FullSpectralIndex) → ExchangeFillingOccupationAmbient η :=
  physicalOutputOccupationWave ∘ if lower then F.nativeGibbsLowerExchangeWave v input H K r
    else F.nativeGibbsUpperExchangeWave v input K r

theorem orthonormal_nativeGibbsPhysicalExchangeWave (lower : Bool) (H K r : ℝ) :
    Orthonormal ℂ (F.nativeGibbsPhysicalExchangeWave v input lower H K r) := by
  unfold nativeGibbsPhysicalExchangeWave
  apply physicalOutputOccupationWave.orthonormal_comp_iff.mpr
  cases lower
  · exact F.orthonormal_nativeGibbsUpperExchangeWave v input K r
  · exact F.orthonormal_nativeGibbsLowerExchangeWave v input H K r

/-- The true exchange preserves each incident original total particle number. -/
theorem nativeGibbsPhysicalExchangeWave_eq_zero_of_total_ne (lower : Bool) (H K r : ℝ)
    (a : ∀ s, (input s).FullSpectralIndex) (k : S → ℕ)
    (h : (∑ s, k s) ≠ nativeGibbsTotalCount L M v input a) :
    F.nativeGibbsPhysicalExchangeWave v input lower H K r a k = 0 := by
  have hn : (nativeGibbsTotalIndexEquiv L M v input a).1 = nativeGibbsTotalCount L M v input a := rfl
  have h' : (∑ s, k s) ≠ (nativeGibbsTotalIndexEquiv L M v input a).1 := hn.symm ▸ h
  unfold nativeGibbsPhysicalExchangeWave
  rw [Function.comp_apply, physicalOutputOccupationWave_apply]
  have hZero : (if lower then F.nativeGibbsLowerExchangeWave v input H K r
      else F.nativeGibbsUpperExchangeWave v input K r) a k = 0 := by
    cases lower
    · exact exchangeFillingOccupationSpectralWave_eq_zero_of_total_ne _ _ _ k h'
    · exact exchangeFillingOccupationSpectralWave_eq_zero_of_total_ne _ _ _ k h'
  rw [hZero, map_zero]

set_option maxHeartbeats 950000 in
/-- Actual upper or lower simultaneous exchange has the free-energy balance
from the physical column energy and intrinsic rank-one tests. -/
theorem canonicalNativeGibbsExchange_freeEnergy_le (lower : Bool) (H K r : ℝ)
    (w : S → Interaction) (out : ∀ s, FockSpectralTrial (side s) (w s))
    {β cost saved : ℝ} (hβ : 0 < β)
    (hIn : ∀ a, Summable (input a).weightedSectorEnergy) (hOut : ∀ s, Summable (out s).weightedSectorEnergy)
    (hEnergy : rescaledKineticCoefficient * (∑ s, ∑' n, (out s).weightedSectorEnergy n) + saved ≤
      rescaledKineticCoefficient * (∑ a, ∑' n, (input a).weightedSectorEnergy n) + cost)
    (hProbe : ∀ s n (u : ConfigurationL2 ⟨n, side s⟩),
      ((out s).exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
        ∑' x, (∏ a, (input a).fullSpectralWeight (x a)) * ∑' d,
          exchangeFillingGradedArmProbe η s (F.nativeGibbsPhysicalExchangeWave v input lower H K r x) n u d) :
    (∑ s, (out s).rescaledFreeEnergy hβ) + saved ≤ (∑ a, (input a).rescaledFreeEnergy hβ) + cost :=
  exchangeFillingManyChart_nativeFreeEnergy_le (inputSpeciesSide L M) v input side w out hβ _
    (F.orthonormal_nativeGibbsPhysicalExchangeWave v input lower H K r) hIn hOut hEnergy hProbe

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
