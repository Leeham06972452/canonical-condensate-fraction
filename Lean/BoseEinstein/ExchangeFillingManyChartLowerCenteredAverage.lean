import BoseEinstein.ExchangeFillingManyChartLowerOutputNumber
import BoseEinstein.ExchangeCoarseIdealDiscardedBalance
import BoseEinstein.ExchangeFillingCanonicalAverageWave
import BoseEinstein.ExchangeFillingJointLimitWave

/-! The centered filling comparison of the measurable lower Gibbs outputs. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (a : SideLength)
variable {j : ℕ} (physical : SectorSpectralTrial ⟨j, L⟩ (.hardSphere a)) (trial : FockSpectralTrial M (.hardSphere a))

local notation "v" => (fun _ : Option C ↦ Interaction.hardSphere a)
local notation "S" => Option (C × Bool)
local notation "side" => outputSpeciesSide L M (C := C)
local notation "κ" => rescaledKineticCoefficient

/-- A canonical physical sector and the same original interacting
auxiliary density matrix on each chart. -/
def nativeGibbsLowerCanonicalFactors : ∀ s : Option C, FockSpectralTrial (inputSpeciesSide L M s) (v s)
  | none => physical.asFockTrial
  | some _ => trial

local notation "input" => nativeGibbsLowerCanonicalFactors (C := C) a physical trial
local notation "Ω" => GibbsProductIndex L M v input

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2250000 in
/-- The genuine lower outputs realize the centered filling comparison after
translation averaging their live auxiliary arms. The physical local count
is tested against the actual native lower number distribution. -/
theorem exists_nativeGibbsLower_centeredAuxiliaryAverage_le [Nonempty C] {H K r β u base N slope μ excess localCount p : ℝ}
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (ha : a.val < min (K / 2) (2 * r)) (hβ : 0 < β) (hu : 0 < u) (huβ : u ≤ β)
    (hj : (j : ℝ) ≤ N) (hμ : slope + u ^ 2 ≤ μ)
    (w₀ : BoundedRepulsion) (w : C → BoundedRepulsion)
    (hInputE : Summable trial.weightedSectorEnergy)
    (hNumberSq : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      (nativeGibbsTotalCount L M v input x : ℝ) ^ 2))
    (hCharge : Summable (fun x : Ω ↦ (∏ z, (input z).fullSpectralWeight (x z)) *
      (F.nativeGibbsLowerKineticCharge v input H K r x).toReal))
    (hLocal : (∑' n, F.nativeGibbsLowerArmNumberMass v input H K r none n * |(n : ℝ) - (j : ℝ)|) ≤ localCount)
    (hSupport : ∀ n, 0 < F.nativeGibbsLowerArmNumberMass v input H K r none n →
      base + slope * ((n : ℝ) - N) - u ^ 2 * |(n : ℝ) - N| ≤
        κ * canonicalFreeEnergy ⟨n, L⟩ (.hardSphere a) ⟨(β * κ)⁻¹,
          inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩)
    (hExcess : (κ * physical.energy - physical.entropy / β) - base + μ * (N - j) ≤ excess) :
    let cost := κ * ∑' x : Ω, (∏ z, (input z).fullSpectralWeight (x z)) *
      (F.nativeGibbsLowerKineticCharge v input H K r x).toReal
    ∃ (out : ∀ s, FockSpectralTrial (side s) (lowerNativeOutputInteraction a w s))
      (average : FockSpectralTrial M (.hardSphere a)),
      (∀ s, Summable (out s).weightedSectorEnergy) ∧
      (∀ s n, (out s).numberWeight n = F.nativeGibbsLowerArmNumberMass v input H K r s n) ∧
      average.translationInvariantSpatialMeans ∧ Summable average.weightedSectorEnergy ∧
      (Fintype.card C : ℝ) * average.meanParticles = (∑ c, (out (some (c, false))).meanParticles) ∧
      (average.rescaledFreeEnergy hβ / M.val ^ 3 + p) / u - (slope / u) * (average.meanParticles / M.val ^ 3) ≤
        (trial.rescaledFreeEnergy hβ / M.val ^ 3 + p) / u - (slope / u) * (trial.meanParticles / M.val ^ 3) +
        exchangeFillingJointCost β u ((Fintype.card C : ℝ) * M.val ^ 3) slope excess localCount cost 0
          (∑ c, (out (some (c, true))).meanParticles) (exchangeDiscardPressureBound Finset.univ (fun _ : C ↦ M) β u) := by
  intro cost
  have hIn (s : Option C) : Summable (input s).weightedSectorEnergy := by
    cases s
    · exact physical.asFockTrial_weightedSectorEnergy_summable
    · exact hInputE
  obtain ⟨out, hOut, hNumber, _, hBalance⟩ := F.exists_nativeGibbsLower_outputFamily_freeEnergy_le a input
    hK hF hr hrL ha hβ w₀ w hNumberSq hIn hCharge
  have hLaw : ∀ s n, (out s).numberWeight n = F.nativeGibbsLowerArmNumberMass v input H K r s n := hNumber
  have hN := F.sum_nativeGibbsLower_outputMeanParticles_eq v input H K r (lowerNativeOutputInteraction a w) out hLaw
  have hN' : (out none).meanParticles + (∑ c, (out (some (c, false))).meanParticles) +
      (∑ c, (out (some (c, true))).meanParticles) = (j : ℝ) + (Fintype.card C : ℝ) * trial.meanParticles := by
    rw [hN]
    change physical.asFockTrial.meanParticles + (∑ _ : C, trial.meanParticles) = _
    rw [physical.asFockTrial_meanParticles, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hFin : (∑ s, (input s).rescaledFreeEnergy hβ) =
      κ * physical.energy - physical.entropy / β + (Fintype.card C : ℝ) * trial.rescaledFreeEnergy hβ := by
    rw [Fintype.sum_option]
    change physical.asFockTrial.rescaledFreeEnergy hβ + (∑ _ : C, trial.rescaledFreeEnergy hβ) = _
    rw [physical.asFockTrial_rescaledFreeEnergy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hβ.ne', rescaledKineticCoefficient_pos.ne']
  have hFree : (out none).rescaledFreeEnergy hβ + (∑ c, (out (some (c, false))).rescaledFreeEnergy hβ) +
      (∑ c, ((out (some (c, true))).rescaledFreeEnergy hβ - (out (some (c, true))).rescaledEnergyAboveKinetic)) + 0 ≤
      (κ * physical.energy - physical.entropy / β) + (Fintype.card C : ℝ) * trial.rescaledFreeEnergy hβ + cost := by
    simpa only [hFin, add_zero, cost] using hBalance
  let live (c : C) : FockSpectralTrial M (.hardSphere a) := out (some (c, false))
  let discard (c : C) : FockSpectralTrial M (.bounded (w c)) := out (some (c, true))
  let cells : Finset C := Finset.univ
  have hCentered := (out none).exchangeCenteredAuxiliaryFreeEnergy_le_with_idealDiscarded j cells (fun _ ↦ M)
    (fun c ↦ .bounded (w c)) discard hβ hu huβ hj hμ (hOut none)
    (fun c _ ↦ hOut (some (c, true)))
    (by simpa only [hLaw] using hLocal)
    (fun n hn ↦ hSupport n ((hLaw none n) ▸ hn)) hExcess hN' hFree
  have hCells : cells.Nonempty := Finset.univ_nonempty
  obtain ⟨average, hStat, hAE, hAvgN, hAvg⟩ := exists_exchangeFilling_translationInvariantAverage_rescaled hβ cells hCells live
    (fun c _ ↦ hOut (some (c, false)))
  have hAvgN' : (Fintype.card C : ℝ) * average.meanParticles = ∑ c, (out (some (c, false))).meanParticles := by
    simpa only [cells, live, Finset.card_univ] using hAvgN
  have hAvg' : (Fintype.card C : ℝ) * average.rescaledFreeEnergy hβ ≤ ∑ c, (out (some (c, false))).rescaledFreeEnergy hβ := by
    simpa only [cells, live, Finset.card_univ] using hAvg
  refine ⟨out, average, hOut, hLaw, hStat, hAE, hAvgN', ?_⟩
  have hC : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hVolume : 0 < u * ((Fintype.card C : ℝ) * M.val ^ 3) := mul_pos hu (mul_pos hC (pow_pos M.property 3))
  let D := (Fintype.card C : ℝ) * (average.rescaledFreeEnergy hβ - slope * average.meanParticles) -
      (Fintype.card C : ℝ) * (trial.rescaledFreeEnergy hβ - slope * trial.meanParticles)
  have hBound : D ≤ excess + u ^ 2 * localCount + (Real.log (1 + localCount) + (1 + 2 * Real.log 2)) / β +
      cost + (u⁻¹ + slope) * (∑ c, (out (some (c, true))).meanParticles) + exchangeDiscardPressureBound cells (fun _ ↦ M) β u := by
    simp only [cells, discard, add_zero] at hCentered
    unfold D
    rw [mul_sub, mul_sub, mul_left_comm _ slope, hAvgN']
    linarith only [hCentered, hAvg']
  calc
    _ = (trial.rescaledFreeEnergy hβ / M.val ^ 3 + p) / u - (slope / u) * (trial.meanParticles / M.val ^ 3) +
        D / (u * ((Fintype.card C : ℝ) * M.val ^ 3)) := by unfold D; field_simp [hu.ne', M.property.ne', hC.ne']; ring
    _ ≤ _ := by
      unfold exchangeFillingJointCost
      rw [add_zero]
      exact add_le_add_right (div_le_div_of_nonneg_right hBound hVolume.le) _

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
