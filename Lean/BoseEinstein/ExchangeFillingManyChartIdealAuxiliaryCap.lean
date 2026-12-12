import BoseEinstein.ExchangeFillingManyChartIdealWeightedNumberDeviation
import BoseEinstein.ExchangeFillingManyChartIdealDiscardCoarse
import BoseEinstein.CanonicalHusimiWarmDensityBudget

/-! Uniform original ideal auxiliary density and input population for the coarse exchange. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private displacedOccupationBornLaw_single from BoseEinstein.ExchangeFillingManyChartIdealPositionLaw
open private summable_displacedThermalWeight_particles from BoseEinstein.ExchangeFillingManyChartIdealWeightedNumberDeviation
open private massiveIdealBoxDensity_le_warm_pressure from BoseEinstein.CanonicalHusimiWarmDensityBudget
open private volume_torus_univ from BoseEinstein.UniformRootContact

noncomputable section

local notation "Ideal" => ℕ × ExcitedOccupation

theorem massiveIdealBoxDensity_nonneg_auxiliary (M : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    0 ≤ massiveIdealBoxDensity M β u := by
  rw [massiveIdealBoxDensity_eq_heatSeries M hβ hu]
  apply tsum_nonneg
  intro n
  apply mul_nonneg (Real.exp_nonneg _)
  rw [rescaledHeatTraceDensity_eq_heatTrace M (rescaledCycleTime_pos hβ n)]
  exact div_nonneg (tsum_nonneg (fun _ ↦ Real.exp_nonneg _)) (pow_nonneg M.property.le _)

/-- The original massive ideal auxiliary ensemble has bounded density when
the inverse temperature and mass-volume product are bounded below. -/
theorem massiveIdealBoxDensity_le_auxiliaryCap {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (M : SideLength) {β u : ℝ} (hβ : β₀ ≤ β) (hu : 0 < u) (hM : 1 ≤ M.val ^ 3 * u) :
    massiveIdealBoxDensity M β u ≤ zetaThreeHalves * β₀ ^ (-(3 / 2 : ℝ)) + 52 / β₀ := by
  have hz := massiveIdealBoxDensity_le_warm_pressure M (hβ₀.trans_le hβ) hu
  have hT : β ^ (-(3 / 2 : ℝ)) ≤ β₀ ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hβ₀ hβ (by norm_num)
  have hV : (M.val ^ 3 * u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hTail : (52 * (M.val ^ 3 * u)⁻¹) / β ≤ 52 / β₀ := by
    calc
      _ ≤ (52 : ℝ) / β := div_le_div_of_nonneg_right (by linarith only [hV]) (hβ₀.trans_le hβ).le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hβ₀ hβ
  exact hz.trans (add_le_add (mul_le_mul_of_nonneg_left hT zetaThreeHalves_pos.le) hTail)

set_option backward.isDefEq.respectTransparency false in
private theorem lintegral_idealOccupationPositionLaw_number (M : SideLength) (a : Ideal) :
    (∫⁻ z, localExchangePositionCount (Set.univ : Set (Torus M)) z ∂manyChartIdealOccupationPositionLaw M a) =
      (idealExchangeInputNumber a : ℝ≥0∞) := by
  let n := idealExchangeInputNumber a
  let A := (Set.univ : Set (Torus M))
  let e := @Sigma.mk ℕ (fun j ↦ Fin j → Torus M) n
  let μ := (volume : Measure (Configuration ⟨n, M⟩)).withDensity (fun z ↦ ENNReal.ofReal
    (‖((occupationBasis ⟨n, M⟩) (grandOccupationZeroModeEquiv.symm a).2).val z‖ ^ 2))
  have he : Measurable e := measurable_coherentPosition_mk n
  let : IsProbabilityMeasure (manyChartIdealOccupationPositionLaw M a) := by
    constructor
    rw [← displacedOccupationBornLaw_single, displacedOccupationBornLaw_mass]
    simp
  have hCount (z : Configuration ⟨n, M⟩) : localExchangePositionCount A (e z) = (n : ℝ≥0∞) := by
    simp [localExchangePositionCount, A, e]
  change (∫⁻ z, localExchangePositionCount A z ∂(μ.map e)) = _
  calc
    _ = ∫⁻ z, localExchangePositionCount A (e z) ∂μ := lintegral_map (measurable_localExchangePositionCount MeasurableSet.univ) he
    _ = ∫⁻ _ : Configuration ⟨n, M⟩, (n : ℝ≥0∞) ∂μ := lintegral_congr hCount
    _ = ∫⁻ _ : CoherentPositionConfiguration (Torus M), (n : ℝ≥0∞) ∂manyChartIdealOccupationPositionLaw M a :=
      (lintegral_map (μ := μ) measurable_const he).symm
    _ = _ := by simp [n]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The massive ideal auxiliary occupation first moment is bounded by the
same density and volume as its true position law. -/
theorem tsum_idealExchangeInputNumber_le_densityVolume (M : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    (∑' a : Ideal, displacedThermalWeight M β u a * (idealExchangeInputNumber a : ℝ)) ≤
      massiveIdealBoxDensity M β u * M.val ^ 3 := by
  let ρ := massiveIdealBoxDensity M β u
  let Q := weylDisplacedThermalPosition M hβ hu 0
  let A : Set (Torus M) := univ
  have hρ : 0 ≤ ρ := massiveIdealBoxDensity_nonneg_auxiliary M hβ hu
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hρ (pow_nonneg M.property.le 3))).mp
  have hMean : ENNReal.ofReal (∑' a : Ideal, displacedThermalWeight M β u a * (idealExchangeInputNumber a : ℝ)) =
      ∫⁻ z, localExchangePositionCount A z ∂Q := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun a ↦ mul_nonneg (displacedThermalWeight_pos M β u a).le (Nat.cast_nonneg _))
      (summable_displacedThermalWeight_particles (M := M) hβ hu)]
    unfold Q
    rw [weylDisplacedThermalPosition_zero_eq_idealOccupationPositionLaw M hβ hu, lintegral_sum_measure]
    apply tsum_congr
    intro a
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (displacedThermalWeight_pos M β u a).le,
      ENNReal.ofReal_natCast, lintegral_idealOccupationPositionLaw_number M a]
  rw [hMean, ENNReal.ofReal_mul hρ, ← volume_torus_univ]
  exact (weylDisplacedThermalPosition_ideal_exchange_intensity M hβ hu).1 A MeasurableSet.univ

end
end BoseEinstein

