import BoseEinstein.ExchangeFillingManyChartIdealPhysicalMean
import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryCap

/-! The genuine upper hard-sphere physical number deviation has the local rough-exchange size. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M a : SideLength} (F : ExchangeFillingNativeChartFamily C b.side M)
variable (s : SectorSpectralTrial b (.hardSphere a))

local notation "S" => Option (C × Bool)
local notation "I" => ManyChartIdealInputLabel s C
local notation "Rest" => ({q : S // q ≠ (none : S)} → ℕ)
local instance idealDeviationCoarseFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The absolute change in physical number on the actual outgoing Fock law
is paid by the original chart population and the original auxiliary mean. -/
theorem tsum_manyChartIdealUpper_physicalDeviation_le_coarse
    {K r B : ℝ} (hK : 0 < K) (hM : M.val = 24 * K) (w : BoundedRepulsion) (hb : 0 < b.particles)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (hB : massiveIdealBoxDensity M β u ≤ B)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (hSub : F.physicalChartUnion ⊆ A)
    (out : FockSpectralTrial b.side (.hardSphere a)) :
    let N (j : I) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let ψ (j : I) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let P := manyChartIdealInputWeight (C := C) s M β u
    (∀ n, out.numberWeight n = ∑' jd : I × Rest, P jd.1 * ‖ψ jd.1 (exchangeFillingGradedArmCounts none n jd.2)‖ ^ 2) →
    (∑' n, out.numberWeight n * |(n : ℝ) - b.particles|) ≤ (1 + 24 ^ 3 * B) *
      ((Fintype.card C : ℝ) * K ^ 3 + ∫ X, (localNumber A X : ℝ) ∂s.exchangePositionMeasure) := by
  intro N W ψ P hNumber
  let n := ∫ X, (localNumber A X : ℝ) ∂s.exchangePositionMeasure
  let E := ∑ c : C, ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)
  let D (j : I) := ∑ k : ExchangeOccupations S (Fintype.card (Fin (N j))), |(k.val none : ℝ) - b.particles| * ‖W j k‖ ^ 2
  have hn : 0 ≤ n := integral_nonneg (fun _ ↦ Nat.cast_nonneg _)
  have hE₀ : 0 ≤ E := Finset.sum_nonneg (fun _ _ ↦ tsum_nonneg (fun x ↦
    mul_nonneg (displacedThermalWeight_pos M β u x).le (Nat.cast_nonneg _)))
  have hρ₀ := massiveIdealBoxDensity_nonneg_auxiliary M hβ hu
  have hB₀ := hρ₀.trans hB
  have hE : E ≤ (Fintype.card C : ℝ) * B * (24 * K) ^ 3 := by
    simp only [E, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (tsum_idealExchangeInputNumber_le_densityVolume M hβ hu).trans
      ((mul_le_mul_of_nonneg_right hB (pow_nonneg M.property.le 3)).trans_eq (by rw [hM]))
  have hP₀ (j : I) : 0 ≤ P j := manyChartIdealInputWeight_nonneg s M β u j
  have hD₀ (j : I) : 0 ≤ D j := Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hOut : HasSum (fun n ↦ out.numberWeight n * |(n : ℝ) - b.particles|) (∑' j : I, P j * D j) :=
    (F.abs_manyChartIdealUpper_physicalMean_sub_le_nativeDeviation s K r w hb hβ hu out hNumber).1
  have hSum : Summable (fun j : I ↦ P j * D j) := by
    refine (summable_manyChartIdealInput_totalNumber (C := C) s M hβ hu).of_nonneg_of_le
      (fun j ↦ mul_nonneg (hP₀ j) (hD₀ j)) ?_
    intro j
    have hNorm : (∑ k : ExchangeOccupations S (Fintype.card (Fin (N j))), ‖W j k‖ ^ 2) = 1 := by
      have h := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (W j)).tsum_eq
      rw [show ‖W j‖ = 1 from norm_manyChartIdealUpperOutput F K r s w hb j] at h
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, one_pow, tsum_fintype] using h
    have hNb : b.particles ≤ N j := by
      rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2, manyChartIdealInputTotalNumber_eq]
      omega
    have hD : D j ≤ N j := by
      calc
        _ ≤ ∑ k : ExchangeOccupations S (Fintype.card (Fin (N j))), (N j : ℝ) * ‖W j k‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro k _
          have hk : k.val none ≤ N j := (Finset.single_le_sum (f := k.val) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (none : S))).trans_eq (k.property.trans (Fintype.card_fin _))
          have h₁ : (k.val none : ℝ) ≤ N j := Nat.cast_le.mpr hk
          have h₂ : (b.particles : ℝ) ≤ N j := Nat.cast_le.mpr hNb
          exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [h₂, Nat.cast_nonneg (α := ℝ) (k.val none)],
            by linarith only [h₁, Nat.cast_nonneg (α := ℝ) b.particles]⟩) (sq_nonneg _)
        _ = _ := by rw [← Finset.mul_sum, hNorm, mul_one]
    exact (mul_le_mul_of_nonneg_left hD (hP₀ j)).trans_eq
      (congrArg (P j * ·) (congrArg (fun q : ℕ ↦ (q : ℝ)) (manyChartIdealInputLastLabel_add_one hb j.2)))
  have hBound := F.manyChartIdealUpper_nativePhysicalNumberDeviation_le s K r w hb hβ hu
  have hPop : (∫⁻ z, localExchangePositionCount F.physicalChartUnion z ∂manyChartPhysicalPositionLaw s) ≤ ENNReal.ofReal n := by
    rw [← lintegral_manyChartPhysicalPositionLaw_count_eq s hA]
    apply lintegral_mono
    intro z
    unfold localExchangePositionCount
    exact Finset.sum_le_sum (fun _ _ ↦ indicator_le_indicator_of_subset hSub (fun _ ↦ zero_le) _)
  have hEq : ENNReal.ofReal (∑' n, out.numberWeight n * |(n : ℝ) - b.particles|) =
      ∑' j, ENNReal.ofReal (P j) * ENNReal.ofReal (D j) := by
    rw [hOut.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hP₀ j) (hD₀ j)) hSum]
    exact tsum_congr (fun j ↦ ENNReal.ofReal_mul (hP₀ j))
  have hEeq : E = (Fintype.card C : ℝ) * ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ) := by
    simp [E]
  have hN : ENNReal.ofReal (∑' n, out.numberWeight n * |(n : ℝ) - b.particles|) ≤ ENNReal.ofReal (n + E) := by
    rw [hEq, ENNReal.ofReal_add hn hE₀]
    exact hBound.trans (add_le_add hPop ((congrArg ENNReal.ofReal hEeq.symm).le))
  apply ((ENNReal.ofReal_le_ofReal_iff (add_nonneg hn hE₀)).mp hN).trans
  have hExtra : 0 ≤ (Fintype.card C : ℝ) * K ^ 3 + 24 ^ 3 * B * n := by positivity
  nlinarith only [hE, hExtra]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein


