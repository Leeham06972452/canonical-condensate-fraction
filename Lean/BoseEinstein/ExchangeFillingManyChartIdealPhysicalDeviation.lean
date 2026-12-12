import BoseEinstein.ExchangeFillingManyChartPhysicalMeanReadout
import BoseEinstein.ExchangeFillingManyChartIdealWeightedNumberDeviation
import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryCap

/-! Physical particle-number drift for the native upper exchange with either interaction. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private hasSum_exchangeFillingLpNorm from BoseEinstein.ExchangeFillingManyChartOccupationAmbient

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M : SideLength} {v : Interaction} (F : ExchangeFillingNativeChartFamily C b.side M)
variable (s : SectorSpectralTrial b v)
local notation "S" => Option (C × Bool)
local notation "s₀" => (none : S)
local notation "counts" => exchangeFillingGradedArmCounts s₀
local notation "Rest" => ({t : S // t ≠ s₀} → ℕ)
local notation "Label" => ManyChartIdealInputLabel s C

local instance manyChartIdealPhysicalDeviationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1550000 in
/-- The measured outgoing physical mean differs from the canonical input
number by at most the exact ensemble-weighted pure native number deviation. -/
theorem manyChartIdealUpper_physicalMeanDeviation (K r : ℝ) (w : BoundedRepulsion)
    (hb : 0 < b.particles) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (out : FockSpectralTrial b.side v) :
    let N (j : Label) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let ψ (j : Label) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let P := manyChartIdealInputWeight (C := C) s M β u
    let Occ (j : Label) := ExchangeOccupations S (Fintype.card (Fin (N j)))
    let D (j : Label) := ∑ k : Occ j, |(k.val none : ℝ) - b.particles| * ‖W j k‖ ^ 2
    (∀ n, out.numberWeight n = ∑' jd : Label × Rest, P jd.1 * ‖ψ jd.1 (counts n jd.2)‖ ^ 2) →
    Summable (fun j ↦ P j * D j) ∧
      HasSum (fun n ↦ out.numberWeight n * |(n : ℝ) - b.particles|) (∑' j, P j * D j) ∧
      |out.meanParticles - b.particles| ≤ ∑' j, P j * D j := by
  intro N W ψ P Occ D hNumber
  have hD (j : Label) : D j ≤ (N j : ℝ) := by
    have hb_le : b.particles ≤ N j := by
      rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2, manyChartIdealInputTotalNumber_eq]
      omega
    have hK (k : Occ j) : (k.val none : ℝ) ≤ (N j : ℝ) := by
      have hk := Finset.single_le_sum (f := k.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (none : S))
      exact_mod_cast hk.trans_eq (k.property.trans (Fintype.card_fin _))
    have hB : (b.particles : ℝ) ≤ (N j : ℝ) := Nat.cast_le.mpr hb_le
    have hBound (k : Occ j) : |(k.val none : ℝ) - b.particles| ≤ (N j : ℝ) :=
      abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α := ℝ) (k.val none), hB],
        by linarith only [hK k, Nat.cast_nonneg (α := ℝ) b.particles]⟩
    have hM : ∑ k : Occ j, ‖W j k‖ ^ 2 = 1 := by
      have h := (hasSum_exchangeFillingLpNorm (W j)).tsum_eq
      rw [tsum_fintype, norm_manyChartIdealUpperOutput F K r s w hb j, one_pow] at h
      exact h
    calc
      _ ≤ ∑ k : Occ j, (N j : ℝ) * ‖W j k‖ ^ 2 := Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_right (hBound k) (sq_nonneg _))
      _ = _ := by rw [← Finset.mul_sum, hM, mul_one]
  have hP := manyChartIdealInputWeight_nonneg (C := C) s M β u
  have hD₀ (j : Label) : 0 ≤ D j := Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hCount : Summable (fun j ↦ P j * (N j : ℝ)) := by
    refine (summable_manyChartIdealInput_totalNumber_pow (C := C) s M hβ hu 1).congr (fun j ↦ ?_)
    simp only [N, manyChartIdealInputLastLabel_add_one hb j.2, pow_one]
    rfl
  have hDsum : Summable (fun j ↦ P j * D j) :=
    hCount.of_nonneg_of_le (fun j ↦ mul_nonneg (hP j) (hD₀ j)) (fun j ↦ mul_le_mul_of_nonneg_left (hD j) (hP j))
  have h := hasSum_manyChartPhysical_numberObservable out N W P hP (fun n ↦ |(n : ℝ) - b.particles|)
    (fun _ ↦ abs_nonneg _) hNumber hDsum
  exact ⟨hDsum, h, (abs_meanParticles_sub_le_numberDeviation out b.particles).trans_eq h.tsum_eq⟩


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The absolute change in physical number on the actual outgoing Fock law
is paid by the original chart population and the original auxiliary mean for either interaction. -/
theorem tsum_manyChartIdealUpper_physicalDeviation_le_coarse_of_interaction
    {K r B : ℝ} (hK : 0 < K) (hM : M.val = 24 * K) (w : BoundedRepulsion) (hb : 0 < b.particles)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (hB : massiveIdealBoxDensity M β u ≤ B)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (hSub : F.physicalChartUnion ⊆ A)
    (out : FockSpectralTrial b.side v) :
    let N (j : Label) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let ψ (j : Label) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let P := manyChartIdealInputWeight (C := C) s M β u
    (∀ n, out.numberWeight n = ∑' jd : Label × Rest, P jd.1 * ‖ψ jd.1 (exchangeFillingGradedArmCounts none n jd.2)‖ ^ 2) →
    (∑' n, out.numberWeight n * |(n : ℝ) - b.particles|) ≤ (1 + 24 ^ 3 * B) *
      ((Fintype.card C : ℝ) * K ^ 3 + ∫ X, (localNumber A X : ℝ) ∂s.exchangePositionMeasure) := by
  intro N W ψ P hNumber
  let n := ∫ X, (localNumber A X : ℝ) ∂s.exchangePositionMeasure
  let E := ∑ c : C, ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)
  let D (j : Label) := ∑ k : ExchangeOccupations S (Fintype.card (Fin (N j))), |(k.val none : ℝ) - b.particles| * ‖W j k‖ ^ 2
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
  have hP₀ (j : Label) : 0 ≤ P j := manyChartIdealInputWeight_nonneg s M β u j
  have hD₀ (j : Label) : 0 ≤ D j := Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  obtain ⟨hSum, hOut, _⟩ := F.manyChartIdealUpper_physicalMeanDeviation s K r w hb hβ hu out hNumber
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
