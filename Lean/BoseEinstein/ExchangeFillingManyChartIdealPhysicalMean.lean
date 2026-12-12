import BoseEinstein.ExchangeFillingManyChartPhysicalMeanReadout
import BoseEinstein.ExchangeFillingManyChartIdealPureNumberDeviation

/-! Physical particle-number drift of the true upper canonical and ideal exchange. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private hasSum_exchangeFillingLpNorm from BoseEinstein.ExchangeFillingManyChartOccupationAmbient

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {b : Box} {M a : SideLength} (F : ExchangeFillingNativeChartFamily C b.side M)
variable (s : SectorSpectralTrial b (.hardSphere a))
local notation "S" => Option (C × Bool)
local notation "s₀" => (none : S)
local notation "counts" => exchangeFillingGradedArmCounts s₀
local notation "Rest" => ({t : S // t ≠ s₀} → ℕ)
local notation "Label" => ManyChartIdealInputLabel s C

local instance manyChartIdealPhysicalMeanFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1550000 in
/-- The measured outgoing physical mean differs from the canonical input
number by at most the exact ensemble-weighted pure native number deviation. -/
theorem abs_manyChartIdealUpper_physicalMean_sub_le_nativeDeviation (K r : ℝ) (w : BoundedRepulsion)
    (hb : 0 < b.particles) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (out : FockSpectralTrial b.side (.hardSphere a)) :
    let N (j : Label) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let ψ (j : Label) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let P := manyChartIdealInputWeight (C := C) s M β u
    let Occ (j : Label) := ExchangeOccupations S (Fintype.card (Fin (N j)))
    let D (j : Label) := ∑ k : Occ j, |(k.val none : ℝ) - b.particles| * ‖W j k‖ ^ 2
    (∀ n, out.numberWeight n = ∑' jd : Label × Rest, P jd.1 * ‖ψ jd.1 (counts n jd.2)‖ ^ 2) →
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
  exact ⟨h, (abs_meanParticles_sub_le_numberDeviation out b.particles).trans_eq h.tsum_eq⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
