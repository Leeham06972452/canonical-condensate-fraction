import BoseEinstein.ExchangeFillingManyChartPhysicalPositionReadout
import BoseEinstein.ExchangeFillingManyChartIdealDiscardMean

/-! Coarse local costs for the genuinely measured upper discarded output. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

variable {C : Type} [Fintype C] {b : Box} {M : SideLength} {v : Interaction}
variable (F : ExchangeFillingNativeChartFamily C b.side M) (s : SectorSpectralTrial b v)

/-- Exact physical chart containment and volume bound reduce the common
screen collision coefficient to neighborhood mass and local box volume. -/
theorem sum_upperScreenMeanBudget_le {K ρ B : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (hρ : 0 ≤ ρ) (hB : ρ ≤ B) {A : Set (Torus b.side)} (hA : MeasurableSet A) (hSub : F.physicalChartUnion ⊆ A) :
    let n := ∫ X, (localNumber A X : ℝ) ∂s.exchangePositionMeasure
    (∑ c, (ENNReal.ofReal ρ *
      (∫⁻ X, localExchangePositionCount (exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K) X
        ∂manyChartPhysicalPositionLaw s) +
      ENNReal.ofReal (2 * ρ ^ 2) * volume (exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K))) ≤
      ENNReal.ofReal ((B + 250 * B ^ 2) * ((Fintype.card C : ℝ) * K ^ 3 + n)) := by
  intro n
  have hn : 0 ≤ n := integral_nonneg (fun _ ↦ Nat.cast_nonneg _)
  have hB₀ : 0 ≤ B := hρ.trans hB
  have hPhys :
      (∑ c, ∫⁻ z, localExchangePositionCount (exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K) z
        ∂manyChartPhysicalPositionLaw s) ≤ ENNReal.ofReal n := by
    rw [← lintegral_manyChartPhysicalPositionLaw_count_eq s hA]
    apply (F.sum_lintegral_upperScreen_le_chartUnion s hK hF).trans
    apply lintegral_mono
    intro z
    unfold localExchangePositionCount
    exact Finset.sum_le_sum (fun _ _ ↦ indicator_le_indicator_of_subset hSub (fun _ ↦ zero_le) _)
  have hVol : (∑ c, volume (exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K)) ≤
      ENNReal.ofReal ((Fintype.card C : ℝ) * (5 * K) ^ 3) := by
    calc
      _ ≤ ∑ _ : C, ENNReal.ofReal ((5 * K) ^ 3) := Finset.sum_le_sum
        (fun c _ ↦ F.volume_upperScreenRegion_auxiliary_le hK hF c)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hB₂ : 2 * ρ ^ 2 ≤ 2 * B ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hB 2) (by norm_num)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal n +
        ENNReal.ofReal (2 * B ^ 2) * ENNReal.ofReal ((Fintype.card C : ℝ) * (5 * K) ^ 3) :=
      add_le_add (mul_le_mul (ENNReal.ofReal_le_ofReal hB) hPhys zero_le zero_le)
        (mul_le_mul (ENNReal.ofReal_le_ofReal hB₂) hVol zero_le zero_le)
    _ = ENNReal.ofReal (B * n + 2 * B ^ 2 * ((Fintype.card C : ℝ) * (5 * K) ^ 3)) := by
      rw [← ENNReal.ofReal_mul hB₀, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B ^ 2),
        ← ENNReal.ofReal_add (mul_nonneg hB₀ hn) (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hCard : 0 ≤ (Fintype.card C : ℝ) * K ^ 3 := by positivity
      have h₁ : 0 ≤ B * ((Fintype.card C : ℝ) * K ^ 3) := mul_nonneg hB₀ hCard
      have h₂ : 0 ≤ 250 * B ^ 2 * n := by positivity
      nlinarith only [h₁, h₂]

variable [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]

local notation "I" => ManyChartIdealInputLabel s C
local notation "S" => Option (C × Bool)
local notation "Rest[" t "]" => ({q : S // q ≠ t} → ℕ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1050000 in
/-- The actual discarded Fock outputs charge at most a universal constant
times the cubic short radius scale and the original local input population. -/
theorem sum_manyChartIdealUpper_discardedMean_le_coarse {K r R B : ℝ}
    (hK : 0 < K) (hr : 0 < r)
    (hF : F.IsCanonicalUpper K) (hSmall : 3 * r ≤ K / 16) (w : BoundedRepulsion) (hb : 0 < b.particles)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (hrScale : r ≤ R * u)
    (hρ : 0 ≤ massiveIdealBoxDensity M β u) (hB : massiveIdealBoxDensity M β u ≤ B)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (hSub : F.physicalChartUnion ⊆ A)
    (vOut : C → Interaction) (out : ∀ c, FockSpectralTrial M (vOut c)) :
    let N (j : I) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let ψ (j : I) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let P := manyChartIdealInputWeight (C := C) s M β u
    (∀ c n, (out c).numberWeight n = ∑' jd : I × Rest[some (c, true)], P jd.1 *
      ‖ψ jd.1 (exchangeFillingGradedArmCounts (some (c, true)) n jd.2)‖ ^ 2) →
    (∑ c : C, (out c).meanParticles) ≤
      (108 * Real.pi * R ^ 3 * (B + 250 * B ^ 2)) * u ^ 3 *
        ((Fintype.card C : ℝ) * K ^ 3 + ∫ X, (localNumber A X : ℝ) ∂s.exchangePositionMeasure) := by
  intro N W ψ P hNumber
  let n := ∫ X, (localNumber A X : ℝ) ∂s.exchangePositionMeasure
  let E := (B + 250 * B ^ 2) * ((Fintype.card C : ℝ) * K ^ 3 + n)
  have hn : 0 ≤ n := integral_nonneg (fun _ ↦ Nat.cast_nonneg _)
  have hB₀ : 0 ≤ B := hρ.trans hB
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hDiscard := F.hasSum_manyChartIdealUpperPureDiscardCount s K r w hb hβ hu vOut out hNumber
  have hP₀ : ∀ j, 0 ≤ P j := manyChartIdealInputWeight_nonneg (C := C) s M β u
  have hD₀ (j : I) : 0 ≤ F.manyChartIdealUpperPureDiscardCount s K r w hb j :=
    Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)) (sq_nonneg _))
  have hMeasure : ENNReal.ofReal (∑ c : C, (out c).meanParticles) =
      ∑' j : I, ENNReal.ofReal (P j) * ENNReal.ofReal (F.manyChartIdealUpperPureDiscardCount s K r w hb j) := by
    rw [← hDiscard.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hP₀ j) (hD₀ j)) hDiscard.summable]
    exact tsum_congr (fun j ↦ ENNReal.ofReal_mul (hP₀ j))
  have hRestricted : ENNReal.ofReal (∑ c : C, (out c).meanParticles) ≤
      ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3) * ENNReal.ofReal E := by
    rw [hMeasure]
    exact (F.tsum_manyChartIdealUpperPureDiscardCount_le s hK hr hF hSmall w hb hβ hu).trans
      (mul_le_mul_of_nonneg_left (F.sum_upperScreenMeanBudget_le s hK hF hρ hB hA hSub) zero_le)
  have hPos : 0 ≤ 4 * Real.pi * (3 * r) ^ 3 := by positivity
  rw [← ENNReal.ofReal_mul hPos] at hRestricted
  apply ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hPos hE)).mp hRestricted).trans
  have hScale := pow_le_pow_left₀ hr.le hrScale 3
  have hConst : 0 ≤ 108 * Real.pi * E := by positivity
  have hR₀ := mul_le_mul_of_nonneg_left hScale hConst
  dsimp only [E, n] at hR₀ ⊢
  rw [mul_pow] at hR₀
  convert hR₀ using 1 <;> ring

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

