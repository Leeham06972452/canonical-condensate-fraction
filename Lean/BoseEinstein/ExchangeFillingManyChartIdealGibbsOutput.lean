import BoseEinstein.ExchangeFillingManyChartIdealGibbsInput
import BoseEinstein.ExchangeFillingManyChartUpperProduct

/-! The actual normalized canonical and massive ideal joint upper output. -/
namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily GoodSiteRouting
open scoped Classical ENNReal BigOperators

open private exchange_hasSum_prod_weight from BoseEinstein.LocalExchangeEntropy

noncomputable section

local notation "Ideal" => ℕ × ExcitedOccupation

variable {C : Type*} [Fintype C] {b : Box} {v : Interaction}

def manyChartIdealInputTotalNumber (z : C → Ideal) : ℕ :=
  ∑ i, manyChartIdealInputNumberBySpecies (b := b) z i

theorem manyChartIdealInputTotalNumber_eq (z : C → Ideal) :
    manyChartIdealInputTotalNumber (b := b) z = b.particles + ∑ c, idealExchangeInputNumber (z c) := by
  unfold manyChartIdealInputTotalNumber
  rw [Fintype.sum_option]
  rfl

set_option maxHeartbeats 1200000 in
/-- The actual finite product Gibbs count has its full second number moment. -/
theorem summable_manyChartIdealInput_totalNumber_sq (s : SectorSpectralTrial b v) (M : SideLength)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    Summable (fun j : ManyChartIdealInputLabel s C ↦ manyChartIdealInputWeight s M β u j *
      (manyChartIdealInputTotalNumber (b := b) j.2 : ℝ) ^ 2) := by
  let A (z : C → Ideal) := ∏ c, displacedThermalWeight M β u (z c)
  let n (z : C → Ideal) := ∑ c, idealExchangeInputNumber (z c)
  have hA₀ (z : C → Ideal) : 0 ≤ A z := Finset.prod_nonneg (fun _ _ ↦ (displacedThermalWeight_pos M β u _).le)
  have hA₂ : Summable (fun z ↦ A z * (n z : ℝ) ^ 2) :=
    summable_exchangeFillingFiniteProductNumber_sq (fun _ : C ↦ displacedThermalWeight M β u)
      (fun _ _ ↦ (displacedThermalWeight_pos M β u _).le) (fun _ ↦ displacedThermalWeight_hasSum M hβ hu)
      (fun _ ↦ idealExchangeInputNumber) (fun _ ↦ summable_idealExchangeInputNumber_sq M hβ hu)
  have hProd : Summable (fun j : ManyChartIdealInputLabel s C ↦ s.weight j.1 * (A j.2 * (n j.2 : ℝ) ^ 2)) :=
    (exchange_hasSum_prod_weight s.weight_nonneg (fun z ↦ mul_nonneg (hA₀ z) (sq_nonneg _)) s.weight_sum hA₂.hasSum).summable
  have hTop : Summable (fun j : ManyChartIdealInputLabel s C ↦ manyChartIdealInputWeight s M β u j *
      (2 * (b.particles : ℝ) ^ 2) + 2 * (s.weight j.1 * (A j.2 * (n j.2 : ℝ) ^ 2))) :=
    ((manyChartIdealInputWeight_hasSum s M hβ hu).summable.mul_right _).add (hProd.mul_left 2)
  refine hTop.of_nonneg_of_le (fun j ↦ mul_nonneg (manyChartIdealInputWeight_nonneg s M β u j) (sq_nonneg _)) ?_
  intro j
  have hN : (manyChartIdealInputTotalNumber (b := b) j.2 : ℝ) = (b.particles : ℝ) + (n j.2 : ℝ) := by
    rw [manyChartIdealInputTotalNumber_eq, Nat.cast_add]
  have hSq : ((b.particles : ℝ) + (n j.2 : ℝ)) ^ 2 ≤ 2 * (b.particles : ℝ) ^ 2 + 2 * (n j.2 : ℝ) ^ 2 := by
    nlinarith only [sq_nonneg ((b.particles : ℝ) - (n j.2 : ℝ))]
  rw [hN]
  exact (mul_le_mul_of_nonneg_left hSq (manyChartIdealInputWeight_nonneg s M β u j)).trans_eq (by
    change s.weight j.1 * A j.2 * _ = s.weight j.1 * A j.2 * _ + _
    ring)

theorem summable_manyChartIdealInput_totalNumber (s : SectorSpectralTrial b v) (M : SideLength)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    Summable (fun j : ManyChartIdealInputLabel s C ↦ manyChartIdealInputWeight s M β u j *
      (manyChartIdealInputTotalNumber (b := b) j.2 : ℝ)) := by
  refine (summable_manyChartIdealInput_totalNumber_sq s M hβ hu).of_nonneg_of_le
    (fun j ↦ mul_nonneg (manyChartIdealInputWeight_nonneg s M β u j) (Nat.cast_nonneg _)) ?_
  intro j
  let q := manyChartIdealInputTotalNumber (b := b) j.2
  have h : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
    by_cases hq : q = 0
    · simp [hq]
    · have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hq)
      simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg (α := ℝ) q)
  exact mul_le_mul_of_nonneg_left h (manyChartIdealInputWeight_nonneg s M β u j)

def manyChartIdealInputLastLabel (z : C → Ideal) : ℕ := manyChartIdealInputTotalNumber (b := b) z - 1

theorem manyChartIdealInputLastLabel_add_one (hb : 0 < b.particles) (z : C → Ideal) :
    manyChartIdealInputLastLabel (b := b) z + 1 = manyChartIdealInputTotalNumber (b := b) z := by
  have hN : 0 < manyChartIdealInputTotalNumber (b := b) z := by rw [manyChartIdealInputTotalNumber_eq]; omega
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt hN)

def manyChartIdealInputLabels (hb : 0 < b.particles) (z : C → Ideal) :
    (Σ s, Fin (manyChartIdealInputNumberBySpecies (b := b) z s)) ≃ Fin (manyChartIdealInputLastLabel (b := b) z + 1) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma, Fintype.card_fin, manyChartIdealInputLastLabel_add_one hb z]
    simp only [Fintype.card_fin, manyChartIdealInputTotalNumber])

variable [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] {M : SideLength}

set_option maxHeartbeats 900000 in
/-- The normalized actual simultaneous canonical upper output of each
joint Gibbs label in a positive physical sector. -/
def manyChartIdealUpperOutput (F : ExchangeFillingNativeChartFamily C b.side M) (K r : ℝ)
    (s : SectorSpectralTrial b v) (w : BoundedRepulsion) (hb : 0 < b.particles) (j : ManyChartIdealInputLabel s C) :
    ExchangeOccupationHilbertSum (I := Fin (manyChartIdealInputLastLabel (b := b) j.2 + 1))
      (outputSpeciesVolume b.side M (C := C)) :=
  F.upperProductOccupations K r (manyChartIdealInputNumberBySpecies (b := b) j.2)
    (manyChartIdealInputLabels hb j.2) (manyChartIdealInputJet s M w j)

/-- Norm preservation of the actual independent massive ideal upper output. -/
theorem norm_manyChartIdealUpperOutput (F : ExchangeFillingNativeChartFamily C b.side M) (K r : ℝ)
    (s : SectorSpectralTrial b v) (w : BoundedRepulsion) (hb : 0 < b.particles) (j : ManyChartIdealInputLabel s C) :
    ‖manyChartIdealUpperOutput F K r s w hb j‖ = 1 := by
  unfold manyChartIdealUpperOutput
  rw [F.norm_upperProductOccupations K r _ _ _ (manyChartIdealInputJet_isBosonic s M w j)]
  simp only [norm_manyChartIdealInputJet_wave, Finset.prod_const_one]

end
end BoseEinstein
