import BoseEinstein.ExchangeFillingManyChartIdealGibbsOutput

/-! Exponential and polynomial number moments of the true independent massive Gibbs input. -/
namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators

open private displacedThermalWeight_eq_idealExchangeInput from BoseEinstein.ExchangeFillingIdealInputFreeEnergy
open private exchange_hasSum_prod_weight from BoseEinstein.LocalExchangeEntropy

noncomputable section

local notation "Ideal" => ℕ × ExcitedOccupation

private theorem idealWeight_exponentialNumber_le (M : SideLength) {β u : ℝ}
    (hβ : 0 < β) (x : Ideal) :
    displacedThermalWeight M β u x * Real.exp ((β * u / 2) * (idealExchangeInputNumber x : ℝ)) ≤
      Real.exp (massiveIdealLogPartition M (β / 2) u - massiveIdealLogPartition M β u) *
        displacedThermalWeight M (β / 2) u x := by
  rw [displacedThermalWeight_eq_idealExchangeInput M β u, displacedThermalWeight_eq_idealExchangeInput M (β / 2) u,
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_nonneg hβ.le (idealExchangeInputKinetic_nonneg M x)
  linarith only [h]

set_option maxHeartbeats 1400000 in
/-- The canonical physical factor and the massive ideal factors have a finite
joint exponential number moment for half the positive number damping. -/
theorem summable_manyChartIdealInput_totalNumber_exp {C : Type*} [Fintype C] {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (M : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    Summable (fun j : ManyChartIdealInputLabel s C ↦ manyChartIdealInputWeight s M β u j *
      Real.exp ((β * u / 2) * (manyChartIdealInputTotalNumber (b := b) j.2 : ℝ))) := by
  let Q (z : C → Ideal) := ∏ c, displacedThermalWeight M (β / 2) u (z c)
  let A := Real.exp (massiveIdealLogPartition M (β / 2) u - massiveIdealLogPartition M β u)
  let θ := β * u / 2
  have hQ₀ (z : C → Ideal) : 0 ≤ Q z := Finset.prod_nonneg (fun _ _ ↦ (displacedThermalWeight_pos M (β / 2) u _).le)
  have hQ : HasSum Q 1 := hasSum_exchangeFillingFiniteProductWeight (fun _ : C ↦ displacedThermalWeight M (β / 2) u)
    (fun _ _ ↦ (displacedThermalWeight_pos M (β / 2) u _).le) (fun _ ↦ displacedThermalWeight_hasSum M (half_pos hβ) hu)
  have hBound := (exchange_hasSum_prod_weight s.weight_nonneg hQ₀ s.weight_sum hQ).summable.mul_left
    (Real.exp (θ * (b.particles : ℝ)) * A ^ Fintype.card C)
  refine hBound.of_nonneg_of_le (fun j ↦ mul_nonneg (manyChartIdealInputWeight_nonneg s M β u j) (Real.exp_pos _).le) ?_
  intro j
  have hProduct : (∏ c, displacedThermalWeight M β u (j.2 c) * Real.exp (θ * (idealExchangeInputNumber (j.2 c) : ℝ))) ≤
      (∏ c, A * displacedThermalWeight M (β / 2) u (j.2 c)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (displacedThermalWeight_pos M β u _).le (Real.exp_pos _).le)
      (fun c _ ↦ idealWeight_exponentialNumber_le M hβ (j.2 c))
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hProduct
  rw [manyChartIdealInputTotalNumber_eq, Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum, Real.exp_add, Real.exp_sum]
  change s.weight j.1 * (∏ c, displacedThermalWeight M β u (j.2 c)) *
    (Real.exp (θ * (b.particles : ℝ)) * ∏ c, Real.exp (θ * (idealExchangeInputNumber (j.2 c) : ℝ))) ≤
      (Real.exp (θ * (b.particles : ℝ)) * A ^ Fintype.card C) * (s.weight j.1 * Q j.2)
  calc
    _ = (s.weight j.1 * Real.exp (θ * (b.particles : ℝ))) *
        ((∏ c, displacedThermalWeight M β u (j.2 c)) * ∏ c, Real.exp (θ * (idealExchangeInputNumber (j.2 c) : ℝ))) := by ring
    _ ≤ (s.weight j.1 * Real.exp (θ * (b.particles : ℝ))) * (A ^ Fintype.card C * Q j.2) :=
      mul_le_mul_of_nonneg_left hProduct (mul_nonneg (s.weight_nonneg j.1) (Real.exp_pos _).le)
    _ = _ := by ring

/-- Every fixed polynomial number cost is integrable in the actual native upper Gibbs input. -/
theorem summable_manyChartIdealInput_totalNumber_pow {C : Type*} [Fintype C] {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (M : SideLength) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (m : ℕ) :
    Summable (fun j : ManyChartIdealInputLabel s C ↦ manyChartIdealInputWeight s M β u j *
      (manyChartIdealInputTotalNumber (b := b) j.2 : ℝ) ^ m) := by
  let θ := β * u / 2
  have hθ : 0 < θ := half_pos (mul_pos hβ hu)
  have hBound := (summable_manyChartIdealInput_totalNumber_exp (C := C) s M hβ hu).mul_left
    ((m.factorial : ℝ) / θ ^ m)
  refine hBound.of_nonneg_of_le (fun j ↦ mul_nonneg (manyChartIdealInputWeight_nonneg s M β u j) (pow_nonneg (Nat.cast_nonneg _) _)) ?_
  intro j
  let N : ℝ := manyChartIdealInputTotalNumber (b := b) j.2
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have h := Real.pow_div_factorial_le_exp (θ * N) (mul_nonneg hθ.le hN) m
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at h
  have h' : N ^ m ≤ (m.factorial : ℝ) / θ ^ m * Real.exp (θ * N) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hθ m)]
    simpa only [mul_comm] using h
  exact (mul_le_mul_of_nonneg_left h' (manyChartIdealInputWeight_nonneg s M β u j)).trans_eq (by ring)

end
end BoseEinstein
