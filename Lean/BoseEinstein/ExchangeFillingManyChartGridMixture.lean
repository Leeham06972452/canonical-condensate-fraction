import BoseEinstein.ExchangeFillingManyChartMixedGridCount
import BoseEinstein.ExchangeCoarseUpperNativeGridSum

/-! Summing the native auxiliary grid counts commutes with the exact Gibbs mixture. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private exchangeMixedOccupationLabel_count_le from BoseEinstein.ExchangeFillingMixedOccupationMass

noncomputable section

variable {C : Type*} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

local instance manyChartGridMixtureOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

/-- The grouped position expectation of one live auxiliary grid in a pure native output. -/
def occupationAuxiliaryGridExpectation {N : ℕ} (W : ExchangeOccupationHilbertSum (I := Fin N) μ)
    (c : C) (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) : ℝ :=
  ∑ k : ExchangeOccupations S (Fintype.card (Fin N)),
    ∫ x : ExchangeSectorPositions (outputTorus L M) k.val,
      exchangeGridMultipleCountTest ⟨k.val (some (c, false)), M⟩ base l cells (x (some (c, false))) *
        ‖(W k).val x‖ ^ 2 ∂exchangeSectorMeasure μ k.val

set_option maxHeartbeats 1400000 in
/-- Each chart's native grid expectation is nonnegative and no larger
than its number of subcells times the total number of incoming particles. -/
theorem occupationAuxiliaryGridExpectation_bounds {N : ℕ}
    (W : ExchangeOccupationHilbertSum (I := Fin N) μ) (hW : ‖W‖ = 1)
    (c : C) (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) :
    0 ≤ occupationAuxiliaryGridExpectation W c base l cells ∧
      occupationAuxiliaryGridExpectation W c base l cells ≤ (cells.card : ℝ) * N := by
  let s : S := some (c, false)
  let B (k : ExchangeOccupations S (Fintype.card (Fin N))) : Box := ⟨k.val s, M⟩
  let g (k : ExchangeOccupations S (Fintype.card (Fin N))) (x : ExchangeSectorPositions (outputTorus L M) k.val) :=
    exchangeGridMultipleCountTest (B k) base l cells (x s)
  have hB := fun k ↦ exchangeGridMultipleCountTest_properties (B k) base l cells
  have hBound (k : ExchangeOccupations S (Fintype.card (Fin N))) :
      (∫ x, g k x * ‖(W k).val x‖ ^ 2 ∂exchangeSectorMeasure μ k.val) ≤
        (cells.card : ℝ) * N * ‖W k‖ ^ 2 := by
    obtain ⟨hM, h₀, hTest, _⟩ := hB k
    let w := (W k).val
    have hk : k.val s ≤ N := (Finset.single_le_sum (f := k.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans
      (k.property.trans (Fintype.card_fin _)).le
    have hh : Measurable (g k) := hM.comp (measurable_pi_apply s)
    have h (x : ExchangeSectorPositions (outputTorus L M) k.val) : g k x ≤ (cells.card : ℝ) * N :=
      (hTest (x s)).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (Nat.cast_nonneg _))
    have hi := integrable_weighted_norm_sq (g k) hh (fun _ ↦ h₀ _) h w
    have hj := integrable_weighted_norm_sq (fun _ ↦ (cells.card : ℝ) * (N : ℝ)) measurable_const
      (fun _ ↦ by positivity) (fun _ ↦ le_rfl) w
    have h1 := integral_mono hi hj (fun x ↦ mul_le_mul_of_nonneg_right (h x) (sq_nonneg _))
    rw [integral_const_mul, integral_lp_norm_sq] at h1
    exact h1
  have hSum : (∑ k : ExchangeOccupations S (Fintype.card (Fin N)), ‖W k‖ ^ 2) = 1 := by
    have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) W
    simpa only [hW, ENNReal.toReal_ofNat, Real.rpow_two, one_pow, tsum_fintype] using h.symm
  constructor
  · exact Finset.sum_nonneg (fun k _ ↦ integral_nonneg (fun x ↦ mul_nonneg ((hB k).2.1 (x s)) (sq_nonneg _)))
  · unfold occupationAuxiliaryGridExpectation
    calc
      _ ≤ ∑ k : ExchangeOccupations S (Fintype.card (Fin N)), (cells.card : ℝ) * N * ‖W k‖ ^ 2 :=
        Finset.sum_le_sum (fun k _ ↦ hBound k)
      _ = _ := by rw [← Finset.mul_sum, hSum, mul_one]

/-- Exact finite chart aggregation of the true normalized occupation expectations. -/
theorem sum_auxiliaryGridCount_eq_input_readout {I : Type} (N : I → ℕ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : Summable (fun i ↦ w i * (N i : ℝ)))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hNorm : ∀ i, ‖W i‖ = 1)
    (v : Interaction) (auxiliary : C → FockSpectralTrial M v)
    (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) (G : I → ℝ)
    (hOutput : ∀ c, (auxiliary c).localGridMultipleCountMean base l cells =
      ∑' i, w i * occupationAuxiliaryGridExpectation (W i) c base l cells)
    (hInput : ∀ i, (∑ c : C, occupationAuxiliaryGridExpectation (W i) c base l cells) = G i) :
    (∑ c : C, (auxiliary c).localGridMultipleCountMean base l cells) = ∑' i, w i * G i := by
  have hSummable (c : C) : Summable (fun i ↦ w i * occupationAuxiliaryGridExpectation (W i) c base l cells) :=
    (hW.mul_right (cells.card : ℝ)).of_nonneg_of_le
      (fun i ↦ mul_nonneg (hw i) (occupationAuxiliaryGridExpectation_bounds (W i) (hNorm i) c base l cells).1)
      (fun i ↦ (mul_le_mul_of_nonneg_left (occupationAuxiliaryGridExpectation_bounds (W i) (hNorm i) c base l cells).2
        (hw i)).trans_eq (by ring))
  simp only [hOutput]
  rw [← Summable.tsum_finsetSum (fun c _ ↦ hSummable c)]
  exact tsum_congr (fun i ↦ by rw [← Finset.mul_sum, hInput])

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
