import BoseEinstein.ExchangeFillingManyChartArmColumns
import BoseEinstein.ExchangeFillingMixedGridMultiple
import BoseEinstein.ExchangeFillingUpperMixedPlateauWeight
import BoseEinstein.ExchangeFillingOccupationColumnPairEnergy

/-! The mixed spectral marginal of each native chart preserves its actual grid count. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private exchangeMixedOccupationLabel_count_le from BoseEinstein.ExchangeFillingMixedOccupationMass

noncomputable section

variable {C : Type*} [Fintype C] {L M : SideLength}

local notation "S" => Option (C × Bool)
local notation "μ" => outputSpeciesVolume L M (C := C)

set_option maxHeartbeats 2200000 in
/-- The actual mixed partial-trace columns and native occupation wave yield
the same local multiple count under the original joint input weights. -/
theorem auxiliaryMixedColumns_gridMultipleExpectation
    (c : C) (d : Bool) {I : Type} (N : I → ℕ) (w : I → ℝ)
    (hW₀ : ∀ i, 0 ≤ w i) (hWN : Summable (fun i ↦ w i * (N i : ℝ)))
    (W : ∀ i, ExchangeOccupationHilbertSum (I := Fin (N i)) μ) (hW : ∀ i, ‖W i‖ = 1)
    (v : Interaction) (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ)) :
    let s : S := some (c, d)
    let F (n : ℕ) := ExchangeMixedArmFiber N s n
    ∀ {K : ℕ → Type} [∀ n, Countable (K n)] {J : ∀ n, F n → Type} [∀ n z, Countable (J n z)],
    ∀ (_A : ∀ n, HilbertBasis (K n) ℂ (ConfigurationL2 ⟨n, M⟩))
      (B : ∀ n (z : F n), HilbertBasis (J n z) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ z.val.2.val s)))
      (D : ∀ n z, J n z → hilbertFormDomain ⟨n, M⟩ v),
      (∀ n z j, (formEmbedding ⟨n, M⟩ v (D n z j)).val =
        localExchangeOutputColumn (auxiliaryArmWave c d z.val.2.val n z.property (W z.val.1 z.val.2).val) (B n z j)) →
      (∑' n, ∑' z : F n, w z.val.1 * ∑' j, ∫ x, exchangeGridMultipleCountTest ⟨n, M⟩ base l cells x *
        ‖(formEmbedding ⟨n, M⟩ v (D n z j)).val x‖ ^ 2) =
          ∑' i, w i * ∑' k : ExchangeOccupations S (Fintype.card (Fin (N i))),
            ∫ x : ExchangeSectorPositions (outputTorus L M) k.val,
              exchangeGridMultipleCountTest ⟨k.val s, M⟩ base l cells (x s) * ‖(W i k).val x‖ ^ 2
              ∂exchangeSectorMeasure μ k.val := by
  intro s F K _ J _ A B D hD
  let Z := Σ i : I, ExchangeOccupations S (Fintype.card (Fin (N i)))
  let G (n : ℕ) := exchangeGridMultipleCountTest ⟨n, M⟩ base l cells
  let Q (z : Z) := ∫ x, G (z.2.val s) (x s) * ‖(W z.1 z.2).val x‖ ^ 2 ∂exchangeSectorMeasure μ z.2.val
  have hOcc (z : Z) : 0 ≤ Q z ∧ Q z ≤ (cells.card : ℝ) * (N z.1 : ℝ) * ‖W z.1 z.2‖ ^ 2 := by
    obtain ⟨hMeas, hG₀, hBound, _⟩ := exchangeGridMultipleCountTest_properties ⟨z.2.val s, M⟩ base l cells
    let u := (W z.1 z.2).val
    let A (x : ExchangeSectorPositions (outputTorus L M) z.2.val) := G (z.2.val s) (x s)
    have hA : Measurable A := hMeas.comp (measurable_pi_apply s)
    have hB (x : ExchangeSectorPositions (outputTorus L M) z.2.val) : A x ≤ (cells.card : ℝ) * (N z.1 : ℝ) :=
      (hBound _).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (exchangeMixedOccupationLabel_count_le N s z))
        (Nat.cast_nonneg _))
    refine ⟨integral_nonneg (fun z ↦ mul_nonneg (hG₀ _) (sq_nonneg _)), ?_⟩
    have hInt := integrable_weighted_norm_sq A hA (fun _ ↦ hG₀ _) hB u
    have hConst := integrable_weighted_norm_sq (fun _ ↦ (cells.card : ℝ) * (N z.1 : ℝ))
      measurable_const (fun _ ↦ by positivity) (fun _ ↦ le_rfl) u
    have hLe := integral_mono hInt hConst (fun x ↦ mul_le_mul_of_nonneg_right (hB x) (sq_nonneg _))
    have hNorm := norm_toLp_complex_sq (Lp.memLp u)
    rw [Lp.toLp_coeFn] at hNorm
    rw [integral_const_mul, ← hNorm] at hLe
    exact hLe
  have hColumn (n : ℕ) (z : F n) : Q z.val =
      ∑' j, ∫ x, G n x * ‖(formEmbedding ⟨n, M⟩ v (D n z j)).val x‖ ^ 2 := by
    obtain ⟨hG, hG₀, hGB, _⟩ := exchangeGridMultipleCountTest_properties ⟨n, M⟩ base l cells
    rcases z with ⟨z, rfl⟩
    have h := integral_exchangeSectorArmWave_eq_sum_column_position μ z.2.val s (W z.1 z.2).val
      (A (z.2.val s)) (B (z.2.val s) ⟨z, rfl⟩) (G _) hG hG₀ hGB
    exact h.trans (tsum_congr (fun j ↦ by rw [hD]; rfl))
  trans (∑' n, ∑' z : F n, w z.val.1 * Q z.val)
  · exact tsum_congr (fun n ↦ tsum_congr (fun z ↦ congrArg (w z.val.1 * ·) (hColumn n z).symm))
  exact tsum_exchangeFillingMixedArmFiber_position μ N s w hW₀ hWN W hW Q
    (Nat.cast_nonneg _) (fun z ↦ (hOcc z).1) (fun z ↦ (hOcc z).2)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
