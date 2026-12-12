import BoseEinstein.ExchangeFillingManyChartIdealPureNumberDeviation
import BoseEinstein.ExchangeFillingManyChartUpperIdealScreen

/-! Exact averaging of the positive physical deviation costs in the upper Gibbs input. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal

open private exchange_hasSum_prod_weight from BoseEinstein.LocalExchangeEntropy

noncomputable section

variable {C : Type} [Fintype C] {b : Box} {v : Interaction} {M : SideLength}
variable (s : SectorSpectralTrial b v)

local notation "Ideal" => ℕ × ExcitedOccupation
local notation "I" => ManyChartIdealInputLabel s C
local notation "S" => Option (C × Bool)

local instance idealDeviationBoundFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

omit [Fintype C] in
private theorem summable_displacedThermalWeight_particles {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    Summable (fun x : Ideal ↦ displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) := by
  apply (summable_idealExchangeInputNumber_sq M hβ hu).of_nonneg_of_le
    (fun x ↦ mul_nonneg (displacedThermalWeight_pos M β u x).le (Nat.cast_nonneg _))
  intro x
  apply mul_le_mul_of_nonneg_left _ (displacedThermalWeight_pos M β u x).le
  exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) (idealExchangeInputNumber x))

private theorem hasSum_manyChartIdealInput_auxiliaryCount {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasSum (fun j : I ↦ manyChartIdealInputWeight s M β u j * ∑ c, (idealExchangeInputNumber (j.2 c) : ℝ))
      (Fintype.card C * ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) := by
  let Q (x : C → Ideal) := ∏ c, displacedThermalWeight M β u (x c)
  let A (x : C → Ideal) := ∑ c, (idealExchangeInputNumber (x c) : ℝ)
  have hQ : ∀ x, 0 ≤ Q x := fun x ↦ Finset.prod_nonneg (fun c _ ↦ (displacedThermalWeight_pos M β u (x c)).le)
  have hA : ∀ x, 0 ≤ A x := fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  have hSum : HasSum (fun x ↦ Q x * A x)
      (Fintype.card C * ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      hasSum_exchangeFillingFiniteProductWeight_mul_sum (fun _ : C ↦ displacedThermalWeight M β u)
        (fun _ x ↦ (displacedThermalWeight_pos M β u x).le) (fun _ ↦ displacedThermalWeight_hasSum M hβ hu)
        (fun _ x ↦ (idealExchangeInputNumber x : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
        (fun _ ↦ ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ))
        (fun _ ↦ (summable_displacedThermalWeight_particles (M := M) hβ hu).hasSum)
  simpa only [manyChartIdealInputWeight, Q, A, ← mul_assoc, one_mul] using
    exchange_hasSum_prod_weight s.weight_nonneg (fun x ↦ mul_nonneg (hQ x) (hA x)) s.weight_sum hSum

private theorem tsum_manyChartIdealInput_physicalTest
    (g : CoherentPositionConfiguration (Torus b.side) → ℝ≥0∞)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    (∑' j : I, ENNReal.ofReal (manyChartIdealInputWeight s M β u j) *
      ∫⁻ z, g z ∂manyChartPhysicalPurePositionLaw s j.1) =
      ∫⁻ z, g z ∂manyChartPhysicalPositionLaw s := by
  let Q (x : C → Ideal) := ∏ c, displacedThermalWeight M β u (x c)
  have hQ₀ (x : C → Ideal) : 0 ≤ Q x := Finset.prod_nonneg (fun c _ ↦ (displacedThermalWeight_pos M β u (x c)).le)
  have hQ : HasSum Q 1 := hasSum_exchangeFillingFiniteProductWeight (fun _ : C ↦ displacedThermalWeight M β u)
    (fun _ x ↦ (displacedThermalWeight_pos M β u x).le) (fun _ ↦ displacedThermalWeight_hasSum M hβ hu)
  have h : ∑' x, ENNReal.ofReal (Q x) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hQ₀ hQ.summable, hQ.tsum_eq, ENNReal.ofReal_one]
  rw [ENNReal.tsum_prod', manyChartPhysicalPositionLaw, lintegral_sum_measure]
  apply tsum_congr
  intro i
  rw [lintegral_smul_measure, smul_eq_mul]
  calc
    _ = ∑' j, (ENNReal.ofReal (s.weight i) * ∫⁻ z, g z ∂manyChartPhysicalPurePositionLaw s i) * ENNReal.ofReal (Q j) := by
      apply tsum_congr
      intro j
      rw [show manyChartIdealInputWeight s M β u (i, j) = s.weight i * Q j from rfl,
        ENNReal.ofReal_mul (s.weight_nonneg i)]
      ac_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left, h, mul_one]

variable [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The actual Gibbs-weighted native upper number deviation is bounded by
the original canonical population in the chart union and the total ideal mean. -/
theorem manyChartIdealUpper_nativePhysicalNumberDeviation_le
    (F : ExchangeFillingNativeChartFamily C b.side M) (K r : ℝ) (w : BoundedRepulsion) (hb : 0 < b.particles)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let N (j : I) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let P := manyChartIdealInputWeight (C := C) s M β u
    let D (j : I) := ∑ k : ExchangeOccupations S (Fintype.card (Fin (N j))), |(k.val none : ℝ) - b.particles| * ‖W j k‖ ^ 2
    (∑' j, ENNReal.ofReal (P j) * ENNReal.ofReal (D j)) ≤
      (∫⁻ X, localExchangePositionCount F.physicalChartUnion X ∂manyChartPhysicalPositionLaw s) +
        ENNReal.ofReal (Fintype.card C * ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)) := by
  intro N W P D
  let g := localExchangePositionCount F.physicalChartUnion
  let A (j : I) := ∑ c, (idealExchangeInputNumber (j.2 c) : ℝ)
  have hg : Measurable g := measurable_localExchangePositionCount F.measurableSet_physicalChartUnion
  have hD (j : I) : ENNReal.ofReal (D j) ≤
      (∫⁻ z, g z ∂manyChartPhysicalPurePositionLaw s j.1) + ENNReal.ofReal (A j) := by
    have h := F.manyChartIdealUpper_purePhysicalNumberDeviation_le K r s w hb j
    have hCast : ENNReal.ofReal (A j) = ∑ c, (idealExchangeInputNumber (j.2 c) : ℝ≥0∞) := by
      simp only [A, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hCast, manyChartPhysicalPurePositionLaw, lintegral_map hg (measurable_coherentPosition_mk b.particles)]
    exact h
  have hAux := hasSum_manyChartIdealInput_auxiliaryCount (C := C) (M := M) s hβ hu
  have hP₀ : ∀ j, 0 ≤ P j := manyChartIdealInputWeight_nonneg s M β u
  have hA₀ (j : I) : 0 ≤ A j := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  calc
    _ ≤ ∑' j, ENNReal.ofReal (P j) * ((∫⁻ z, g z ∂manyChartPhysicalPurePositionLaw s j.1) + ENNReal.ofReal (A j)) :=
      ENNReal.tsum_le_tsum fun j ↦ mul_le_mul le_rfl (hD j) zero_le zero_le
    _ = _ := by
      simp_rw [mul_add, ← ENNReal.ofReal_mul (hP₀ _)]
      rw [ENNReal.tsum_add, tsum_manyChartIdealInput_physicalTest (C := C) (M := M) s g hβ hu,
        ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hP₀ j) (hA₀ j)) hAux.summable, hAux.tsum_eq]

end
end ExchangeFillingNativeChartFamily
end BoseEinstein

