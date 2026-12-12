import BoseEinstein.ExchangeFillingManyChartIdealKineticFreeEnergy
import BoseEinstein.ExchangeFillingManyChartIdealInputKinetic

/-! Exact Gibbs summation from pure native energy budgets to the measured free-energy balance. -/
namespace BoseEinstein

open MeasureTheory ExchangeFillingNativeChartFamily
open scoped Classical BigOperators

open private exchange_hasSum_prod_weight from BoseEinstein.LocalExchangeEntropy

noncomputable section

variable {C : Type} [Fintype C] {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) (M : SideLength)

local notation "Ideal" => ℕ × ExcitedOccupation
local notation "Label" => ManyChartIdealInputLabel s C
local notation "S" => Option (C × Bool)

/-- The physical full form energy and the actual ideal auxiliary kinetic
energies of one pure original Gibbs input, in rescaled units. -/
def manyChartIdealInputRescaledEnergy (j : Label) : ℝ :=
  rescaledKineticCoefficient * quadraticEnergy b v (hilbertJetEquiv b (s.state j.1).val) +
    ∑ c : C, idealExchangeInputKinetic M (j.2 c)

set_option maxHeartbeats 1050000 in
/-- The full independent input energy has the exact original physical mean
and one ideal kinetic mean per chart. -/
theorem hasSum_manyChartIdealInputRescaledEnergy {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasSum (fun j : Label ↦ manyChartIdealInputWeight s M β u j * manyChartIdealInputRescaledEnergy s M j)
      (rescaledKineticCoefficient * s.energy + Fintype.card C *
        (∑' x, displacedThermalWeight M β u x * idealExchangeInputKinetic M x)) := by
  let Q (z : C → Ideal) := ∏ c, displacedThermalWeight M β u (z c)
  let P (i : s.Index) := rescaledKineticCoefficient * quadraticEnergy b v (hilbertJetEquiv b (s.state i).val)
  let K (x : Ideal) := idealExchangeInputKinetic M x
  let T (z : C → Ideal) := ∑ c, K (z c)
  have hQ₀ (z : C → Ideal) : 0 ≤ Q z := Finset.prod_nonneg (fun _ _ ↦ (displacedThermalWeight_pos M β u _).le)
  have hQ : HasSum Q 1 := hasSum_exchangeFillingFiniteProductWeight (fun _ : C ↦ displacedThermalWeight M β u)
    (fun _ _ ↦ (displacedThermalWeight_pos M β u _).le) (fun _ ↦ displacedThermalWeight_hasSum M hβ hu)
  have hP : HasSum (fun i ↦ s.weight i * P i) (rescaledKineticCoefficient * s.energy) :=
    (s.energy_summable.hasSum.mul_left rescaledKineticCoefficient).congr_fun (fun i ↦ by unfold P; ring)
  have hK : Summable (fun x ↦ displacedThermalWeight M β u x * K x) := (idealExchangeInputFreeEnergy_eq M hβ hu).1
  have hT : HasSum (fun z ↦ Q z * T z) (Fintype.card C * ∑' x, displacedThermalWeight M β u x * K x) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      hasSum_exchangeFillingFiniteProductWeight_mul_sum (fun _ : C ↦ displacedThermalWeight M β u)
        (fun _ _ ↦ (displacedThermalWeight_pos M β u _).le) (fun _ ↦ displacedThermalWeight_hasSum M hβ hu)
        (fun _ ↦ K) (fun _ ↦ idealExchangeInputKinetic_nonneg M) (fun _ ↦ ∑' x, displacedThermalWeight M β u x * K x) (fun _ ↦ hK.hasSum)
  have hPhysical := exchange_hasSum_prod_weight (fun i ↦ mul_nonneg (s.weight_nonneg i)
    (mul_nonneg rescaledKineticCoefficient_pos.le (quadraticEnergy_nonneg _ _ _))) hQ₀ hP hQ
  have hAuxiliary := exchange_hasSum_prod_weight s.weight_nonneg (fun z ↦ mul_nonneg (hQ₀ z)
    (Finset.sum_nonneg (fun c _ ↦ idealExchangeInputKinetic_nonneg M (z c)))) s.weight_sum hT
  rw [mul_one] at hPhysical
  rw [one_mul] at hAuxiliary
  refine (hPhysical.add hAuxiliary).congr_fun ?_
  intro j
  change s.weight j.1 * Q j.2 * (P j.1 + T j.2) = s.weight j.1 * P j.1 * Q j.2 + s.weight j.1 * (Q j.2 * T j.2)
  ring

set_option maxHeartbeats 1500000 in
/-- Pure energy inequalities can be integrated over the exact native input
weights. All arm energies are summable as soon as the positive pure cost is. -/
theorem manyChartIdealInput_weightedEnergyBudget {β u : ℝ} (hβ : 0 < β) (hu : 0 < u)
    (E : S → Label → ℝ) (saved cost : Label → ℝ)
    (hE₀ : ∀ t j, 0 ≤ E t j) (hSaved₀ : ∀ j, 0 ≤ saved j)
    (hCost : Summable (fun j ↦ manyChartIdealInputWeight s M β u j * cost j))
    (hPure : ∀ j, (∑ t, E t j) + saved j ≤ manyChartIdealInputRescaledEnergy s M j + cost j) :
    (∀ t, Summable (fun j ↦ manyChartIdealInputWeight s M β u j * E t j)) ∧
      Summable (fun j ↦ manyChartIdealInputWeight s M β u j * saved j) ∧
      (∑ t, ∑' j, manyChartIdealInputWeight s M β u j * E t j) + (∑' j, manyChartIdealInputWeight s M β u j * saved j) ≤
        rescaledKineticCoefficient * s.energy + Fintype.card C *
        (∑' x, displacedThermalWeight M β u x * idealExchangeInputKinetic M x) +
        ∑' j, manyChartIdealInputWeight s M β u j * cost j := by
  let p := manyChartIdealInputWeight (C := C) s M β u
  have hp (j : Label) : 0 ≤ p j := manyChartIdealInputWeight_nonneg s M β u j
  have hIn := (hasSum_manyChartIdealInputRescaledEnergy (C := C) s M hβ hu).add hCost.hasSum
  have hAll : Summable (fun j ↦ p j * ((∑ t, E t j) + saved j)) := hIn.summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (hp j) (add_nonneg (Finset.sum_nonneg (fun t _ ↦ hE₀ t j)) (hSaved₀ j)))
    (fun j ↦ (mul_le_mul_of_nonneg_left (hPure j) (hp j)).trans_eq (mul_add _ _ _))
  have hArms (t : S) : Summable (fun j ↦ p j * E t j) := hAll.of_nonneg_of_le (fun j ↦ mul_nonneg (hp j) (hE₀ t j))
    (fun j ↦ mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun t ↦ E t j) (fun t _ ↦ hE₀ t j)
      (Finset.mem_univ t)).trans (le_add_of_nonneg_right (hSaved₀ j))) (hp j))
  have hSaved : Summable (fun j ↦ p j * saved j) := hAll.of_nonneg_of_le (fun j ↦ mul_nonneg (hp j) (hSaved₀ j))
    (fun j ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Finset.sum_nonneg (fun t _ ↦ hE₀ t j))) (hp j))
  have hL := (hasSum_sum (fun t (_ : t ∈ Finset.univ) ↦ (hArms t).hasSum)).add hSaved.hasSum
  have hL' : HasSum (fun j ↦ p j * ((∑ t, E t j) + saved j))
      ((∑ t, ∑' j, p j * E t j) + (∑' j, p j * saved j)) := hL.congr_fun (fun j ↦ by rw [mul_add, Finset.mul_sum])
  refine ⟨hArms, hSaved, ?_⟩
  rw [← hL'.tsum_eq, ← hIn.tsum_eq]
  exact hAll.tsum_le_tsum (fun j ↦ (mul_le_mul_of_nonneg_left (hPure j) (hp j)).trans_eq (mul_add _ _ _)) hIn.summable

end
end BoseEinstein
