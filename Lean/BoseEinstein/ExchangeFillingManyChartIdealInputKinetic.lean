import BoseEinstein.ExchangeFillingManyChartIdealGibbsInput
import BoseEinstein.ScatteringTrialWeylMoments

/-! Exact finite kinetic moment of the physical canonical and massive ideal product. -/
namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators

open private exchange_hasSum_prod_weight from BoseEinstein.LocalExchangeEntropy

noncomputable section

local notation "Ideal" => ℕ × ExcitedOccupation

/-- The form kinetic of an actual ideal Gibbs eigenwave is its excited occupation energy. -/
theorem manyChartIdealInputForm_kinetic (M : SideLength) (w : BoundedRepulsion) (x : Ideal) :
    (∑ q : Direction ⟨idealExchangeInputNumber x, M⟩,
      ‖(hilbertJetEquiv ⟨idealExchangeInputNumber x, M⟩ (manyChartIdealInputForm M w x).val).2 q‖ ^ 2) =
      excitedOccupationKineticEnergy M x.2 := by
  let b : Box := ⟨idealExchangeInputNumber x, M⟩
  let a : Occupation b.particles := (grandOccupationZeroModeEquiv.symm x).2
  have hDiag := formEmbedding_kinetic_hasSum b (.bounded w) (manyChartIdealInputForm M w x)
  rw [manyChartIdealInputForm_wave] at hDiag
  have hAt : HasSum (fun i : Occupation b.particles ↦ occupationKineticEnergy M i *
      ‖(occupationBasis b).repr ((occupationBasis b) a) i‖ ^ 2) (occupationKineticEnergy M a) := by
    refine (hasSum_ite_eq a (occupationKineticEnergy M a)).congr_fun ?_
    intro i
    rw [HilbertBasis.repr_self]
    by_cases h : i = a
    · subst i
      simp
    · simp [h]
  exact (hDiag.unique hAt).trans (occupationKineticEnergy_zeroModeEquiv M x)

set_option maxHeartbeats 1300000 in
/-- All charts and the physical factor have the sum of their original kinetic
means in the genuine independent Gibbs input. -/
theorem hasSum_manyChartIdealInput_kinetic {C : Type*} [Fintype C] {b : Box} {v : Interaction}
    (s : SectorSpectralTrial b v) (M : SideLength) (w : BoundedRepulsion)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    HasSum (fun j : ManyChartIdealInputLabel s C ↦ manyChartIdealInputWeight s M β u j *
      ∑ t : Option C, ∑ q : Direction (inputSpeciesBox b.side M (manyChartIdealInputNumberBySpecies (b := b) j.2) t),
        ‖(manyChartIdealInputJet s M w j t).2 q‖ ^ 2)
      ((∑' i : s.Index, s.weight i * ∑ q : Direction b, ‖(hilbertJetEquiv b (s.state i).val).2 q‖ ^ 2) +
        (Fintype.card C : ℝ) * ∑' j : Ideal, displacedThermalWeight M β u j * excitedOccupationKineticEnergy M j.2) := by
  let K (i : s.Index) := ∑ q : Direction b, ‖(hilbertJetEquiv b (s.state i).val).2 q‖ ^ 2
  let A (j : Ideal) := excitedOccupationKineticEnergy M j.2
  let Q (j : C → Ideal) := ∏ c, displacedThermalWeight M β u (j c)
  let QK (j : C → Ideal) := ∑ c, A (j c)
  have hK₀ (i : s.Index) : 0 ≤ K i := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hKS : Summable (fun i ↦ s.weight i * K i) := s.energy_summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (s.weight_nonneg i) (hK₀ i)) (fun i ↦
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (integral_nonneg (fun X ↦
        mul_nonneg (v.pairEnergy_nonneg b X) (sq_nonneg _)))) (s.weight_nonneg i))
  have hw₀ (j : Ideal) : 0 ≤ displacedThermalWeight M β u j := (displacedThermalWeight_pos M β u j).le
  have hA (j : Ideal) : 0 ≤ A j := excitedOccupationKineticEnergy_nonneg M j.2
  have hQS : HasSum Q 1 := hasSum_exchangeFillingFiniteProductWeight
    (fun _ : C ↦ displacedThermalWeight M β u) (fun _ ↦ hw₀) (fun _ ↦ displacedThermalWeight_hasSum M hβ hu)
  have hQKS : HasSum (fun j ↦ Q j * QK j) ((Fintype.card C : ℝ) * ∑' j : Ideal, displacedThermalWeight M β u j * A j) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      hasSum_exchangeFillingFiniteProductWeight_mul_sum (fun _ : C ↦ displacedThermalWeight M β u)
        (fun _ ↦ hw₀) (fun _ ↦ displacedThermalWeight_hasSum M hβ hu) (fun _ ↦ A) (fun _ ↦ hA)
        (fun _ ↦ ∑' j : Ideal, displacedThermalWeight M β u j * A j)
        (fun _ ↦ (summable_displacedThermalWeight_kinetic M hβ hu).hasSum)
  have hQ₀ (j : C → Ideal) : 0 ≤ Q j := Finset.prod_nonneg (fun c _ ↦ hw₀ (j c))
  have hQK₀ (j : C → Ideal) : 0 ≤ QK j := Finset.sum_nonneg (fun c _ ↦ hA (j c))
  have hPhysical := exchange_hasSum_prod_weight (fun i ↦ mul_nonneg (s.weight_nonneg i) (hK₀ i)) hQ₀ hKS.hasSum hQS
  have hAuxiliary := exchange_hasSum_prod_weight s.weight_nonneg (fun j ↦ mul_nonneg (hQ₀ j) (hQK₀ j)) s.weight_sum hQKS
  rw [mul_one] at hPhysical
  rw [one_mul] at hAuxiliary
  refine (hPhysical.add hAuxiliary).congr_fun ?_
  intro j
  rw [Fintype.sum_option]
  have hGrid : (∑ c : C, ∑ q : Direction (inputSpeciesBox b.side M (manyChartIdealInputNumberBySpecies (b := b) j.2) (some c)),
      ‖(manyChartIdealInputJet s M w j (some c)).2 q‖ ^ 2) = QK j.2 :=
    Finset.sum_congr rfl (fun c _ ↦ manyChartIdealInputForm_kinetic M w (j.2 c))
  rw [hGrid]
  change s.weight j.1 * Q j.2 * (K j.1 + QK j.2) = s.weight j.1 * K j.1 * Q j.2 + s.weight j.1 * (Q j.2 * QK j.2)
  ring

end
end BoseEinstein
