import BoseEinstein.ExchangeFillingManyChartIdealGibbsOutput
import BoseEinstein.ExchangeCoarseUpperNativeGibbsChartSum

/-! Exact weighted plateau identity for the complete native upper Gibbs exchange. -/
namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily GoodSiteRouting
open scoped Classical ENNReal BigOperators

open private exchange_hasSum_prod_weight from BoseEinstein.LocalExchangeEntropy

noncomputable section

local notation "Ideal" => ℕ × ExcitedOccupation

set_option maxHeartbeats 2700000 in
/-- Once the actual Fock columns are read on their centered grids, the
simultaneous canonical-ideal marginal has exactly the prescribed physical count. -/
theorem exchangeUpperCoarseNativeChartFamily_idealGibbsGridReadout
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v) (hb : 0 < b.particles)
    (M : SideLength) {p n : ℕ} [NeZero p] (hn : 0 < n)
    {κ : ℝ} (hK : 0 < κ) (hL : 5 * κ ≤ b.side.val) (hM : 5 * κ ≤ M.val)
    (hWidth : torusMeshWidth b.side p ≤ 2 * κ) (cells : Finset (Child p))
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox b.side i κ) (exchangeCoarseAuxiliaryBox b.side j κ))
    (r : ℝ) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (w : BoundedRepulsion) :
    let C := {c // c ∈ cells}
    letI : MeasurableSpace C := ⊤
    letI : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
    let F := exchangeUpperCoarseNativeChartFamily b.side M cells hK hL hM hSep
    let S := exchangeCoarseMeshRefinement hn cells
    let d := torusMeshWidth b.side p
    let l := torusMeshWidth b.side (p * n)
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    ∀ (vAux : Interaction) (auxiliary : C → FockSpectralTrial M vAux),
      (∀ c, (auxiliary c).localGridMultipleCountMean base l (localSubdivisionFinset n) =
        ∑' j : ManyChartIdealInputLabel s C, manyChartIdealInputWeight s M β u j *
          occupationAuxiliaryGridExpectation (manyChartIdealUpperOutput F κ r s w hb j) c base l (localSubdivisionFinset n)) →
      (∑ i ∈ S, ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂s.exchangePositionMeasure) =
        ∑ c : C, (auxiliary c).localGridMultipleCountMean base l (localSubdivisionFinset n) := by
  intro C F S d l base vAux auxiliary hOutput
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  let N (j : ManyChartIdealInputLabel s C) := manyChartIdealInputLastLabel (b := b) j.2 + 1
  let W := manyChartIdealUpperOutput F κ r s w hb
  let P (X : Configuration b) : ℝ := ∑ i ∈ S, (localMultipleCount (torusMeshCell b.side i) X : ℝ)
  let A (i : s.Index) := ∫ X, P X * ‖(formEmbedding b v (s.state i)).val X‖ ^ 2
  have hTotal : Summable (fun j : ManyChartIdealInputLabel s C ↦ manyChartIdealInputWeight s M β u j * (N j : ℝ)) :=
    (summable_manyChartIdealInput_totalNumber (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = manyChartIdealInputTotalNumber (b := b) j.2 from manyChartIdealInputLastLabel_add_one hb j.2])
  have hPure (j : ManyChartIdealInputLabel s C) :
      (∑ c : C, occupationAuxiliaryGridExpectation (W j) c base l (localSubdivisionFinset n)) = A j.1 := by
    have h := exchangeUpperCoarseNativeChartFamily_gibbsGridChartSum b.side M hn hK hL hM hWidth cells hSep r
      (manyChartIdealInputNumberBySpecies (b := b) j.2) (manyChartIdealInputLabels hb j.2)
      (manyChartIdealInputJet s M w j) (manyChartIdealInputJet_isBosonic s M w j)
    simp only [norm_manyChartIdealInputJet_wave, one_pow, Finset.prod_const_one, mul_one] at h
    exact h
  have hColumns := sum_auxiliaryGridCount_eq_input_readout N (manyChartIdealInputWeight s M β u)
    (manyChartIdealInputWeight_nonneg s M β u) hTotal W
    (norm_manyChartIdealUpperOutput F κ r s w hb) vAux auxiliary base l (localSubdivisionFinset n) (fun j ↦ A j.1)
    hOutput hPure
  have hTest (i : Child (p * n)) : Measurable (fun X : Configuration b ↦ (localMultipleCount (torusMeshCell b.side i) X : ℝ)) :=
    measurable_localMultipleCount_real (measurableSet_torusMeshCell b.side i)
  have hTestB (i : Child (p * n)) (X : Configuration b) : (localMultipleCount (torusMeshCell b.side i) X : ℝ) ≤ b.particles := by
    exact_mod_cast (localMultipleCount_le_labels (torusMeshCell b.side i) X).trans_eq (Fintype.card_fin b.particles)
  have hMeas : Measurable P := Finset.measurable_fun_sum _ (fun i _ ↦ hTest i)
  have hP₀ (X : Configuration b) : 0 ≤ P X := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  have hP₁ (X : Configuration b) : P X ≤ (S.card : ℝ) * b.particles := by
    calc
      _ ≤ ∑ _ ∈ S, (b.particles : ℝ) := Finset.sum_le_sum (fun i _ ↦ hTestB i X)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hA (i : s.Index) : 0 ≤ A i ∧ A i ≤ (S.card : ℝ) * b.particles := by
    let ψ := (formEmbedding b v (s.state i)).val
    have hI := integrable_weighted_norm_sq P hMeas hP₀ hP₁ ψ
    have hC := integrable_weighted_norm_sq (fun _ ↦ (S.card : ℝ) * (b.particles : ℝ))
      measurable_const (fun _ ↦ by positivity) (fun _ ↦ le_rfl) ψ
    have h := integral_mono hI hC (fun X ↦ mul_le_mul_of_nonneg_right (hP₁ X) (sq_nonneg _))
    have hUnit : ‖ψ‖ = 1 := s.orthonormal_state.norm_eq_one i
    rw [integral_const_mul, integral_lp_norm_sq, hUnit, one_pow, mul_one] at h
    exact ⟨integral_nonneg (fun X ↦ mul_nonneg (hP₀ X) (sq_nonneg _)), h⟩
  have hSummable : Summable (fun i ↦ s.weight i * A i) := (s.weight_sum.summable.mul_right _).of_nonneg_of_le
    (fun i ↦ mul_nonneg (s.weight_nonneg i) (hA i).1) (fun i ↦ mul_le_mul_of_nonneg_left (hA i).2 (s.weight_nonneg i))
  let auxWeight (z : C → Ideal) := ∏ c, displacedThermalWeight M β u (z c)
  have hAux : HasSum auxWeight 1 := hasSum_exchangeFillingFiniteProductWeight (I := fun _ : C ↦ Ideal)
    (fun _ ↦ displacedThermalWeight M β u) (fun _ x ↦ (displacedThermalWeight_pos M β u x).le)
    (fun _ ↦ displacedThermalWeight_hasSum M hβ hu)
  have hIntegrable (i : Child (p * n)) : Integrable (fun X ↦ (localMultipleCount (torusMeshCell b.side i) X : ℝ))
      s.exchangePositionMeasure := Integrable.of_bound (hTest i).aestronglyMeasurable _
    (Eventually.of_forall fun X ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hTestB i X)
  have hPos := s.integral_exchangePositionMeasure hMeas (fun X ↦ (Real.norm_of_nonneg (hP₀ X)).trans_le (hP₁ X))
  rw [← integral_finsetSum _ (fun i _ ↦ hIntegrable i)]
  refine hPos.trans ?_
  have hProd := exchange_hasSum_prod_weight (fun i ↦ mul_nonneg (s.weight_nonneg i) (hA i).1)
    (fun z ↦ show 0 ≤ auxWeight z from Finset.prod_nonneg (fun _ _ ↦ (displacedThermalWeight_pos M β u _).le)) hSummable.hasSum hAux
  rw [mul_one] at hProd
  have hProduct : (∑' j : ManyChartIdealInputLabel s C, manyChartIdealInputWeight s M β u j * A j.1) = ∑' i, s.weight i * A i :=
    (hProd.congr_fun (fun j ↦ by change s.weight j.1 * auxWeight j.2 * A j.1 = _; ring)).tsum_eq
  exact hProduct.symm.trans hColumns.symm

end
end BoseEinstein
