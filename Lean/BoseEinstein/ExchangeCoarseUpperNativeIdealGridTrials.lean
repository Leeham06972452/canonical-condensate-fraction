import BoseEinstein.ExchangeCoarseUpperNativeIdealGridSupport
import BoseEinstein.ExchangeFillingManyChartAuxiliaryDiagonal

/-! Actual simultaneous upper coarse-cell comparison Fock trials. -/
namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily GoodSiteRouting
open scoped Classical ENNReal BigOperators

noncomputable section

set_option maxHeartbeats 3500000 in
/-- The actual upper exchange yields normalized comparison Fock marginals.
The original physical grid count is preserved exactly and every comparison
plateau pair energy vanishes. The only analytic premises are finiteness of
the true output kinetic diagonals and the total weighted kinetic moment. -/
theorem exists_exchangeUpperCoarseNativeChartFamily_idealGridTrials
    {b : Box} {a : SideLength} (s : SectorSpectralTrial b (.hardSphere a)) (hb : 0 < b.particles)
    (M : SideLength) {p n : ℕ} [NeZero p] (hn : 0 < n)
    {κ : ℝ} (hK : 0 < κ) (hL : 5 * κ ≤ b.side.val) (hM : 5 * κ ≤ M.val)
    (hWidth : torusMeshWidth b.side p ≤ 2 * κ) (cells : Finset (Child p))
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox b.side i κ) (exchangeCoarseAuxiliaryBox b.side j κ))
    (r : ℝ) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (ha : u ≤ a.val) (hκ : u ≤ κ) (w : BoundedRepulsion) :
    let C := {c // c ∈ cells}
    letI : MeasurableSpace C := ⊤
    letI : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
    let F := exchangeUpperCoarseNativeChartFamily b.side M cells hK hL hM hSep
    let S := exchangeCoarseMeshRefinement hn cells
    let d := torusMeshWidth b.side p
    let l := torusMeshWidth b.side (p * n)
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    let vAux := hardSphereAuxiliaryComparison hu
    let I := ManyChartIdealInputLabel s C
    let N (j : I) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let P := manyChartIdealInputWeight (C := C) s M β u
    let W := manyChartIdealUpperOutput F κ r s w hb
    let Z := Σ j : I, ExchangeOccupations (Option (C × Bool)) (Fintype.card (Fin (N j)))
    let Dg (c : C) (z : Z) := auxiliaryArmKineticDiagonal c false z.2.val (W z.1 z.2).val
    (∀ c z, Summable (Dg c z)) →
    (∀ c, Summable (fun z : Z ↦ P z.1 * ∑' k, Dg c z k)) →
    ∃ out : C → FockSpectralTrial M (.bounded vAux),
      (∀ c, (out c).localGridMultipleCountMean base l (localSubdivisionFinset n) =
        ∑' j, P j * occupationAuxiliaryGridExpectation (W j) c base l (localSubdivisionFinset n)) ∧
      (∀ c, (out c).localGridPairEnergyMean base l (localSubdivisionFinset n) = 0) ∧
      (∀ c, Summable (out c).weightedSectorEnergy) ∧
      (∑ i ∈ S, ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂s.exchangePositionMeasure) =
        ∑ c : C, (out c).localGridMultipleCountMean base l (localSubdivisionFinset n) := by
  intro C F S d l base vAux I N P W Z Dg hDiagonal hMoment
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  let μ := outputSpeciesVolume b.side M (C := C)
  have hP₀ : ∀ j, 0 ≤ P j := manyChartIdealInputWeight_nonneg s M β u
  have hP : HasSum P 1 := manyChartIdealInputWeight_hasSum s M hβ hu
  have hNorm : ∀ j, ‖W j‖ = 1 := norm_manyChartIdealUpperOutput F κ r s w hb
  have hN : Summable (fun j ↦ P j * (N j : ℝ)) :=
    (summable_manyChartIdealInput_totalNumber (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = manyChartIdealInputTotalNumber (b := b) j.2 from manyChartIdealInputLastLabel_add_one hb j.2])
  have hN₂ : Summable (fun j ↦ P j * (N j : ℝ) ^ 2) :=
    (summable_manyChartIdealInput_totalNumber_sq (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = manyChartIdealInputTotalNumber (b := b) j.2 from manyChartIdealInputLastLabel_add_one hb j.2])
  have hTrials (c : C) : ∃ out : FockSpectralTrial M (.bounded vAux),
      out.localGridMultipleCountMean base l (localSubdivisionFinset n) =
        ∑' j, P j * occupationAuxiliaryGridExpectation (W j) c base l (localSubdivisionFinset n) ∧
      out.localGridPairEnergyMean base l (localSubdivisionFinset n) = 0 ∧ Summable out.weightedSectorEnergy := by
    let live : Option (C × Bool) := some (c, false)
    let Zₙ (i : ℕ) := ExchangeMixedArmFiber N live i
    let A (i : ℕ) := finiteMeasureL2HilbertBasis (volume : Measure (Configuration ⟨i, M⟩))
    let J (i : ℕ) (z : Zₙ i) := finiteMeasureL2BasisIndex (exchangeSectorSpectatorMeasure μ z.val.2.val live)
    let B (i : ℕ) (z : Zₙ i) : HilbertBasis (J i z) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure μ z.val.2.val live)) :=
      auxiliaryArmSpectatorBasis c false z.val.2.val
    refine exists_auxiliaryMixedGridTrial_of_kineticDiagonals c N P hP₀ hP hN hN₂ W hNorm vAux base l
      (localSubdivisionFinset n) A B ?_ (hMoment c) ?_
    · intro i z
      rcases z with ⟨z, rfl⟩
      exact hDiagonal c z
    · intro i z
      rcases z with ⟨z, rfl⟩
      exact ae_exchangeUpperCoarseNativeChartFamily_idealGrid_support s hb M hn hK hL hM hWidth cells hSep
        r hu ha hκ w c z.1 z.2
  choose out hCount hPair hEnergy using hTrials
  refine ⟨out, hCount, hPair, hEnergy, ?_⟩
  exact exchangeUpperCoarseNativeChartFamily_idealGibbsGridReadout s hb M hn hK hL hM hWidth cells hSep
    r hβ hu w (.bounded vAux) out hCount

end
end BoseEinstein
