import BoseEinstein.ExchangeCoarseUpperNativePlateauReadout
import BoseEinstein.ExchangeFillingManyChartSymmetricInputGridCount

/-! The actual exchanged many-chart Gibbs sectors preserve the exact original physical grid count. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators

noncomputable section

set_option maxHeartbeats 2300000 in
/-- Every true symmetrized physical-by-auxiliary canonical product preserves the
full refined physical multiple count in its actual outgoing live occupation blocks. -/
theorem exchangeUpperCoarseNativeChartFamily_gibbsGridMultipleCount
    (L M : SideLength) {p n m : ℕ} [NeZero p] (hn : 0 < n)
    {κ : ℝ} (hK : 0 < κ) (hL : 5 * κ ≤ L.val) (hM : 5 * κ ≤ M.val)
    (hWidth : torusMeshWidth L p ≤ 2 * κ) (cells : Finset (Child p))
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox L i κ) (exchangeCoarseAuxiliaryBox L j κ)) (r : ℝ) :
    let C := {c // c ∈ cells}
    letI : MeasurableSpace C := ⊤
    letI : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
    let F := exchangeUpperCoarseNativeChartFamily L M cells hK hL hM hSep
    let S := exchangeCoarseMeshRefinement hn cells
    let parent (i : {i // i ∈ S}) : C := ⟨shiftedMeshParent hn i.val, (Finset.mem_filter.mp i.property).2⟩
    let d := torusMeshWidth L p
    let l := torusMeshWidth L (p * n)
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    let W := outputSpeciesVolume L M (C := C)
    let K := ExchangeOccupations (Option (C × Bool)) (Fintype.card (Fin (m + 1)))
    letI : Fintype K := Fintype.ofFinite _
    ∀ (q : Option C → ℕ) (E : (Σ s, Fin (q s)) ≃ Fin (m + 1))
      (u : ∀ s, Jet (inputSpeciesBox L M q s)) (_hu : ∀ s, IsBosonic (inputSpeciesBox L M q s) (u s).1),
      let ψ := (symmetricProductJetAt L M q E u).1
      let U := symmetricProductInputRepresentative L M q E u
      let Y := F.upperOccupations κ r ψ U (measurable_symmetricProductInputRepresentative L M q E u)
        (symmetricProductInputRepresentative_ae L M q E u) (symmetricProductInputRepresentative_symmetric L M q E u)
      (∑ k : K, ∫ x,
        (∑ i : {i // i ∈ S}, (localMultipleCount
          (localTorusPositionLift M ⁻¹' localHalfOpenCube
            (localGridOrigin base l (localSubdivisionIndex n (shiftedMeshChild hn i.val))) l)
          (x (some (parent i, false))) : ℝ)) * ‖(Y k).val x‖ ^ 2 ∂exchangeSectorMeasure W k.val) =
      (∫ x, (∑ i ∈ S, (localMultipleCount (torusMeshCell L i) x : ℝ)) * ‖(u none).1 x‖ ^ 2) *
        ∏ c : C, ‖(u (some c)).1‖ ^ 2 := by
  intro C F S parent d l base W K q E u hu ψ U Y
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  exact (exchangeUpperCoarseNativeChartFamily_integral_occupations_gridMultipleCount L M hn hK hL hM hWidth
    cells hSep r ψ U (measurable_symmetricProductInputRepresentative L M q E u)
    (symmetricProductInputRepresentative_ae L M q E u) (symmetricProductInputRepresentative_symmetric L M q E u)).trans
    (integral_symmetricProductInput_physicalGridCount L M q E u hu S)

end
end BoseEinstein
