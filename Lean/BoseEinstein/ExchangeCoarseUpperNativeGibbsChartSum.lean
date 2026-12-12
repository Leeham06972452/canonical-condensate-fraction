import BoseEinstein.ExchangeFillingManyChartGridMixture

/-! The physical Gibbs plateau count equals the actual sum of native auxiliary marginals. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators

noncomputable section

set_option maxHeartbeats 2400000 in
/-- The original physical multiple-count expectation is the sum of all
actual live-chart expectations after simultaneous Gibbs exchange. -/
theorem exchangeUpperCoarseNativeChartFamily_gibbsGridChartSum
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
    let d := torusMeshWidth L p
    let l := torusMeshWidth L (p * n)
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    ∀ (q : Option C → ℕ) (E : (Σ s, Fin (q s)) ≃ Fin (m + 1))
      (u : ∀ s, Jet (inputSpeciesBox L M q s)) (_hu : ∀ s, IsBosonic (inputSpeciesBox L M q s) (u s).1),
      let ψ := (symmetricProductJetAt L M q E u).1
      let U := symmetricProductInputRepresentative L M q E u
      let Y := F.upperOccupations κ r ψ U (measurable_symmetricProductInputRepresentative L M q E u)
        (symmetricProductInputRepresentative_ae L M q E u) (symmetricProductInputRepresentative_symmetric L M q E u)
      (∑ c : C, occupationAuxiliaryGridExpectation Y c base l (localSubdivisionFinset n)) =
      (∫ x, (∑ i ∈ S, (localMultipleCount (torusMeshCell L i) x : ℝ)) * ‖(u none).1 x‖ ^ 2) *
        ∏ c : C, ‖(u (some c)).1‖ ^ 2 := by
  intro C F S d l base q E u hu ψ U Y
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  let W := outputSpeciesVolume L M (C := C)
  let K := ExchangeOccupations (Option (C × Bool)) (Fintype.card (Fin (m + 1)))
  let : Fintype K := Fintype.ofFinite _
  let G (c : C) (k : K) (x : ExchangeSectorPositions (outputTorus L M) k.val) : ℝ :=
    exchangeGridMultipleCountTest ⟨k.val (some (c, false)), M⟩ base l (localSubdivisionFinset n) (x (some (c, false)))
  have hInt (k : K) (c : C) : Integrable (fun x ↦ G c k x * ‖(Y k).val x‖ ^ 2) (exchangeSectorMeasure W k.val) := by
    obtain ⟨hM, h₀, hB, _⟩ := exchangeGridMultipleCountTest_properties ⟨k.val (some (c, false)), M⟩
      base l (localSubdivisionFinset n)
    exact integrable_weighted_norm_sq (G c k) (hM.comp (measurable_pi_apply _)) (fun _ ↦ h₀ _) (fun _ ↦ hB _) (Y k).val
  trans ∑ k : K, ∫ x, (∑ c : C, G c k x) * ‖(Y k).val x‖ ^ 2 ∂exchangeSectorMeasure W k.val
  · unfold occupationAuxiliaryGridExpectation
    change (∑ c : C, ∑ k : K, ∫ x, G c k x * ‖(Y k).val x‖ ^ 2 ∂exchangeSectorMeasure W k.val) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← integral_finsetSum _ (fun c _ ↦ hInt k c)]
    exact integral_congr_ae (Eventually.of_forall (fun x ↦ (Finset.sum_mul _ _ _).symm))
  · have h := exchangeUpperCoarseNativeChartFamily_gibbsGridMultipleCount L M hn hK hL hM hWidth cells hSep r q E u hu
    simpa only [exchangeCoarseUpperNativeGridSum L M hn cells, G] using h

end
end BoseEinstein
