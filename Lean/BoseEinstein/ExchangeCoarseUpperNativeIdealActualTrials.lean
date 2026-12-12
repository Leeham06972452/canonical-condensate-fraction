import BoseEinstein.ExchangeCoarseUpperNativeIdealMeasuredTrials
import BoseEinstein.ExchangeFillingManyChartIdealAuxiliaryKinetic

/-! Actual coarse-cell marginals using the proved native kinetic diagonals. -/
namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily GoodSiteRouting
open scoped Classical ENNReal BigOperators

noncomputable section

set_option maxHeartbeats 2500000 in
/-- The native upper exchange supplies true auxiliary comparison marginals
with exact plateau counts, zero local comparison energy, finite full form
energy, and all exact physical rank-one traces. -/
theorem exists_exchangeUpperCoarseNativeChartFamily_idealActualTrials
    {b : Box} {a : SideLength} (s : SectorSpectralTrial b (.hardSphere a)) (hb : 0 < b.particles)
    (M : SideLength) {p n : ℕ} [NeZero p] (hn : 0 < n)
    {κ : ℝ} (hK : 0 < κ) (hL : 5 * κ ≤ b.side.val) (hM : 5 * κ ≤ M.val)
    (hWidth : torusMeshWidth b.side p ≤ 2 * κ) (cells : Finset (Child p))
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox b.side i κ) (exchangeCoarseAuxiliaryBox b.side j κ))
    {r : ℝ} (hr : 0 < r) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ κ / 16)
    {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (ha : u ≤ a.val) (hκ : u ≤ κ) (w : BoundedRepulsion) :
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
    let η (s : Option (C × Bool)) := (volume : Measure (Torus (outputSpeciesSide b.side M s)))
    ∃ out : C → FockSpectralTrial M (.bounded vAux),
      (∀ c, (out c).localGridMultipleCountMean base l (localSubdivisionFinset n) =
        ∑' j, P j * occupationAuxiliaryGridExpectation (W j) c base l (localSubdivisionFinset n)) ∧
      (∀ c, (out c).localGridPairEnergyMean base l (localSubdivisionFinset n) = 0) ∧
      (∀ c, Summable (out c).weightedSectorEnergy) ∧
      (∀ c n (u : ConfigurationL2 ⟨n, M⟩), ((out c).exchangeFillingExpectation (exchangeFillingFockSectorProbe n u)).re =
        ∑' j, P j * ∑' k, exchangeFillingGradedArmProbe η (some (c, false))
          (auxiliaryPhysicalOccupationWave (N j) (W j)) n u k) ∧
      (∑ i ∈ S, ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂s.exchangePositionMeasure) =
        ∑ c : C, (out c).localGridMultipleCountMean base l (localSubdivisionFinset n) := by
  intro C F S d l base vAux I N P W η
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  have hCanonical : F.IsCanonicalUpper κ :=
    exchangeUpperCoarseNativeChartFamily_isCanonicalUpper b.side M cells hK hL hM hSep
  obtain ⟨D, _, hKinetic⟩ := F.exists_manyChartIdealUpper_auxiliaryKinetic hK hr hCanonical hrL hrM hSmall s w hb
  exact exists_exchangeUpperCoarseNativeChartFamily_idealMeasuredTrials s hb M hn hK hL hM hWidth cells hSep
    r hβ hu ha hκ w D 2 (fun c z ↦ (hKinetic z.1 c false).1 z.2) (fun c j ↦ (hKinetic j c false).2)

end
end BoseEinstein
