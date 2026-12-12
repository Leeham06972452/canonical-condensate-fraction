import BoseEinstein.ExchangeCoarseUpperNativeIdealGridReadout
import BoseEinstein.ExchangeCoarseComparisonPlateauSupport
import BoseEinstein.ExchangeFillingManyChartOccupationComparison

/-! Exact comparison-core exclusion for the actual coarse upper Gibbs occupation. -/
namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily GoodSiteRouting
open scoped Classical ENNReal BigOperators

open private torusMeshWidth_pos from BoseEinstein.TorusUniformMesh

noncomputable section

set_option maxHeartbeats 2000000 in
/-- Every genuine live output block of a normalized hard-sphere Gibbs input
excludes auxiliary comparison-core pairs on each refined coarse cell. -/
theorem ae_exchangeUpperCoarseNativeChartFamily_idealGrid_support
    {b : Box} {a : SideLength} (s : SectorSpectralTrial b (.hardSphere a)) (hb : 0 < b.particles)
    (M : SideLength) {p n : ℕ} [NeZero p] (hn : 0 < n)
    {κ : ℝ} (hK : 0 < κ) (hL : 5 * κ ≤ b.side.val) (hM : 5 * κ ≤ M.val)
    (hWidth : torusMeshWidth b.side p ≤ 2 * κ) (cells : Finset (Child p))
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox b.side i κ) (exchangeCoarseAuxiliaryBox b.side j κ))
    (r : ℝ) {u : ℝ} (hu : 0 < u) (ha : u ≤ a.val) (hκ : u ≤ κ) (w : BoundedRepulsion) :
    let C := {c // c ∈ cells}
    letI : MeasurableSpace C := ⊤
    letI : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
    let F := exchangeUpperCoarseNativeChartFamily b.side M cells hK hL hM hSep
    let μ := outputSpeciesVolume b.side M (C := C)
    let d := torusMeshWidth b.side p
    let l := torusMeshWidth b.side (p * n)
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    ∀ (c : C) (j : ManyChartIdealInputLabel s C),
      let k₀ := manyChartIdealInputLastLabel (b := b) j.2 + 1
      let W := manyChartIdealUpperOutput F κ r s w hb j
      let live : Option (C × Bool) := some (c, false)
      ∀ k : ExchangeOccupations (Option (C × Bool)) (Fintype.card (Fin k₀)),
        ∀ᵐ x ∂exchangeSectorMeasure μ k.val, (W k).val x = 0 ∨
          ∀ i j : Fin (k.val live), i ≠ j →
            x live ∈ localTorusGridPairSupport ⟨k.val live, M⟩ base l (localSubdivisionFinset n) i j →
            (hardSphereAuxiliaryComparison hu).range < torusDistance M (x live i) (x live j) := by
  intro C F μ d l base c j k₀ W live k
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hl : 0 < l := torusMeshWidth_pos b.side (Nat.mul_pos hp hn)
  have hd : l * (n : ℝ) = d := by
    dsimp only [l, d]
    rw [torusMeshWidth, torusMeshWidth, Nat.cast_mul, div_mul_eq_mul_div]
    field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hp), Nat.cast_ne_zero.mpr (ne_of_gt hn)]
  have hF := exchangeUpperCoarseNativeChartFamily_isCanonicalUpper b.side M cells hK hL hM hSep
  have hA := manyChartIdealInputJet_mem_formDomain s M w j none
  have hCore := F.ae_upperProductOccupations_auxiliaryGrid_exclusion hK hF
    (show u / 2 < 3 * κ / 2 by linarith) r c rfl hl hWidth hd
    (manyChartIdealInputNumberBySpecies (b := b) j.2) (manyChartIdealInputLabels hb j.2)
    (manyChartIdealInputJet s M w j) a (show u / 2 < a.val by linarith) hA k
  rw [hardSphereAuxiliaryComparison_range]
  exact hCore

end
end BoseEinstein
