import BoseEinstein.ExchangeCoarseUpperNativeIdealGridTrials
import BoseEinstein.ExchangeFillingManyChartIdealOutputKinetic

/-! Upper comparison Fock trials from a bound on the true pure native kinetic. -/
namespace BoseEinstein

open Filter MeasureTheory Set ExchangeFillingNativeChartFamily GoodSiteRouting
open scoped Classical ENNReal BigOperators

noncomputable section

local instance upperCoarseIdealKineticOccupationFintype {C : Type} [Fintype C] (n : ℕ) :
    Fintype (ExchangeOccupations (Option (C × Bool)) n) := Fintype.ofFinite _

set_option maxHeartbeats 2200000 in
/-- The weighted kinetic hypotheses for the exact coarse comparison Fock
trials follow from any polynomial upper bound on the pure excess kinetic. -/
theorem exists_exchangeUpperCoarseNativeChartFamily_idealGridTrials_of_pureKinetic
    {b : Box} {a : SideLength} (s : SectorSpectralTrial b (.hardSphere a)) (hb : 0 < b.particles)
    (M : SideLength) {p n : ℕ} [NeZero p] (hn : 0 < n)
    {κ : ℝ} (hK : 0 < κ) (hL : 5 * κ ≤ b.side.val) (hM : 5 * κ ≤ M.val)
    (hWidth : torusMeshWidth b.side p ≤ 2 * κ) (cells : Finset (Child p))
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j →
      Disjoint (exchangeCoarseAuxiliaryBox b.side i κ) (exchangeCoarseAuxiliaryBox b.side j κ))
    (r : ℝ) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (ha : u ≤ a.val) (hκ : u ≤ κ) (w : BoundedRepulsion)
    (B : ℝ) (m : ℕ) :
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
    let Occ (j : I) := ExchangeOccupations (Option (C × Bool)) (Fintype.card (Fin (N j)))
    let Dg (c : C) (z : Σ j, Occ j) := auxiliaryArmKineticDiagonal c false z.2.val (W z.1 z.2).val
    let E (j : I) := ∑ t : Option C, ∑ q : Direction (inputSpeciesBox b.side M (manyChartIdealInputNumberBySpecies (b := b) j.2) t),
      ‖(manyChartIdealInputJet s M w j t).2 q‖ ^ 2
    (∀ c z, Summable (Dg c z)) →
    (∀ c j, ∑ z : Occ j, ∑' k, Dg c ⟨j, z⟩ k ≤ E j + B * (N j : ℝ) ^ m) →
    ∃ out : C → FockSpectralTrial M (.bounded vAux),
      (∀ c, (out c).localGridMultipleCountMean base l (localSubdivisionFinset n) =
        ∑' j, P j * occupationAuxiliaryGridExpectation (W j) c base l (localSubdivisionFinset n)) ∧
      (∀ c, (out c).localGridPairEnergyMean base l (localSubdivisionFinset n) = 0) ∧
      (∀ c, Summable (out c).weightedSectorEnergy) ∧
      (∑ i ∈ S, ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂s.exchangePositionMeasure) =
        ∑ c : C, (out c).localGridMultipleCountMean base l (localSubdivisionFinset n) := by
  intro C F S d l base vAux I N P W Occ Dg E hDiag hPure
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  have hMoment (c : C) : Summable (fun z : Σ j, Occ j ↦ P z.1 * ∑' k, Dg c z k) :=
    summable_manyChartIdealUpperOutput_auxiliaryKinetic F κ r s w hb hβ hu c false B m (hPure c)
  exact exists_exchangeUpperCoarseNativeChartFamily_idealGridTrials s hb M hn hK hL hM hWidth cells hSep
    r hβ hu ha hκ w hDiag hMoment

end
end BoseEinstein
