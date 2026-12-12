import BoseEinstein.ExchangeFillingUpperPlateauMultipleReadout
import BoseEinstein.ExchangeCoarseUpperPlateauGeometry
import BoseEinstein.ExchangeFillingOccupationColumnPairEnergy
import BoseEinstein.ExchangeFillingMixedGridMultiple

/-! The upper coarse plateau count read through the actual retained spectator columns. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

noncomputable section

local instance upperGridColumnOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations (Option Bool) n) :=
  Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- The true retained-grid multiple count of each upper Gibbs product input
equals the original physical multiple count after tracing out its spectators. -/
theorem exchangeFillingCanonicalUpperIdealGibbs_gridColumnMultiple_expectation
    {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)
    (M : SideLength) (o : Torus b.side)
    {K r d l : ℝ} {p : ℕ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val)
    (hl : 0 < l) (hd : d ≤ 2 * K) (hp : l * (p : ℝ) = d)
    (q : s.Index × (ℕ × ExcitedOccupation)) :
    let n := b.particles + idealExchangeInputNumber q.2
    let corner := exchangeUpperAuxiliaryChartCorner M K
    let W := exchangeFillingCanonicalUpperIdealFockExchange o corner hK hL hM hr hrL hrM
      (exchangeFillingIdealGibbsInputVector s M q) n
    let ν := exchangeFillingOutputSpeciesVolume b.side M
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    let Occ := ExchangeOccupations (Option Bool) (Fintype.card (Fin n))
    ∀ {I J : Occ → Type} [∀ k, Countable (I k)] [∀ k, Countable (J k)],
    ∀ (_A : ∀ k : Occ, HilbertBasis (I k) ℂ (ConfigurationL2 ⟨k.val (some true), M⟩))
      (B : ∀ k : Occ, HilbertBasis (J k) ℂ (Lp ℂ 2 (exchangeSectorSpectatorMeasure ν k.val (some true)))),
      (∑ k : Occ, ∑' j,
        ∫ x, exchangeGridMultipleCountTest ⟨k.val (some true), M⟩ base l (localSubdivisionFinset p) x *
          ‖localExchangeOutputColumn (exchangeSectorArmWave ν k.val (some true) (W k).val) (B k j) x‖ ^ 2) =
      ∫ X, (∑ c ∈ localSubdivisionFinset p,
        (localMultipleCount (localExchangeLift b.side o ⁻¹' exchangeUpperPlateauSubcell K d l c) X : ℝ)) *
        ‖(formEmbedding b v (s.state q.1)).val X‖ ^ 2 := by
  intro n corner W ν base Occ I J _ _ A B
  let C := localSubdivisionFinset p
  let Q (c : C) := exchangeUpperPlateauSubcell K d l c.val
  have hQ (c : C) : MeasurableSet (Q c) := measurableSet_localHalfOpenCube _ _
  have hPlateau (c : C) : Q c ⊆ localExchangeInset (5 * K) (3 * K / 2) :=
    exchangeUpperPlateauSubcell_subset_inset hl hd hp c.property
  have hTrace := exchangeFillingCanonicalUpperIdealGibbs_plateauMultiple_expectation s M o corner hK hL hM
    hr hrL hrM q Q hQ hPlateau
  calc
    _ = ∑ k : Occ, ∫ x, (∑ c : C, (localMultipleCount (localExchangeLift M corner ⁻¹' Q c) (x (some true)) : ℝ)) *
        ‖(W k).val x‖ ^ 2 ∂exchangeSectorMeasure ν k.val := by
      apply Finset.sum_congr rfl
      intro k _
      let m := k.val (some true)
      let G := exchangeGridMultipleCountTest ⟨m, M⟩ base l C
      obtain ⟨hG, hG₀, hD, _⟩ := exchangeGridMultipleCountTest_properties ⟨m, M⟩ base l C
      have hCol := integral_exchangeSectorArmWave_eq_sum_column_position ν k.val (some true) (W k).val
        (A k) (B k) G hG hG₀ hD
      refine hCol.symm.trans ?_
      apply integral_congr_ae
      exact Eventually.of_forall (fun x ↦ by
        let Y : Configuration ⟨m, M⟩ := x (some true)
        change G Y * ‖(W k).val x‖ ^ 2 =
          (∑ c : C, (localMultipleCount (localExchangeLift M corner ⁻¹' Q c) Y : ℝ)) * ‖(W k).val x‖ ^ 2
        apply congrArg (fun z : ℝ ↦ z * ‖(W k).val x‖ ^ 2)
        let T (c : Fin 3 → ℤ) := (localMultipleCount
          (localTorusPositionLift M ⁻¹' localHalfOpenCube (localGridOrigin base l c) l) Y : ℝ)
        calc
          G Y = ∑ c : C, T c.val := by
            change (∑ c ∈ C, T c) = _
            exact (Finset.sum_attach C T).symm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro c _
            change (localMultipleCount
                (localTorusPositionLift M ⁻¹' localHalfOpenCube (localGridOrigin base l c.val) l) Y : ℝ) =
              (localMultipleCount (localExchangeLift M corner ⁻¹' Q c) Y : ℝ)
            rw [show localExchangeLift M corner ⁻¹' Q c =
              localTorusPositionLift M ⁻¹' localHalfOpenCube (localGridOrigin base l c.val) l from
              exchangeUpperAuxiliaryChart_subcell_eq_grid M hK hM hl hd hp c.property])

    _ = _ := by
      refine hTrace.trans ?_
      apply integral_congr_ae
      exact Eventually.of_forall (fun X ↦ by
        let ψ := (formEmbedding b v (s.state q.1)).val
        let T (c : Fin 3 → ℤ) := (localMultipleCount
          (localExchangeLift b.side o ⁻¹' exchangeUpperPlateauSubcell K d l c) X : ℝ)
        change (∑ c : C, T c.val) * ‖ψ X‖ ^ 2 = (∑ c ∈ C, T c) * ‖ψ X‖ ^ 2
        exact congrArg (fun z : ℝ ↦ z * ‖ψ X‖ ^ 2) (Finset.sum_attach C T))


end
end BoseEinstein
