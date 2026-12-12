import BoseEinstein.ExchangeFillingUpperMixedGridReadout
import BoseEinstein.ExchangeFillingUpperIdealAuxiliaryGridSupport

/-! The actual ideal auxiliary spectral output has zero comparison energy on the grid. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

open private exchangeFillingMixedArmColumn from BoseEinstein.ExchangeFillingMixedArmColumns

noncomputable section

local instance upperMixedGridComparisonOccupationFintype (n : ℕ) :
    Fintype (ExchangeOccupations (Option Bool) n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- In the actual mixed upper auxiliary output, every local grid pair has
zero bounded comparison energy on the hard-sphere plateau. -/
theorem exchangeFillingCanonicalUpperIdealGibbs_localGridComparisonEnergy_eq_zero
    {b : Box} (a M : SideLength) (s : SectorSpectralTrial b (.hardSphere a)) (o : Torus b.side)
    {K r d l : ℝ} {p : ℕ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val)
    (hl : 0 < l) (hd : d ≤ 2 * K) (hp : l * (p : ℝ) = d)
    (β : ℝ) {u : ℝ} (hu : 0 < u) (huK : u / 2 < 3 * K / 2) (hua : u ≤ a.val) :
    let Q := s.Index × (ℕ × ExcitedOccupation)
    let N (q : Q) := b.particles + idealExchangeInputNumber q.2
    let corner := exchangeUpperAuxiliaryChartCorner M K
    let W (q : Q) := exchangeFillingCanonicalUpperIdealFockExchange o corner hK hL hM hr hrL hrM
      (exchangeFillingIdealGibbsInputVector s M q) (N q)
    let ν := exchangeFillingOutputSpeciesVolume b.side M
    let F (n : ℕ) := ExchangeMixedArmFiber N (some true : Option Bool) n
    let qWeight (n : ℕ) (z : F n) := s.weight z.val.1.1 * displacedThermalWeight M β u z.val.1.2
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    let w := Interaction.bounded (hardSphereAuxiliaryComparison hu)
    ∀ {J : ∀ n, F n → Type},
    ∀ (B : ∀ n (z : F n), HilbertBasis (J n z) ℂ
        (Lp ℂ 2 (exchangeSectorSpectatorMeasure ν z.val.2.val (some true))))
      (C : ∀ n z, J n z → hilbertFormDomain ⟨n, M⟩ w),
      (∀ n z j, (formEmbedding ⟨n, M⟩ w (C n z j)).val =
        localExchangeOutputColumn (exchangeFillingRetainedArmWave z.val.2.val n z.property
          (W z.val.1 z.val.2).val) (B n z j)) →
      ∀ (hForm : ∀ n, Summable (fun z : Σ i, J n i ↦ ‖exchangeFillingMixedArmColumn qWeight C n z‖ ^ 2))
        (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn qWeight C n)) 1)
        (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (exchangeFillingMixedArmColumn qWeight C n) * (n : ℝ))),
        (exchangeFillingFockOfColumns (exchangeFillingMixedArmColumn qWeight C) hForm hMass hNumber).localGridPairEnergyMean
          base l (localSubdivisionFinset p) = 0 := by
  intro Q N corner W ν F qWeight base w J B C hC hForm hMass hNumber
  apply exchangeFillingFockOfColumns_localGridPairEnergyMean_eq_zero_of_columns
  intro n z
  let P (X : Configuration ⟨n, M⟩) := ∀ i j : Fin n, i ≠ j →
    X ∈ localTorusGridPairSupport ⟨n, M⟩ base l (localSubdivisionFinset p) i j →
      u / 2 < torusDistance M (X i) (X j)
  let f := exchangeFillingRetainedArmWave z.1.val.2.val n z.1.property (W z.1.val.1 z.1.val.2).val
  have hW : ∀ᵐ xy ∂((volume : Measure (Configuration ⟨n, M⟩)).prod
      (exchangeSectorSpectatorMeasure ν z.1.val.2.val (some true))), f xy = 0 ∨ P xy.1 :=
    exchangeFillingCanonicalUpperIdealGibbs_ae_retainedArmGridHardCore a M s o hK hL hM hr hrL hrM
      hu huK hua hl hd hp z.1.val.1 z.1.val.2 z.1.property
  have hColumn := ae_localExchangeOutputColumn_support ⟨n, M⟩ P f (B n z.1 z.2) hW
  rw [← hC n z.1 z.2] at hColumn
  let q := (formEmbedding ⟨n, M⟩ w (C n z.1 z.2)).val
  let c : ℂ := Real.sqrt (qWeight n z.1)
  have hWave : (formEmbedding ⟨n, M⟩ w (exchangeFillingMixedArmColumn qWeight C n z)).val = c • q := by
    change (formEmbedding ⟨n, M⟩ w (c • C n z.1 z.2)).val = _
    rw [map_smul]
    rfl
  rw [hWave, hardSphereAuxiliaryComparison_range]
  filter_upwards [hColumn, Lp.coeFn_smul c q] with x hx hc
  rcases hx with hx | hx
  · exact Or.inl (by rw [hc, Pi.smul_apply, show q x = 0 from hx, smul_zero])
  · exact Or.inr hx

end
end BoseEinstein
