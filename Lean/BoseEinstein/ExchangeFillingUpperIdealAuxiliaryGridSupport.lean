import BoseEinstein.ExchangeFillingUpperIdealPlateauSupport
import BoseEinstein.ExchangeFillingMixedPlateauColumns
import BoseEinstein.ExchangeFillingRetainedArmReadout

/-! Local comparison energy vanishes in every actual upper auxiliary grid wave. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2050000 in
/-- The actual retained upper-exchange wave excludes every comparison core pair
in the centered coarse subcell grid, without any off-plateau support premise. -/
theorem exchangeFillingCanonicalUpperIdealGibbs_ae_retainedArmGridHardCore
    {b : Box} (a M : SideLength) (s : SectorSpectralTrial b (.hardSphere a))
    (o : Torus b.side)
    {K r u d l : ℝ} {p : ℕ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val)
    (hr : 0 < r) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val)
    (hu : 0 < u) (huK : u / 2 < 3 * K / 2) (hua : u ≤ a.val)
    (hl : 0 < l) (hd : d ≤ 2 * K) (hp : l * (p : ℝ) = d)
    (q : s.Index × (ℕ × ExcitedOccupation)) :
    let n := b.particles + idealExchangeInputNumber q.2
    let corner := exchangeUpperAuxiliaryChartCorner M K
    let W := exchangeFillingCanonicalUpperIdealFockExchange o corner hK hL hM hr hrL hrM
      (exchangeFillingIdealGibbsInputVector s M q) n
    let ν := exchangeFillingOutputSpeciesVolume b.side M
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - d) / 2
    ∀ k : ExchangeOccupations (Option Bool) (Fintype.card (Fin n)),
      ∀ {m : ℕ} (hm : k.val (some true) = m),
      let F := exchangeFillingRetainedArmWave k.val m hm (W k).val
      ∀ᵐ xy ∂((volume : Measure (Configuration ⟨m, M⟩)).prod
        (exchangeSectorSpectatorMeasure ν k.val (some true))),
        F xy = 0 ∨ ∀ i j : Fin m, i ≠ j →
          xy.1 ∈ localTorusGridPairSupport ⟨m, M⟩ base l (localSubdivisionFinset p) i j →
          u / 2 < torusDistance M (xy.1 i) (xy.1 j) := by
  intro n corner W ν base k m hm F
  subst m
  have hCore := exchangeFillingCanonicalUpperIdealGibbs_ae_plateauHardCore a M s o corner hK hL hM
    hr hrL hrM (half_pos hu) huK (by linarith only [hu, hua]) q k
  refine exchangeFillingRetainedArmWave_ae_support (L := b.side) (M := M) k.val (k.val (some true)) rfl (W k).val
    (fun X ↦ ∀ i j, i ≠ j → X ∈ localTorusGridPairSupport ⟨k.val (some true), M⟩ base l
      (localSubdivisionFinset p) i j → u / 2 < torusDistance M (X i) (X j)) ?_
  filter_upwards [hCore] with x hCase
  rcases hCase with hCase | hCase
  · exact Or.inl hCase
  right
  intro i j hij hGrid
  change x (some true) ∈ localTorusGridPairSupport ⟨k.val (some true), M⟩ base l (localSubdivisionFinset p) i j at hGrid
  obtain ⟨p', hp', hi, hj⟩ := mem_iUnion₂.mp hGrid
  have hCell := exchangeUpperAuxiliaryChart_subcell_eq_grid M hK hM hl hd hp hp'
  have hi' : localExchangeLift M corner (x (some true) i) ∈ exchangeUpperPlateauSubcell K d l p' := by
    change x (some true) i ∈ localExchangeLift M (exchangeUpperAuxiliaryChartCorner M K) ⁻¹'
      exchangeUpperPlateauSubcell K d l p'
    rw [hCell]
    exact hi
  have hj' : localExchangeLift M corner (x (some true) j) ∈ exchangeUpperPlateauSubcell K d l p' := by
    change x (some true) j ∈ localExchangeLift M (exchangeUpperAuxiliaryChartCorner M K) ⁻¹'
      exchangeUpperPlateauSubcell K d l p'
    rw [hCell]
    exact hj
  exact hCase i j hij (exchangeUpperPlateauSubcell_subset_inset hl hd hp hp' hi')
    (exchangeUpperPlateauSubcell_subset_inset hl hd hp hp' hj')

end
end BoseEinstein
