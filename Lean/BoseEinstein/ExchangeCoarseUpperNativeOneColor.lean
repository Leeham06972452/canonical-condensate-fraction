import BoseEinstein.ExchangeCoarseUpperNativeCompleteTrials
import BoseEinstein.ExchangeCoarseUpperNativeNeighborhood
import BoseEinstein.ExchangeCoarseUpperRoughOneColor
import BoseEinstein.ExchangeFillingManyChartIdealDiscardCoarse
import BoseEinstein.ExchangeFillingManyChartIdealDeviationCoarse

/-! Actual one-color auxiliary trials with the rough centered budget. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical BigOperators ENNReal
noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Actual auxiliary comparison trials on a disjoint color class, with
the exact plateau count in the canonical input position law. -/
theorem exists_exchangeCoarseUpperNative_oneColor_of_costs {βstar B S₀ R ρCap : ℝ}
    (hβstar : 0 < βstar) (hB : 0 ≤ B) (hS : 0 ≤ S₀) (hR : 0 ≤ R) (hρCap : 0 ≤ ρCap) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {b : Box} {a : SideLength} (s : SectorSpectralTrial b (.hardSphere a))
      (hb : 0 < b.particles) (M : SideLength) {p n : ℕ} [NeZero p] (hn : 0 < n)
      {K : ℝ} (hK : 1 ≤ K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val) (_hSide : M.val = 24 * K)
      (_hWidth : torusMeshWidth b.side p ≤ 2 * K) (cells : Finset (Child p)) (_hCells : cells.Nonempty)
      (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j → Disjoint (exchangeCoarseAuxiliaryBox b.side i K) (exchangeCoarseAuxiliaryBox b.side j K))
      {r : ℝ} (_hr : 0 < r) (_hrL : 6 * r < b.side.val) (_hrM : 6 * r < M.val) (_hSmall : 3 * r ≤ K / 16)
      (_ha : a.val < 2 * r) {β u : ℝ} (hβ : 0 < β) (_hβfloor : βstar ≤ β) (hu : 0 < u) (_hau : u ≤ a.val)
      (_huβ : u ≤ β) (_hu₁ : u ≤ 1) (_huK : u * K ^ 3 = K) (_hrScale : r ≤ R * u)
      (_hρ : 0 ≤ massiveIdealBoxDensity M β u) (_hCap : massiveIdealBoxDensity M β u ≤ ρCap) (w : BoundedRepulsion)
      {ref nref slope μ E : ℝ}, (b.particles : ℝ) ≤ nref → slope + u ^ 2 ≤ μ → 0 ≤ E → |slope| ≤ S₀ * u →
      (∀ k : ℕ, 0 < interactionPartitionFunction ⟨k, b.side⟩ (.hardSphere a)
          ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩ →
        ref + slope * ((k : ℝ) - nref) - u ^ 2 * |(k : ℝ) - nref| ≤
          rescaledKineticCoefficient * canonicalFreeEnergy ⟨k, b.side⟩ (.hardSphere a)
            ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩) →
      rescaledKineticCoefficient * s.energy - s.entropy / β - ref + μ * (nref - b.particles) ≤
        rescaledKineticCoefficient * E →
      let C := {c // c ∈ cells}
      letI : MeasurableSpace C := ⊤
      letI : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
      let F := exchangeUpperCoarseNativeChartFamily b.side M cells (zero_lt_one.trans_le hK) hL hM hSep
      let P := manyChartIdealInputWeight (C := C) s M β u
      let neighborhood := ∫ X, (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂s.exchangePositionMeasure
      let scale := (cells.card : ℝ) * K ^ 3 + neighborhood
      let cost := ∑' j, P j * manyChartIdealUpperPureCost F K r s w hb j
      cost ≤ B * u * scale →
      let base : Fin 3 → ℝ := fun _ ↦ (M.val - torusMeshWidth b.side p) / 2
      let l := torusMeshWidth b.side (p * n)
      ∃ aux : Child p → FockSpectralTrial M (.bounded (hardSphereAuxiliaryComparison hu)),
        (∀ i ∈ cells, Summable (aux i).weightedSectorEnergy) ∧
        (∑ i ∈ exchangeCoarseMeshRefinement hn cells, ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂s.exchangePositionMeasure) =
          ∑ i ∈ cells, (aux i).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
        (∑ i ∈ cells, ((aux i).localGridPairEnergyMean base l (localSubdivisionFinset n) + (aux i).massiveReferenceDefect β u)) ≤
          D * (E + (cells.card : ℝ) * K + u * neighborhood) := by
  let Bdisc := 108 * Real.pi * R ^ 3 * (ρCap + 250 * ρCap ^ 2)
  have hBdisc : 0 ≤ Bdisc := by dsimp only [Bdisc]; positivity
  let Bdev : ℝ := 1 + 24 ^ 3 * ρCap
  have hBdev : 0 ≤ Bdev := by dsimp only [Bdev]; positivity
  let Btotal := B + Bdev + Bdisc
  obtain ⟨D, hD, hRough⟩ := exists_exchangeCoarseUpper_roughOneColor hβstar (show 0 ≤ Btotal by dsimp only [Btotal]; positivity) hS
  refine ⟨D, hD, ?_⟩
  intro b a s hb M p n _ hn K hK hL hM hSide hWidth cells hCells hSep r hr hrL hrM hSmall ha β u hβ hβfloor
    hu hau huβ hu₁ huK hrScale hρ hCap w ref nref slope μ E hj hμ hE hSlope hSupport hExcess C F P neighborhood scale
    cost hCost base l
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  have hKu : u ≤ K := hu₁.trans hK
  obtain ⟨out, hEnergy, hNumber, hPair, hGrid, hNumberTotal, hBalance⟩ :=
    exists_exchangeUpperCoarseNativeChartFamily_completeMeasuredTrials s hb M hn (zero_lt_one.trans_le hK) hL hM hWidth
      cells hSep hr hrL hrM hSmall ha hβ hu hau hKu w
  let physical := out none
  let live (c : C) := out (some (c, false))
  let discarded (c : C) := out (some (c, true))
  let Nin : ℝ := Fintype.card C * ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)
  let Fin : ℝ := rescaledKineticCoefficient * s.energy - s.entropy / β
  have hCard : Fintype.card C = cells.card := Fintype.card_coe cells
  let region := exchangeCoarseMeshEnlarged b.side cells K
  have hRegion := measurableSet_exchangeCoarseMeshEnlarged b.side cells K
  have hRegionSub := exchangeUpperCoarseNativeChartFamily_physicalChartUnion_subset_enlarged b.side M cells
    (zero_lt_one.trans_le hK) hL hM hSep
  have hCanonical := exchangeUpperCoarseNativeChartFamily_isCanonicalUpper b.side M cells (zero_lt_one.trans_le hK) hL hM hSep
  have hScreen := F.sum_manyChartIdealUpper_discardedMean_le_coarse s (zero_lt_one.trans_le hK) hr hCanonical hSmall w hb
    hβ hu hrScale hρ hCap hRegion hRegionSub (fun _ ↦ .bounded w) discarded (fun c ↦ hNumber (some (c, true)))
  have hDev := F.tsum_manyChartIdealUpper_physicalDeviation_le_coarse s (zero_lt_one.trans_le hK) hSide w hb
    hβ hu hCap hRegion hRegionSub physical (hNumber none)
  have hNbr : 0 ≤ neighborhood := integral_nonneg (fun _ ↦ Nat.cast_nonneg _)
  have hScale : 0 ≤ scale := by dsimp only [scale]; positivity
  let T : Temperature := ⟨(β * rescaledKineticCoefficient)⁻¹, inv_pos.mpr (mul_pos hβ rescaledKineticCoefficient_pos)⟩
  have hSupport' (k : ℕ) (hk : 0 < physical.numberWeight k) := hSupport k (physical.partition_pos T hk)
  have hLocal' : (∑' k, physical.numberWeight k * |(k : ℝ) - b.particles|) ≤ Btotal * scale := by
    apply (show _ ≤ Bdev * scale from by simpa only [Bdev, scale, neighborhood, Fintype.card_coe] using hDev).trans
    exact mul_le_mul_of_nonneg_right (by dsimp only [Btotal]; linarith) hScale
  have hCost' : cost ≤ Btotal * u * scale := hCost.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [Btotal]; linarith) hu.le) hScale)
  have hScreen' : (∑ c : C, (discarded c).meanParticles) ≤ Btotal * u ^ 3 * scale := by
    apply (show _ ≤ Bdisc * u ^ 3 * scale from by simpa only [Bdisc, scale, neighborhood, Fintype.card_coe] using hScreen).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [Btotal]; linarith) (pow_nonneg hu.le _)) hScale
  let : Nonempty C := ⟨⟨hCells.choose, hCells.choose_spec⟩⟩
  have hBudget := hRough physical b.particles live discarded (F := ref) (N := nref) (slope := slope) (μ := μ)
    (Fin := Fin) (Nin := Nin) (E := E) (neighborhood := neighborhood) (cost := cost) hβ hβfloor hu huβ hu₁ hK huK hSide
    hj hμ hE hNbr hSlope (hEnergy none) (fun c ↦ hEnergy (some (c,false))) (fun c ↦ hEnergy (some (c,true)))
    hSupport' hExcess hNumberTotal hBalance
    (by simpa only [hCard] using hLocal') (abs_meanParticles_sub_le_numberDeviation physical b.particles)
    (by simpa only [hCard] using hCost') (by simpa only [hCard] using hScreen')
  let aux (x : Child p) := if hx : x ∈ cells then live ⟨x, hx⟩ else live ⟨hCells.choose, hCells.choose_spec⟩
  have hAux (x : C) : aux x.val = live x := dite_eq_left x.property
  refine ⟨aux, fun x hx ↦ (hAux ⟨x, hx⟩).symm ▸ hEnergy (some (⟨x, hx⟩, false)), ?_, ?_⟩
  · rw [hGrid, ← Finset.sum_coe_sort cells]
    exact Finset.sum_congr rfl (fun c _ ↦ congrArg (fun t : FockSpectralTrial M _ ↦
      t.localGridMultipleCountMean base l (localSubdivisionFinset n)) (hAux c).symm)
  · rw [← Finset.sum_coe_sort cells, ← hCard]
    refine (Finset.sum_congr rfl (fun c _ ↦ ?_)).trans_le hBudget
    rw [hAux, show (live c).localGridPairEnergyMean base l (localSubdivisionFinset n) = 0 from hPair c, zero_add]

end
end BoseEinstein
