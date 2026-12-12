import BoseEinstein.ExchangeCoarseBoundedOrdered
import BoseEinstein.ExchangeCoarseUpperNativeBoundedTrials
import BoseEinstein.ExchangeCoarseUpperNativeNeighborhood
import BoseEinstein.ExchangeCoarseUpperBoundedRoughOneColor
import BoseEinstein.ExchangeFillingManyChartIdealDiscardCoarse
import BoseEinstein.ExchangeFillingManyChartIdealPhysicalDeviation
import BoseEinstein.ExchangeFillingManyChartIdealKineticCoarse

/-! Actual one-color auxiliary trials with the rough centered budget. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical BigOperators ENNReal
noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The true upper bounded Fock exchange supplies the uniform one-color
budget at any prescribed lower inverse temperature and physical range ratio. -/
theorem exists_boundedUpperCoarseOneColor {R βstar : ℝ}
    (hR : 0 ≤ R) (hβstar : 0 < βstar) :
    ∃ D ≥ (0 : ℝ), BoundedUpperCoarseOneColor R βstar D := by
  let ρCap := zetaThreeHalves * βstar ^ (-(3 / 2 : ℝ)) + 52 / βstar
  have hρCap : 0 ≤ ρCap := add_nonneg (mul_nonneg zetaThreeHalves_pos.le (Real.rpow_nonneg hβstar.le _))
    (div_nonneg (by norm_num) hβstar.le)
  obtain ⟨B, hB, hKinetic⟩ := exists_manyChartIdealUpperPureCost_le_coarse hR hρCap
  let Bdisc := 108 * Real.pi * R ^ 3 * (ρCap + 250 * ρCap ^ 2)
  have hBdisc : 0 ≤ Bdisc := by dsimp only [Bdisc]; positivity
  let Bdev : ℝ := 1 + 24 ^ 3 * ρCap
  have hBdev : 0 ≤ Bdev := by dsimp only [Bdev]; positivity
  let Btotal := B + Bdev + Bdisc
  obtain ⟨D, hD, hRough⟩ := exists_exchangeCoarseUpper_boundedRoughOneColor hβstar (show 0 ≤ Btotal by dsimp only [Btotal]; positivity) (S := 5) (by norm_num)
  refine ⟨D, hD, ?_⟩
  intro b v s hb M p n _ hn K r hK hL hSide hWidth cells hCells hSep u hr hrL hrM hSmall ha hrScale hu₁ huK β hβ hβfloor
    huβ ref nref slope μ E hj hμ hE hSlope hSupport hExcess base l
  have hu : 0 < u := v.scatteringLength_pos
  have hM : 5 * K ≤ M.val := by linarith only [hSide, hK]
  let C := {c // c ∈ cells}
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  let F := exchangeUpperCoarseNativeChartFamily b.side M cells (zero_lt_one.trans_le hK) hL hM hSep
  let P := manyChartIdealInputWeight (C := C) s M β u
  let neighborhood := ∫ X, (localNumber (exchangeCoarseMeshEnlarged b.side cells K) X : ℝ) ∂s.exchangePositionMeasure
  let scale := (cells.card : ℝ) * K ^ 3 + neighborhood
  let cost := ∑' j, P j * manyChartIdealUpperPureCost F K r s v hb j
  let saved := ∑' j, P j * (rescaledKineticCoefficient * manyChartBoundedPlateauPair v b (F.upperPhysicalPlateau K)
    (formEmbedding b (.bounded v) (s.state j.1)).val)
  obtain ⟨out, hEnergy, hNumber, hPair, hGrid, hNumberTotal, hBalance⟩ :=
    exists_exchangeUpperCoarseNativeChartFamily_boundedMeasuredTrials s hb M hn (zero_lt_one.trans_le hK) hL hM hWidth
      cells hSep hr hrL hrM hSmall ha hβ hu
  let physical := out none
  let live (c : C) := out (some (c, false))
  let discarded (c : C) := out (some (c, true))
  let Nin : ℝ := Fintype.card C * ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)
  let Fin : ℝ := rescaledKineticCoefficient * s.energy - s.entropy / β
  have hCard : Fintype.card C = cells.card := Fintype.card_coe cells
  have hRegion := measurableSet_exchangeCoarseMeshEnlarged b.side cells K
  have hRegionSub := exchangeUpperCoarseNativeChartFamily_physicalChartUnion_subset_enlarged b.side M cells
    (zero_lt_one.trans_le hK) hL hM hSep
  have hCanonical := exchangeUpperCoarseNativeChartFamily_isCanonicalUpper b.side M cells (zero_lt_one.trans_le hK) hL hM hSep
  have hVol : 1 ≤ M.val ^ 3 * u := by
    rw [hSide, mul_pow, mul_assoc, mul_comm (K ^ 3) u, huK]
    nlinarith only [hK]
  have hρ := massiveIdealBoxDensity_nonneg_auxiliary M hβ hu
  have hCap := massiveIdealBoxDensity_le_auxiliaryCap hβstar M hβfloor hu hVol
  have hCost : cost ≤ B * u * scale := by
    have h := hKinetic F s (zero_lt_one.trans_le hK) hr hCanonical hrL hrM hSmall hSide v hb hβ hu huK hrScale
      hCap hRegion hRegionSub
    simpa only [cost, scale, neighborhood, P, C, Fintype.card_coe] using h
  have hScreen := F.sum_manyChartIdealUpper_discardedMean_le_coarse s (zero_lt_one.trans_le hK) hr hCanonical hSmall v hb
    hβ hu hrScale hρ hCap hRegion hRegionSub (fun _ ↦ .bounded v) discarded (fun c ↦ hNumber (some (c, true)))
  have hDev := F.tsum_manyChartIdealUpper_physicalDeviation_le_coarse_of_interaction s (zero_lt_one.trans_le hK) hSide v hb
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
  let localPair (c : C) := (live c).localGridPairEnergyMean base l (localSubdivisionFinset n)
  have hBudget := hRough physical b.particles live discarded localPair (F := ref) (N := nref) (slope := slope) (μ := μ)
    (Fin := Fin) (Nin := Nin) (E := E) (neighborhood := neighborhood) (cost := cost) (saved := saved) hβ hβfloor hu huβ hu₁ hK huK hSide
    hj hμ hE hNbr hSlope (hEnergy none) (fun c ↦ hEnergy (some (c,false))) (fun c ↦ hEnergy (some (c,true)))
    hSupport' hExcess hNumberTotal hBalance hPair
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
    rw [hAux]

end
end BoseEinstein
