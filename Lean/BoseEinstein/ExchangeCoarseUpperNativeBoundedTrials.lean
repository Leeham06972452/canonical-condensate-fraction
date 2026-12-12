import BoseEinstein.ExchangeCoarseUpperNativeIdealGridReadout
import BoseEinstein.ExchangeFillingManyChartAuxiliaryGridPair
import BoseEinstein.ExchangeFillingManyChartBoundedGridSavings
import BoseEinstein.ExchangeFillingManyChartIdealBoundedBalanceOfProbes

/-! The complete measured Fock output of the actual upper one-color coarse exchange. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical BigOperators ENNReal
noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The same actual one-color witnesses give the original plateau multiple
count, the saved bounded pair energy, the joint spectral free energy, and
every needed physical and auxiliary number identity. -/
theorem exists_exchangeUpperCoarseNativeChartFamily_boundedMeasuredTrials
    {b : Box} {v : BoundedRepulsion} (s : SectorSpectralTrial b (.bounded v)) (hb : 0 < b.particles)
    (M : SideLength) {p n : ℕ} [NeZero p] (hn : 0 < n)
    {K : ℝ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val)
    (hWidth : torusMeshWidth b.side p ≤ 2 * K) (cells : Finset (Child p))
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j → Disjoint (exchangeCoarseAuxiliaryBox b.side i K) (exchangeCoarseAuxiliaryBox b.side j K))
    {r : ℝ} (hr : 0 < r) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 16)
    (ha : v.range ≤ 2 * r) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) :
    let C := {c // c ∈ cells}
    letI : MeasurableSpace C := ⊤
    letI : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
    let S := Option (C × Bool)
    let F := exchangeUpperCoarseNativeChartFamily b.side M cells hK hL hM hSep
    let Label := ManyChartIdealInputLabel s C
    let N (j : Label) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s v hb
    let ψ (j : Label) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let P := manyChartIdealInputWeight (C := C) s M β u
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - torusMeshWidth b.side p) / 2
    let l := torusMeshWidth b.side (p * n)
    let cost := ∑' j, P j * manyChartIdealUpperPureCost F K r s v hb j
    let plateau := F.upperPhysicalPlateau K
    let saved := ∑' j : Label, P j * (rescaledKineticCoefficient * manyChartBoundedPlateauPair v b plateau
      (formEmbedding b (.bounded v) (s.state j.1)).val)
    let Nin := (Fintype.card C : ℝ) * ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)
    let vOut : S → Interaction := fun _ ↦ .bounded v
    ∃ (worker : ∀ t, FockSpectralTrial (outputSpeciesSide b.side M t) (vOut t)),
      (∀ t, Summable (worker t).weightedSectorEnergy) ∧
      (∀ t m, (worker t).numberWeight m = ∑' jd : Label × ({j : S // j ≠ t} → ℕ), P jd.1 *
        ‖ψ jd.1 (exchangeFillingGradedArmCounts t m jd.2)‖ ^ 2) ∧
      rescaledKineticCoefficient * (∑ c : C, (worker (some (c, false))).localGridPairEnergyMean
        base l (localSubdivisionFinset n)) ≤ saved ∧
      (∑ i ∈ exchangeCoarseMeshRefinement hn cells, ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂s.exchangePositionMeasure) =
        ∑ c : C, (worker (some (c, false))).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
      (worker none).meanParticles + (∑ c : C, (worker (some (c, false))).meanParticles) +
        (∑ c : C, (worker (some (c, true))).meanParticles) = (b.particles : ℝ) + Nin ∧
      (worker none).rescaledFreeEnergy hβ +
        (∑ c : C, ((worker (some (c, false))).rescaledFreeEnergy hβ - (worker (some (c, false))).rescaledEnergyAboveKinetic)) +
        (∑ c : C, ((worker (some (c, true))).rescaledFreeEnergy hβ - (worker (some (c, true))).rescaledEnergyAboveKinetic)) + saved ≤
          (rescaledKineticCoefficient * s.energy - s.entropy / β) - Fintype.card C * (massiveIdealLogPartition M β u / β) - u * Nin + cost := by
  intro C S F Label N W ψ P base l cost plateau saved Nin vOut
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  let (m : ℕ) : Fintype (ExchangeOccupations S m) := Fintype.ofFinite _
  have hCanonical : F.IsCanonicalUpper K := exchangeUpperCoarseNativeChartFamily_isCanonicalUpper b.side M cells hK hL hM hSep
  obtain ⟨D, _, hD⟩ := F.exists_manyChartIdealUpper_auxiliaryKinetic hK hr hCanonical hrL hrM hSmall s v hb
  have hP : HasSum P 1 := manyChartIdealInputWeight_hasSum s M hβ hu
  have hP₀ : ∀ j, 0 ≤ P j := manyChartIdealInputWeight_nonneg s M β u
  have hW : ∀ j, ‖W j‖ = 1 := norm_manyChartIdealUpperOutput F K r s v hb
  have hN : Summable (fun j ↦ P j * (N j : ℝ)) :=
    (summable_manyChartIdealInput_totalNumber (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2])
  have hN₂ : Summable (fun j ↦ P j * (N j : ℝ) ^ 2) :=
    (summable_manyChartIdealInput_totalNumber_sq (C := C) s M hβ hu).congr (fun j ↦ by
      rw [show N j = _ from manyChartIdealInputLastLabel_add_one hb j.2])
  choose auxiliary hAuxEnergy hAuxGrid hAuxPair hAuxProbe using fun (c : C) (d : Bool) ↦
    exists_auxiliaryMixedGridPairTrial_with_physicalProbes c d N P hP₀ hP hN hN₂ W hW v base l (localSubdivisionFinset n)
      (fun z ↦ (hD z.1 c d).1 z.2)
      (summable_manyChartIdealUpperOutput_auxiliaryKinetic F K r s v hb hβ hu c d D 2 (fun j ↦ (hD j c d).2))
  obtain ⟨physical, hPhysicalEnergy, hPhysicalNumber, hAuxNumber, hTotal, hSaved, hBalance⟩ :=
    F.exists_manyChartIdealUpper_bounded_balance_of_auxiliaryProbes hK hr hCanonical hrL hrM hSmall
      v ha s v hb plateau (F.measurableSet_upperPhysicalPlateau K) (fun _ _ h ↦ h) hβ hu auxiliary hAuxEnergy hAuxProbe
  let worker : ∀ t, FockSpectralTrial (outputSpeciesSide b.side M t) (vOut t)
    | none => physical
    | some (c,d) => auxiliary c d
  have hEnergy (t : S) : Summable (worker t).weightedSectorEnergy := by
    rcases t with _ | ⟨c,d⟩
    · exact hPhysicalEnergy
    · exact hAuxEnergy c d
  have hNumber (t : S) (m : ℕ) : (worker t).numberWeight m =
      ∑' jd : Label × ({j : S // j ≠ t} → ℕ), P jd.1 * ‖ψ jd.1 (exchangeFillingGradedArmCounts t m jd.2)‖ ^ 2 := by
    rcases t with _ | ⟨c,d⟩
    · exact hPhysicalNumber m
    · exact hAuxNumber c d m
  have hGrid := exchangeUpperCoarseNativeChartFamily_idealGibbsGridReadout s hb M hn hK hL hM hWidth cells hSep r
    hβ hu v (.bounded v) (fun c ↦ auxiliary c false)
    (fun c ↦ (hAuxGrid c false).trans (tsum_congr (fun j ↦ congrArg (P j * ·) (tsum_fintype _))))
  have hl : 0 < l := div_pos b.side.property (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos p) hn))
  have hld : l * (n : ℝ) = torusMeshWidth b.side p := by
    dsimp only [l, torusMeshWidth]
    rw [Nat.cast_mul, ← div_div, div_mul_cancel₀ _ ((Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne')]
  let R (c : C) (j : Label) := occupationAuxiliaryGridPairExpectation (W j) c v base l (localSubdivisionFinset n)
  let V (j : Label) := manyChartBoundedPlateauPair v b plateau (formEmbedding b (.bounded v) (s.state j.1)).val
  have hR₀ (c : C) (j : Label) : 0 ≤ R c j := Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦
    mul_nonneg (localTorusGridPairEnergy_nonneg _ _ _ _ _ _) (sq_nonneg _)))
  have hPure (j : Label) : (∑ c : C, R c j) ≤ V j :=
    F.manyChartIdealUpper_boundedGridPair_le_plateau hK hL hM hCanonical (fun _ ↦ rfl)
      hl hWidth hld v (by linarith only [hSmall, ha, hK]) s v hb j
  have hRows (c : C) : Summable (fun j ↦ P j * (rescaledKineticCoefficient * R c j)) := by
    refine hSaved.of_nonneg_of_le (fun j ↦ mul_nonneg (hP₀ j) (mul_nonneg rescaledKineticCoefficient_pos.le (hR₀ c j))) ?_
    intro j
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (fun d _ ↦ hR₀ d j) (Finset.mem_univ c)).trans (hPure j))
      rescaledKineticCoefficient_pos.le) (hP₀ j)
  have hPairRow (c : C) : rescaledKineticCoefficient * (auxiliary c false).localGridPairEnergyMean
      base l (localSubdivisionFinset n) = ∑' j, P j * (rescaledKineticCoefficient * R c j) := by
    rw [hAuxPair c false, ← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [tsum_fintype, mul_left_comm]
    rfl
  have hPair : rescaledKineticCoefficient * (∑ c : C, (auxiliary c false).localGridPairEnergyMean base l (localSubdivisionFinset n)) ≤ saved := by
    rw [Finset.mul_sum]
    simp_rw [hPairRow]
    rw [← Summable.tsum_finsetSum (fun c _ ↦ hRows c)]
    refine (summable_sum (s := Finset.univ) (fun c _ ↦ hRows c)).tsum_le_tsum (fun j ↦ ?_) hSaved
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPure j)
      rescaledKineticCoefficient_pos.le) (hP₀ j)
  refine ⟨worker, hEnergy, hNumber, hPair, hGrid, hTotal, ?_⟩
  change physical.rescaledFreeEnergy hβ + _ + _ + saved ≤ _
  dsimp only [Nin, cost, saved]
  linarith only [hBalance]

end
end BoseEinstein
