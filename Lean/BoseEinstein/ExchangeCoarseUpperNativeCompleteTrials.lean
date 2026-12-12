import BoseEinstein.ExchangeCoarseUpperNativeIdealActualTrials
import BoseEinstein.ExchangeFillingManyChartIdealCompleteBalance
import BoseEinstein.ExchangeFillingManyChartIdealNumberConservation
import BoseEinstein.ExchangeFillingManyChartIdealPhysicalMean

/-! The complete measured Fock output of the actual upper one-color coarse exchange. -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical BigOperators ENNReal
noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The same actual one-color witnesses give the original plateau multiple
count, zero comparison pair energy, the joint spectral free energy, and
every needed physical and auxiliary number identity. -/
theorem exists_exchangeUpperCoarseNativeChartFamily_completeMeasuredTrials
    {b : Box} {a : SideLength} (s : SectorSpectralTrial b (.hardSphere a)) (hb : 0 < b.particles)
    (M : SideLength) {p n : ℕ} [NeZero p] (hn : 0 < n)
    {K : ℝ} (hK : 0 < K) (hL : 5 * K ≤ b.side.val) (hM : 5 * K ≤ M.val)
    (hWidth : torusMeshWidth b.side p ≤ 2 * K) (cells : Finset (Child p))
    (hSep : ∀ i ∈ cells, ∀ j ∈ cells, i ≠ j → Disjoint (exchangeCoarseAuxiliaryBox b.side i K) (exchangeCoarseAuxiliaryBox b.side j K))
    {r : ℝ} (hr : 0 < r) (hrL : 6 * r < b.side.val) (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 16)
    (ha : a.val < 2 * r) {β u : ℝ} (hβ : 0 < β) (hu : 0 < u) (hau : u ≤ a.val) (huK : u ≤ K) (w : BoundedRepulsion) :
    let C := {c // c ∈ cells}
    letI : MeasurableSpace C := ⊤
    letI : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
    let S := Option (C × Bool)
    let F := exchangeUpperCoarseNativeChartFamily b.side M cells hK hL hM hSep
    let vLive := hardSphereAuxiliaryComparison hu
    let Label := ManyChartIdealInputLabel s C
    let N (j : Label) := manyChartIdealInputLastLabel (b := b) j.2 + 1
    let W := manyChartIdealUpperOutput F K r s w hb
    let ψ (j : Label) := auxiliaryPhysicalOccupationWave (N j) (W j)
    let P := manyChartIdealInputWeight (C := C) s M β u
    let base : Fin 3 → ℝ := fun _ ↦ (M.val - torusMeshWidth b.side p) / 2
    let l := torusMeshWidth b.side (p * n)
    let cost := ∑' j, P j * manyChartIdealUpperPureCost F K r s w hb j
    let Nin := (Fintype.card C : ℝ) * ∑' x, displacedThermalWeight M β u x * (idealExchangeInputNumber x : ℝ)
    let vOut : S → Interaction := fun t ↦ match t with
      | none => .hardSphere a
      | some (_, false) => .bounded vLive
      | some (_, true) => .bounded w
    ∃ (worker : ∀ t, FockSpectralTrial (outputSpeciesSide b.side M t) (vOut t)),
      (∀ t, Summable (worker t).weightedSectorEnergy) ∧
      (∀ t m, (worker t).numberWeight m = ∑' jd : Label × ({j : S // j ≠ t} → ℕ), P jd.1 *
        ‖ψ jd.1 (exchangeFillingGradedArmCounts t m jd.2)‖ ^ 2) ∧
      (∀ c : C, (worker (some (c, false))).localGridPairEnergyMean base l (localSubdivisionFinset n) = 0) ∧
      (∑ i ∈ exchangeCoarseMeshRefinement hn cells, ∫ X, (localMultipleCount (torusMeshCell b.side i) X : ℝ) ∂s.exchangePositionMeasure) =
        ∑ c : C, (worker (some (c, false))).localGridMultipleCountMean base l (localSubdivisionFinset n) ∧
      (worker none).meanParticles + (∑ c : C, (worker (some (c, false))).meanParticles) +
        (∑ c : C, (worker (some (c, true))).meanParticles) = (b.particles : ℝ) + Nin ∧
      (worker none).rescaledFreeEnergy hβ +
        (∑ c : C, ((worker (some (c, false))).rescaledFreeEnergy hβ - (worker (some (c, false))).rescaledEnergyAboveKinetic)) +
        (∑ c : C, ((worker (some (c, true))).rescaledFreeEnergy hβ - (worker (some (c, true))).rescaledEnergyAboveKinetic)) ≤
          (rescaledKineticCoefficient * s.energy - s.entropy / β) - Fintype.card C * (massiveIdealLogPartition M β u / β) - u * Nin + cost := by
  intro C S F vLive Label N W ψ P base l cost Nin vOut
  let : MeasurableSpace C := ⊤
  let : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  obtain ⟨live, _, hLivePair, hLiveEnergy, hLiveProbe, hGrid⟩ :=
    exists_exchangeUpperCoarseNativeChartFamily_idealActualTrials s hb M hn hK hL hM hWidth cells hSep
      hr hrL hrM hSmall hβ hu hau huK w
  have hCanonical : F.IsCanonicalUpper K := exchangeUpperCoarseNativeChartFamily_isCanonicalUpper b.side M cells hK hL hM hSep
  obtain ⟨physical, discarded, hPhysicalEnergy, hDiscardedEnergy, _, hPhysicalProbe, hDiscardedProbe, hBalance⟩ :=
    F.exists_manyChartIdealUpper_hardSphere_completeBalance s hK hr hCanonical hrL hrM hSmall ha w vLive hb hβ hu live hLiveEnergy hLiveProbe
  let worker : ∀ t, FockSpectralTrial (outputSpeciesSide b.side M t) (vOut t)
    | none => physical
    | some (c, false) => live c
    | some (c, true) => discarded c
  have hEnergy (t : S) : Summable (worker t).weightedSectorEnergy := by
    rcases t with _ | ⟨c, d⟩
    · exact hPhysicalEnergy
    · cases d
      · exact hLiveEnergy c
      · exact hDiscardedEnergy c
  have hProbe (t : S) (m : ℕ) (g : ConfigurationL2 ⟨m, outputSpeciesSide b.side M t⟩) :
      ((worker t).exchangeFillingExpectation (exchangeFillingFockSectorProbe m g)).re =
        ∑' j, P j * ∑' d, exchangeFillingGradedArmProbe (fun t ↦ (volume : Measure (Torus (outputSpeciesSide b.side M t))))
          t (ψ j) m g d := by
    rcases t with _ | ⟨c, d⟩
    · exact hPhysicalProbe m g
    · cases d
      · exact hLiveProbe c m g
      · exact hDiscardedProbe c m g
  obtain ⟨hNumber, hTotal⟩ := F.manyChartIdealUpper_numberConservation s K r w hb hβ hu vOut worker hProbe
  refine ⟨worker, hEnergy, hNumber, hLivePair, hGrid, hTotal, ?_⟩
  change physical.rescaledFreeEnergy hβ + _ + _ ≤ _
  dsimp only [Nin, cost]
  linarith only [hBalance]

end
end BoseEinstein
