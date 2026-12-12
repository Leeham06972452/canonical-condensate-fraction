import BoseEinstein.ExchangeCoarseHardSphereComparisonAuxiliary
import BoseEinstein.ConfinementGeometry

/-! Hard-core exclusion is only needed on the auxiliary plateau. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical

open private hardSphereLocalStep localTorusGridPeriodizedPair from BoseEinstein.LocalTorusPhysicalBound

noncomputable section

theorem hardSphereAuxiliaryComparison_range {u : ℝ} (hu : 0 < u) :
    (hardSphereAuxiliaryComparison hu).range = u / 2 := by
  change u * (1 / 2) = u / 2
  ring

/-- On an auxiliary configuration without close pairs inside the same subcell,
the local comparison pair energy vanishes. No support restriction is used elsewhere. -/
theorem localTorusGridPairEnergy_hardSphereAuxiliaryComparison_eq_zero
    (b : Box) (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ))
    {u a : ℝ} (hu : 0 < u) (ha : u ≤ a) (X : Configuration b)
    (hCore : ∀ (i j : Fin b.particles), i ≠ j → X ∈ localTorusGridPairSupport b base l I i j →
      a ≤ torusDistance b.side (X i) (X j)) :
    localTorusGridPairEnergy b base l I (.bounded (hardSphereAuxiliaryComparison hu)) X = 0 := by
  unfold localTorusGridPairEnergy
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  unfold localTorusGridPeriodizedPair
  by_cases h : X ∈ localTorusGridPairSupport b base l I i j
  · rw [indicator_of_mem h]
    exact boundedRepulsion_periodize_eq_zero_of_range_lt b.side _ (X i) (X j)
      (by rw [hardSphereAuxiliaryComparison_range]
          have hij : i ≠ j := ne_of_lt ((Finset.mem_filter.mp hj).2)
          linarith only [hCore i j hij h, ha, hu])
  · exact indicator_of_notMem h _

/-- A Fock wave can have arbitrary allowed Sobolev support off the plateau. The local
comparison energy vanishes as soon as each output spectral column has the plateau exclusion. -/
theorem FockSpectralTrial.localGridPairEnergyMean_hardSphereAuxiliaryComparison_eq_zero
    {H : SideLength} {u a : ℝ} (hu : 0 < u) (ha : u ≤ a)
    (s : FockSpectralTrial H (.bounded (hardSphereAuxiliaryComparison hu)))
    (base : Fin 3 → ℝ) (l : ℝ) (I : Finset (Fin 3 → ℤ))
    (hCore : ∀ n hn (k : (s.sector n hn).Index), ∀ᵐ X ∂(volume : Measure (Configuration ⟨n, H⟩)),
      (formEmbedding ⟨n, H⟩ _ ((s.sector n hn).state k)).val X = 0 ∨
        ∀ (i j : Fin n), i ≠ j → X ∈ localTorusGridPairSupport ⟨n, H⟩ base l I i j →
          a ≤ torusDistance H (X i) (X j)) :
    s.localGridPairEnergyMean base l I = 0 := by
  unfold FockSpectralTrial.localGridPairEnergyMean
  have hS (n : ℕ) (hn : 0 < s.numberWeight n) :
      (s.sector n hn).localGridPairEnergyMean base l I = 0 := by
    unfold SectorSpectralTrial.localGridPairEnergyMean
    have hZero (k : (s.sector n hn).Index) :
        (∫ X, localTorusGridPairEnergy ⟨n, H⟩ base l I (.bounded (hardSphereAuxiliaryComparison hu)) X *
          ‖(formEmbedding ⟨n, H⟩ _ ((s.sector n hn).state k)).val X‖ ^ 2) = 0 := by
      trans (∫ _ : Configuration ⟨n, H⟩, (0 : ℝ))
      swap
      · exact integral_zero _ _
      apply integral_congr_ae
      filter_upwards [hCore n hn k] with X hX
      rcases hX with hX | hX
      · rw [hX, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      · rw [localTorusGridPairEnergy_hardSphereAuxiliaryComparison_eq_zero ⟨n, H⟩ base l I hu ha X hX,
          zero_mul]
    simp only [hZero, mul_zero, tsum_zero]
  have h (n : ℕ) : s.weightedSectorObservable (fun _ t ↦ t.localGridPairEnergyMean base l I) n = 0 := by
    unfold FockSpectralTrial.weightedSectorObservable
    split
    · rename_i hn
      change s.numberWeight n * (s.sector n hn).localGridPairEnergyMean base l I = 0
      rw [hS n hn, mul_zero]
    · rfl
  simp only [h, tsum_zero]

end
end BoseEinstein
