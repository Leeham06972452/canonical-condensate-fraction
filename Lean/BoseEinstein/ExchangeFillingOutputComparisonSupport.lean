import BoseEinstein.ExchangeFillingOutputPairReadout
import BoseEinstein.ExchangeCoarseComparisonPlateauSupport

/-! The ideal auxiliary output pays zero comparison energy on the physical plateau. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Classical ENNReal

open private localTorusGridPeriodizedPair from BoseEinstein.LocalTorusPhysicalBound

noncomputable section

/-- Exclusion up to the comparison interaction range is sufficient for zero local
pair energy in a bounded auxiliary form. -/
theorem localTorusGridPairEnergy_bounded_eq_zero_of_local_exclusion
    (b : Box) (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ))
    (v : BoundedRepulsion) (X : Configuration b)
    (hCore : ∀ (i j : Fin b.particles), i ≠ j → X ∈ localTorusGridPairSupport b base l cells i j →
      v.range < torusDistance b.side (X i) (X j)) :
    localTorusGridPairEnergy b base l cells (.bounded v) X = 0 := by
  unfold localTorusGridPairEnergy
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  unfold localTorusGridPeriodizedPair
  by_cases h : X ∈ localTorusGridPairSupport b base l cells i j
  · rw [indicator_of_mem h]
    exact boundedRepulsion_periodize_eq_zero_of_range_lt b.side v _ _
      (hCore i j (ne_of_lt ((Finset.mem_filter.mp hj).2)) h)
  · exact indicator_of_notMem h _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Local hard-core support of the joint wave gives zero comparison interaction
expectation in the actual auxiliary spectral marginal. -/
theorem exchangeFillingFockOfColumns_localGridComparisonEnergy_eq_zero_of_joint
    {L : SideLength} {m : ℝ} (hm : 0 < m) {C : ℕ → Type} {Y I : ℕ → Type*}
    [∀ n, MeasurableSpace (Y n)] [∀ n, Countable (C n)] [∀ n, Countable (I n)]
    (ν : ∀ n, Measure (Y n)) [∀ n, IsFiniteMeasure (ν n)]
    (u : ∀ n, C n → hilbertFormDomain ⟨n, L⟩ (.bounded (hardSphereAuxiliaryComparison hm)))
    (hu : ∀ n, Summable (fun i ↦ ‖u n i‖ ^ 2))
    (hMass : HasSum (fun n ↦ scatteringTrialSectorMass (u n)) 1)
    (hNumber : Summable (fun n ↦ scatteringTrialSectorMass (u n) * (n : ℝ)))
    (posBasis : ∀ n, HilbertBasis (I n) ℂ (ConfigurationL2 ⟨n, L⟩))
    (spectatorBasis : ∀ n, HilbertBasis (C n) ℂ (Lp ℂ 2 (ν n)))
    (F : ∀ n, Lp ℂ 2 ((volume : Measure (Configuration ⟨n, L⟩)).prod (ν n)))
    (hColumn : ∀ n i, (formEmbedding ⟨n, L⟩ _ (u n i)).val = localExchangeOutputColumn (F n) (spectatorBasis n i))
    (base : Fin 3 → ℝ) (l : ℝ) (cells : Finset (Fin 3 → ℤ))
    (hCore : ∀ n, ∀ᵐ xy ∂((volume : Measure (Configuration ⟨n, L⟩)).prod (ν n)), F n xy = 0 ∨
      ∀ i j : Fin n, i ≠ j → xy.1 ∈ localTorusGridPairSupport ⟨n, L⟩ base l cells i j →
        m / 2 < torusDistance L (xy.1 i) (xy.1 j)) :
    (exchangeFillingFockOfColumns (L := L) (v := .bounded (hardSphereAuxiliaryComparison hm))
      (C := C) u hu hMass hNumber).localGridPairEnergyMean base l cells = 0 := by
  rw [exchangeFillingFockOfColumns_localGridPairEnergyMean_eq_joint ν u hu hMass hNumber
    posBasis spectatorBasis F hColumn base l cells]
  have hz (n : ℕ) :
      (∫ xy, localTorusGridPairEnergy ⟨n, L⟩ base l cells (.bounded (hardSphereAuxiliaryComparison hm)) xy.1 *
        ‖F n xy‖ ^ 2 ∂((volume : Measure (Configuration ⟨n, L⟩)).prod (ν n))) = 0 := by
    trans (∫ _ : Configuration ⟨n, L⟩ × Y n, (0 : ℝ) ∂((volume : Measure (Configuration ⟨n, L⟩)).prod (ν n)))
    swap
    · exact integral_zero _ _
    apply integral_congr_ae
    filter_upwards [hCore n] with xy hxy
    rcases hxy with hxy | hxy
    · rw [hxy, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    · rw [localTorusGridPairEnergy_bounded_eq_zero_of_local_exclusion _ _ _ _ _ xy.1 ?_, zero_mul]
      intro i j hij hGrid
      rw [hardSphereAuxiliaryComparison_range]
      exact hxy i j hij hGrid
  simp only [hz, tsum_zero]

end
end BoseEinstein
