import BoseEinstein.ExchangeFillingManyChartUpperIdealScreen
import BoseEinstein.ExchangeFillingCombinedCollar

/-! Geometric bounds on the population and volume factors in the upper kinetic estimate. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private isClosed_exchangeFillingNativeUpperScreenRegion from BoseEinstein.ExchangeFillingNativeScreenGradient

variable {C : Type*} [Fintype C] {L M : SideLength}
variable (F : ExchangeFillingNativeChartFamily C L M)

omit [Fintype C] in
private theorem upperScreenRegion_subset_cell (c : C) {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K) :
    exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K ⊆ localExchangeCell L (F.physicalOrigin c) (F.H c) := by
  rw [hF.1 c]
  intro x hx
  exact localExchangeInset_subset (by positivity : 0 < K / 16) hx

/-- All upper screening regions together count each physical particle at most once. -/
theorem sum_localExchangePositionCount_upperScreen_le {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K)
    (z : CoherentPositionConfiguration (Torus L)) :
    (∑ c, localExchangePositionCount (exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K) z) ≤
      (z.1 : ℝ≥0∞) := by
  let W (c : C) := exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K
  change (∑ c, ∑ i : Fin z.1, (W c).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z.2 i)) ≤ _
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin z.1, (1 : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : ∃ c, z.2 i ∈ W c
      · obtain ⟨c, hc⟩ := h
        rw [Finset.sum_eq_single c, indicator_of_mem hc]
        · intro d _ hd
          have hD : z.2 i ∉ W d := fun hx ↦ Set.disjoint_left.mp (F.physicalDisjoint hd)
            (F.upperScreenRegion_subset_cell d hK hF hx) (F.upperScreenRegion_subset_cell c hK hF hc)
          exact indicator_of_notMem hD _
        · simp
      · have hZero (c : C) : (W c).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z.2 i) = 0 :=
          indicator_of_notMem (fun hc ↦ h ⟨c, hc⟩) _
        simp only [hZero, Finset.sum_const_zero, zero_le]
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

omit [Fintype C] in
/-- A chart's upper auxiliary screen volume is capped by its true box volume. -/
theorem volume_upperScreenRegion_auxiliary_le {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K) (c : C) :
    volume (exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K) ≤ ENNReal.ofReal ((5 * K) ^ 3) := by
  let W := exchangeFillingNativeUpperScreenRegion (F.auxiliaryOrigin c) K
  let A := localExchangeCell M (F.auxiliaryOrigin c) (5 * K)
  have hFit : 5 * K ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hSub : W ⊆ A := fun _ hx ↦ localExchangeInset_subset (by positivity : 0 < K / 16) hx
  have hA : volume A = ENNReal.ofReal ((5 * K) ^ 3) := by
    have hVolume := volume_real_localExchangeCell M (F.auxiliaryOrigin c) (by positivity : 0 ≤ 5 * K) hFit
    change (volume A).toReal = _ at hVolume
    rw [← hVolume, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (measure_mono hSub).trans_eq hA

variable {b : Box} {v : Interaction}

/-- The exact physical position law has the deterministic original particle number. -/
theorem lintegral_manyChartPhysicalPositionLaw_particles (s : SectorSpectralTrial b v) :
    (∫⁻ z, (z.1 : ℝ≥0∞) ∂manyChartPhysicalPositionLaw s) = (b.particles : ℝ≥0∞) := by
  let S : Set (CoherentPositionConfiguration (Torus b.side)) := {z | z.1 = b.particles}
  have hMeas : Measurable (fun z : CoherentPositionConfiguration (Torus b.side) ↦ z.1) :=
    measurable_coherentPosition_of_sectors (fun _ ↦ measurable_const)
  have hS : MeasurableSet S := hMeas (measurableSet_singleton _)
  have hSupport : ∀ᵐ z ∂manyChartPhysicalPositionLaw s, z ∈ S := by
    rw [ae_iff]
    change manyChartPhysicalPositionLaw s Sᶜ = 0
    rw [manyChartPhysicalPositionLaw, Measure.sum_apply _ hS.compl]
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    rw [Measure.smul_apply, manyChartPhysicalPurePositionLaw,
      Measure.map_apply (measurable_coherentPosition_mk _) hS.compl]
    have hEmpty : Sigma.mk b.particles ⁻¹' Sᶜ = (∅ : Set (Configuration b)) := by
      ext x
      simp [S]
    rw [hEmpty, measure_empty, smul_zero]
  let : IsProbabilityMeasure (manyChartPhysicalPositionLaw s) := isProbabilityMeasure_manyChartPhysicalPositionLaw s
  calc
    _ = ∫⁻ _ : CoherentPositionConfiguration (Torus b.side), (b.particles : ℝ≥0∞) ∂manyChartPhysicalPositionLaw s :=
      lintegral_congr_ae (hSupport.mono (fun _ hz ↦ congrArg (fun n : ℕ ↦ (n : ℝ≥0∞)) hz))
    _ = _ := by simp

/-- The summed upper screen population of the original canonical state is bounded
by its original particle number, with no loss from the number of charts. -/
theorem sum_lintegral_manyChartPhysicalPositionLaw_upperScreen_le
    (F : ExchangeFillingNativeChartFamily C b.side M) (s : SectorSpectralTrial b v)
    {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K) :
    (∑ c, ∫⁻ z, localExchangePositionCount (exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K) z
      ∂manyChartPhysicalPositionLaw s) ≤ (b.particles : ℝ≥0∞) := by
  have hW (c : C) : MeasurableSet (exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K) :=
    (isClosed_exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) (hF.1 c ▸ F.physicalFits c) hK).measurableSet
  rw [← lintegral_finsetSum _ (fun c _ ↦ measurable_localExchangePositionCount (hW c)),
    ← lintegral_manyChartPhysicalPositionLaw_particles s]
  exact lintegral_mono (F.sum_localExchangePositionCount_upperScreen_le hK hF)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
