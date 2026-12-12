import BoseEinstein.ExchangeFillingManyChartUpperScreenVolume
import BoseEinstein.ExchangeCoarseUpperNativeNeighborhood
import BoseEinstein.CanonicalExchangeWeightedOccupancy

/-! Physical upper screen populations in the original coarse sector measure. -/
namespace BoseEinstein

open Filter MeasureTheory Set GoodSiteRouting ExchangeFillingNativeChartFamily
open scoped Classical ENNReal BigOperators

open private upperScreenRegion_subset_cell from BoseEinstein.ExchangeFillingManyChartUpperScreenVolume

noncomputable section

variable {b : Box} {v : Interaction} (s : SectorSpectralTrial b v)

set_option backward.isDefEq.respectTransparency false in
/-- The product exchange's physical law is the original canonical position
law with its deterministic input number recorded. -/
theorem manyChartPhysicalPositionLaw_eq_map_exchangePositionMeasure :
    manyChartPhysicalPositionLaw s = s.exchangePositionMeasure.map (Sigma.mk b.particles) := by
  let e := @Sigma.mk ℕ (fun n ↦ Fin n → Torus b.side) b.particles
  have he : Measurable e := measurable_coherentPosition_mk b.particles
  ext A hA
  have hPre : MeasurableSet (e ⁻¹' A) := he hA
  rw [Measure.map_apply he hA, manyChartPhysicalPositionLaw, Measure.sum_apply _ hA]
  change (∑' i : s.Index, (ENNReal.ofReal (s.weight i) • manyChartPhysicalPurePositionLaw s i) A) =
    (Measure.sum (fun i : s.Index ↦ (volume : Measure (Configuration b)).withDensity
      (fun x ↦ ENNReal.ofReal (s.weight i * ‖(formEmbedding b v (s.state i)).val x‖ ^ 2)))) (e ⁻¹' A)
  rw [Measure.sum_apply _ hPre]
  apply tsum_congr
  intro i
  let f := (formEmbedding b v (s.state i)).val
  rw [Measure.smul_apply, smul_eq_mul, manyChartPhysicalPurePositionLaw, Measure.map_apply he hA,
    withDensity_apply _ hPre, withDensity_apply _ hPre]
  simp only [ENNReal.ofReal_mul (s.weight_nonneg i)]
  exact (lintegral_const_mul _ ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal).symm

/-- A coherent configuration's regional population agrees with its original
finite labelled count in the recorded sector. -/
theorem localExchangePositionCount_mk {X : Type*} (A : Set X) {n : ℕ} (z : Fin n → X) :
    localExchangePositionCount A ⟨n, z⟩ = (localNumber A z : ℝ≥0∞) := by
  simp only [localExchangePositionCount, localNumber, localCellLabels, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by by_cases hi : z i ∈ A <;> simp [Set.indicator, hi])

/-- Exact physical count means under the two equivalent position laws. -/
theorem lintegral_manyChartPhysicalPositionLaw_count_eq {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    (∫⁻ z, localExchangePositionCount A z ∂manyChartPhysicalPositionLaw s) =
      ENNReal.ofReal (∫ z, (localNumber A z : ℝ) ∂s.exchangePositionMeasure) := by
  rw [manyChartPhysicalPositionLaw_eq_map_exchangePositionMeasure s,
    lintegral_map (measurable_localExchangePositionCount hA) (measurable_coherentPosition_mk _)]
  have hMeas : Measurable (fun z : Configuration b ↦ (localNumber A z : ℝ)) :=
    (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localNumber hA)
  have hInt := (MemLp.of_bound (μ := s.exchangePositionMeasure) (p := 1) hMeas.aestronglyMeasurable (b.particles : ℝ)
    (Eventually.of_forall (fun z ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (localNumber_le_card A z).trans_eq (Fintype.card_fin _)))).integrable (by simp)
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun _ ↦ Nat.cast_nonneg _))]
  apply lintegral_congr
  intro z
  rw [localExchangePositionCount_mk, ENNReal.ofReal_natCast]

variable {C : Type} [Fintype C] {M : SideLength}

/-- The physically separated upper screen contacts count each original
particle at most once across their distinct charts. -/
theorem ExchangeFillingNativeChartFamily.sum_lintegral_upperScreen_le_chartUnion
    (F : ExchangeFillingNativeChartFamily C b.side M) {K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalUpper K) :
    (∑ c, ∫⁻ z, localExchangePositionCount (exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K) z
      ∂manyChartPhysicalPositionLaw s) ≤
      ∫⁻ z, localExchangePositionCount F.physicalChartUnion z ∂manyChartPhysicalPositionLaw s := by
  let A (c : C) := localExchangeCell b.side (F.physicalOrigin c) (F.H c)
  let W (c : C) := exchangeFillingNativeUpperScreenRegion (F.physicalOrigin c) K
  have hW (c : C) : W c ⊆ A c := upperScreenRegion_subset_cell F c hK hF
  have hA : Pairwise fun c d ↦ Disjoint (A c) (A d) := fun _ _ h ↦ F.physicalDisjoint h
  have hAm (c : C) := measurableSet_localExchangeCell b.side (F.physicalOrigin c) (F.H c)
  have hMono (c : C) (z : CoherentPositionConfiguration (Torus b.side)) :
      localExchangePositionCount (W c) z ≤ localExchangePositionCount (A c) z := by
    unfold localExchangePositionCount
    exact Finset.sum_le_sum (fun _ _ ↦ indicator_le_indicator_of_subset (hW c) (fun _ ↦ zero_le) _)
  calc
    _ ≤ ∑ c, ∫⁻ z, localExchangePositionCount (A c) z ∂manyChartPhysicalPositionLaw s :=
      Finset.sum_le_sum (fun c _ ↦ lintegral_mono (hMono c))
    _ = _ := by
      rw [← lintegral_finsetSum _ (fun c _ ↦ measurable_localExchangePositionCount (hAm c))]
      apply lintegral_congr
      intro z
      rcases z with ⟨n, z⟩
      simp only [show F.physicalChartUnion = ⋃ c, A c from rfl, localExchangePositionCount_mk, localNumber_eq_sum A hA z,
        Nat.cast_sum]
      rfl

end
end BoseEinstein

