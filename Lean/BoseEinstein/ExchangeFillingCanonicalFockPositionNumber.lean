import BoseEinstein.ExchangeFillingManyChartLowerNumberBudget
import BoseEinstein.CanonicalHusimiFockLift

/-! The fixed-sector physical count in the lifted Fock law is its original canonical cut count. -/
namespace BoseEinstein

open Filter Set MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section

variable {b : Box} {v : Interaction}

/-- The physical canonical law is unchanged by embedding it in the one occupied Fock number sector. -/
theorem SectorSpectralTrial.asFockTrial_exchangePositionMeasure_eq (s : SectorSpectralTrial b v) :
    s.asFockTrial.exchangePositionMeasure = s.exchangePositionMeasure.map (Sigma.mk b.particles) := by
  ext A hA
  rw [FockSpectralTrial.exchangePositionMeasure, Measure.sum_apply _ hA, tsum_eq_single b.particles]
  · simp
  · intro n hn
    simp [hn]

set_option backward.isDefEq.respectTransparency false in
/-- The native Fock count in any measurable physical region is exactly the original
fixed-sector count that appears in the canonical sparse pressure argument. -/
theorem SectorSpectralTrial.toReal_lintegral_asFockTrial_positionCount_eq (s : SectorSpectralTrial b v)
    {Q : Set (Torus b.side)} (hQ : MeasurableSet Q) :
    (∫⁻ z, localExchangePositionCount Q z ∂s.asFockTrial.exchangePositionMeasure).toReal =
      ∫ X, (localNumber Q X : ℝ) ∂s.exchangePositionMeasure := by
  rw [s.asFockTrial_exchangePositionMeasure_eq, lintegral_map (measurable_localExchangePositionCount hQ)
    (measurable_coherentPosition_mk b.particles)]
  let F (x : Configuration b) : ℝ := localNumber Q x
  have hF : Measurable F := (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localNumber hQ)
  have hF₀ (x : Configuration b) : 0 ≤ F x := Nat.cast_nonneg _
  have hB (x : Configuration b) : F x ≤ (b.particles : ℝ) := by
    apply Nat.cast_le.mpr
    simpa only [Fintype.card_fin] using localNumber_le_card Q x
  have hInt : Integrable F s.exchangePositionMeasure := Integrable.of_bound hF.aestronglyMeasurable b.particles
    (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (hF₀ x)).le.trans (hB x))
  have hEq (x : Configuration b) : localExchangePositionCount Q ⟨b.particles, x⟩ = ENNReal.ofReal (F x) := by
    rw [show ENNReal.ofReal (F x) = (localNumber Q x : ℝ≥0∞) from ENNReal.ofReal_natCast _]
    simp only [localExchangePositionCount, localNumber, localCellLabels, Finset.card_filter, Nat.cast_sum,
      indicator_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  change (∫⁻ x : Configuration b, localExchangePositionCount Q ⟨b.particles, x⟩ ∂s.exchangePositionMeasure).toReal = _
  rw [lintegral_congr hEq, ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hF₀),
    ENNReal.toReal_ofReal (integral_nonneg hF₀)]

namespace ExchangeFillingNativeChartFamily

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {M : SideLength} (F : ExchangeFillingNativeChartFamily C b.side M)

set_option maxHeartbeats 1050000 in
/-- The lower auxiliary number budget with the ordinary canonical physical
configuration counts used by the sparse-pressure coarse estimate. -/
theorem sum_nativeGibbsLowerLiveMeanParticles_gap_le_of_canonical_coarse
    (s : SectorSpectralTrial b v) (w : Option C → Interaction)
    (input : ∀ j, FockSpectralTrial (inputSpeciesSide b.side M j) (w j))
    (hPhys : ∀ (Q : Set (Torus b.side)), MeasurableSet Q →
      (∫⁻ x, localExchangePositionCount Q x ∂(input none).exchangePositionMeasure).toReal =
        ∫ x, (localNumber Q x : ℝ) ∂s.exchangePositionMeasure)
    (base : Fin 3 → ℝ) {K A D E μ : ℝ} (hK : 0 < K) (hKM : K ≤ M.val) (hKL : K ≤ b.side.val)
    (hF : F.IsCanonicalLower M.val K) (hD : 0 ≤ D) (hA : 0 ≤ A) (r : ℝ)
    (hStat : ∀ c : C, (input (some c)).translationInvariantSpatialMeans)
    (hDensity : ∀ c : C, (input (some c)).meanParticles / M.val ^ 3 ≤ A)
    (wout : C → Interaction) (out : ∀ c, FockSpectralTrial M (wout c))
    (hNumber : ∀ c n, (out c).numberWeight n = ∑' z :
        ExchangeMixedArmFiber (nativeGibbsTotalCount b.side M w input) (some (c, false)) n,
      (∏ j, (input j).fullSpectralWeight (z.val.1 j)) *
        ‖F.nativeGibbsLowerOccupationsAtLabel w input M.val K r z.val.1 z.val.2‖ ^ 2)
    (hCoarse : ∀ G : Finset (Fin 3 → ℤ),
      (∫ x, (localNumber (⋃ k ∈ G,
        localExchangeCell b.side (localTorusPositionProject b.side (localGridOrigin base K k)) K) x : ℝ)
        ∂s.exchangePositionMeasure) ≤ D * ((G.card : ℝ) * K ^ 3 + E / μ)) :
    (∑ c, |(out c).meanParticles - (∫ x, (localNumber (localExchangeCell b.side (F.physicalOrigin c) M.val) x : ℝ)
      ∂s.exchangePositionMeasure)|) ≤
      378 * (D + A) * ((Fintype.card C : ℝ) * M.val ^ 2 * K) + D * (E / μ) := by
  have h := F.sum_nativeGibbsLowerLiveMeanParticles_gap_le_of_coarse w input base (E := E) (μ := μ) hK hKM hKL hF hD hA r
    hStat hDensity wout out hNumber (fun G ↦ by
      let Q := ⋃ k ∈ G, localExchangeCell b.side (localTorusPositionProject b.side (localGridOrigin base K k)) K
      have hQ : MeasurableSet Q := MeasurableSet.biUnion G.countable_toSet fun _ _ ↦ measurableSet_localExchangeCell _ _ _
      exact (hPhys Q hQ).le.trans (hCoarse G))
  calc
    _ = ∑ c, |(out c).meanParticles - (∫⁻ z, localExchangePositionCount (localExchangeCell b.side (F.physicalOrigin c) M.val) z
        ∂(input none).exchangePositionMeasure).toReal| := Finset.sum_congr rfl (fun c _ ↦
          congrArg (fun q : ℝ ↦ |(out c).meanParticles - q|)
            (hPhys _ (measurableSet_localExchangeCell b.side (F.physicalOrigin c) M.val)).symm)
    _ ≤ _ := h

end ExchangeFillingNativeChartFamily

end
end BoseEinstein
