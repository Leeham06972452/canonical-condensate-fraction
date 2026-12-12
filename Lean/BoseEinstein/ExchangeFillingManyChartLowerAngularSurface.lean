import BoseEinstein.ExchangeFillingManyChartLowerGibbsAngularCollar
import BoseEinstein.ExchangeFillingCombinedCollar

/-! The full lower exchange charge uses one physical screen-collar budget. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "Ω" => GibbsProductIndex L M v input

/-- The sum of the original physical Gibbs populations in the lower
exchange screening collars. -/
def nativeGibbsLowerScreenCollarPopulation (K : ℝ) : ℝ≥0∞ :=
  ∑ c, ∫⁻ z, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) M.val K) z
    ∂(input none).exchangePositionMeasure

set_option maxHeartbeats 1150000 in
omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem lowerRotationRegions_physical_le_screen {K : ℝ} (hK : 0 < K)
    (hF : F.IsCanonicalLower M.val K) (c : C) :
    F.lowerRotationRegions K c none ⊆ exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) M.val K := by
  intro x hx
  let y := localExchangeLift L (F.physicalOrigin c) x
  have h : y ∈ canonicalExchangeCollar M.val K (3 * K) := by
    have ht : y ∈ canonicalExchangeCollar (F.H c) K (3 * K) := hx
    rwa [hF.1 c] at ht
  change y ∈ canonicalExchangeCollar M.val (K / 8) (6 * K)
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain ⟨hlo, hhi⟩ := h.1 i hi
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨i, hi | hi⟩ := h.2
    · exact ⟨i, Or.inl (by linarith)⟩
    · exact ⟨i, Or.inr (by linarith)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
omit [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The physical angular mass is contained in the wider physical screening
collar, and the auxiliary angular mass is a stationary surface term. -/
theorem sum_nativeGibbsLowerRotationCollarPopulation_le {K A : ℝ}
    (hK : 0 < K) (hKM : K ≤ M.val) (hF : F.IsCanonicalLower M.val K)
    (hStats : ∀ c, (input (some c)).translationInvariantSpatialMeans)
    (hA : 0 ≤ A) (hDensity : ∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A) :
    (∑ c, ∑ s, ∫⁻ z, localExchangePositionCount (F.lowerRotationRegions K c s) z ∂(input s).exchangePositionMeasure) ≤
      F.nativeGibbsLowerScreenCollarPopulation v input K + ENNReal.ofReal (378 * A * (Fintype.card C : ℝ) * M.val ^ 2 * K) := by
  let J (c : C) (s : Option C) := ∫⁻ z, localExchangePositionCount (F.lowerRotationRegions K c s) z ∂(input s).exchangePositionMeasure
  let P (c : C) := ∫⁻ z, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) M.val K) z
    ∂(input none).exchangePositionMeasure
  let B : ℝ := 378 * A * M.val ^ 2 * K
  have hPhys (c : C) : J c none ≤ P c := by
    apply lintegral_mono
    intro z
    unfold localExchangePositionCount
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    by_cases h : z.2 i ∈ F.lowerRotationRegions K c none
    · rw [indicator_of_mem h, indicator_of_mem (F.lowerRotationRegions_physical_le_screen hK hF c h)]
    · rw [indicator_of_notMem h]
      exact zero_le
  have hOther (c d : C) (hd : d ≠ c) : J c (some d) = 0 := by
    simp [J, lowerRotationRegions, hd, localExchangePositionCount]
  have hAux (c : C) : J c (some c) ≤ ENNReal.ofReal B := by
    let R := localExchangeLift M (F.auxiliaryOrigin c) ⁻¹' canonicalExchangeCollar M.val K (3 * K)
    have hRegion : exchangeFillingCollarRegion ({()} : Finset Unit) M (fun _ ↦ F.auxiliaryOrigin c) M.val K (3 * K) = R := by
      ext x
      simp [exchangeFillingCollarRegion, R]
    have hR : MeasurableSet R := (measurePreserving_localExchangeLift M (F.auxiliaryOrigin c)).measurable
      (isClosed_canonicalExchangeCollar M.val K (3 * K)).measurableSet
    have hV := volume_real_exchangeFillingCollarRegion_le ({()} : Finset Unit) M 0 (fun _ ↦ F.auxiliaryOrigin c)
      hK hKM hKM hK.le (by linarith : 3 * K ≤ 5 * K)
    simp only [hRegion, Finset.card_singleton, Nat.cast_one, one_mul] at hV
    have hMeasure : (volume : Measure (Torus M)) R ≤ ENNReal.ofReal (378 * (M.val ^ 2 * K)) :=
      (le_of_eq (ENNReal.ofReal_toReal (measure_ne_top volume R)).symm).trans (ENNReal.ofReal_le_ofReal hV)
    have hEq : F.lowerRotationRegions K c (some c) = R := by
      simp only [lowerRotationRegions, ite_true, hF.1 c, R]
    show J c (some c) ≤ _
    unfold J
    rw [hEq, (input (some c)).lintegral_exchangePositionCount_eq (hStats c) hR]
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (hDensity c)) hMeasure).trans_eq (by
      rw [← ENNReal.ofReal_mul hA]
      congr 1
      unfold B
      ring)
  have hPart (c : C) : (∑ s, J c s) ≤ P c + ENNReal.ofReal B := by
    rw [Fintype.sum_option, Finset.sum_eq_single c]
    · exact add_le_add (hPhys c) (hAux c)
    · exact fun d _ hdc ↦ hOther c d hdc
    · simp
  calc
    _ ≤ ∑ c, (P c + ENNReal.ofReal B) := Finset.sum_le_sum (fun c _ ↦ hPart c)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity : ∀ _ : C, _)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      apply congrArg ((∑ c, P c) + ·)
      congr 1
      unfold B
      ring

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
