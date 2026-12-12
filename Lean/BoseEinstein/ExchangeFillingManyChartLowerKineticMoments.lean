import BoseEinstein.ExchangeFillingManyChartLowerAuxiliaryFock

/-! Finite actual lower Gibbs kinetic means from the original Fock energies and sharp charges. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private lintegral_fockPositionCount_lt_top from BoseEinstein.ExchangeFillingManyChartLowerFockMean

private theorem fullSpectral_weightedEnergy_hasSum {T : SideLength} {v : Interaction}
    (s : FockSpectralTrial T v) (hE : Summable s.weightedSectorEnergy) :
    HasSum (fun i : s.FullSpectralIndex ↦ s.fullSpectralWeight i * quadraticEnergy ⟨i.1.val, T⟩ v
      (hilbertJetEquiv ⟨i.1.val, T⟩ ((s.sector i.1.val i.1.property).state i.2).val))
      (∑' n, s.weightedSectorEnergy n) := by
  have hKeep : Function.support s.weightedSectorEnergy ⊆ Set.range (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ n.val) := by
    intro n hn
    by_cases h : 0 < s.numberWeight n
    · exact ⟨⟨n, h⟩, rfl⟩
    · exact (hn (by simp [FockSpectralTrial.weightedSectorEnergy, h])).elim
  have hOuter : HasSum (fun n : {n : ℕ // 0 < s.numberWeight n} ↦ s.weightedSectorEnergy n.val)
      (∑' n, s.weightedSectorEnergy n) := by
    rw [← Subtype.val_injective.tsum_eq hKeep]
    exact (hE.subtype (fun n ↦ 0 < s.numberWeight n)).hasSum
  refine hasSum_sigma_of_nonneg_rows (fun i ↦ mul_nonneg (s.fullSpectralWeight_nonneg i) (quadraticEnergy_nonneg _ _ _))
    (fun n ↦ ?_) hOuter
  simpa only [FockSpectralTrial.fullSpectralWeight, FockSpectralTrial.weightedSectorEnergy, dite_eq_left n.property,
    SectorSpectralTrial.energy, mul_assoc] using ((s.sector n.val n.property).energy_summable.hasSum.mul_left (s.numberWeight n.val))

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (v : Option C → Interaction)
variable (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "Ω" => GibbsProductIndex L M v input

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The original total directional kinetic mean is finite under the actual input
full-energy assumptions. -/
theorem summable_nativeGibbsInputKinetic (hE : ∀ s, Summable (input s).weightedSectorEnergy) :
    Summable (fun x : Ω ↦ (∏ s, (input s).fullSpectralWeight (x s)) *
      nativeGibbsInputKineticAtSector v input (nativeGibbsTotalIndexEquiv L M v input x).1 (nativeGibbsTotalIndexEquiv L M v input x).2) := by
  let p (x : Ω) := ∏ s, (input s).fullSpectralWeight (x s)
  let k (s : Option C) (a : (input s).FullSpectralIndex) :=
    let b : Box := ⟨a.1.val, inputSpeciesSide L M s⟩
    hilbertJetEquiv b (((input s).sector a.1.val a.1.property).state a.2).val
  let E (s : Option C) (a : (input s).FullSpectralIndex) :=
    quadraticEnergy ⟨a.1.val, inputSpeciesSide L M s⟩ (v s) (k s a)
  have hSum := hasSum_exchangeFillingFiniteProductWeight_mul_sum (fun s ↦ (input s).fullSpectralWeight)
    (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
    E (fun _ _ ↦ quadraticEnergy_nonneg _ _ _) (fun s ↦ ∑' n, (input s).weightedSectorEnergy n)
    (fun s ↦ fullSpectral_weightedEnergy_hasSum (input s) (hE s))
  refine hSum.summable.of_nonneg_of_le (fun x ↦ mul_nonneg (Finset.prod_nonneg (fun s _ ↦ (input s).fullSpectralWeight_nonneg _))
    (Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))) ?_
  intro x
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun s _ ↦ (input s).fullSpectralWeight_nonneg _))
  apply Finset.sum_le_sum
  intro s _
  exact le_add_of_nonneg_right (integral_nonneg (fun z ↦ mul_nonneg (Interaction.pairEnergy_nonneg _ _ _) (sq_nonneg _)))

set_option maxHeartbeats 1500000 in
/-- The exact lower Gibbs-weighted screen and rotation charges form a finite
real series under the original stationary density bounds. -/
theorem summable_nativeGibbsLowerKineticCharge {H K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 8)
    (hStats : ∀ c, (input (some c)).translationInvariantSpatialMeans)
    (A : C → ℝ) (hA : ∀ c, 0 ≤ A c) (hDensity : ∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A c) :
    Summable (fun x : Ω ↦ (∏ s, (input s).fullSpectralWeight (x s)) * (F.nativeGibbsLowerKineticCharge v input H K r x).toReal) := by
  obtain ⟨D, _, R, _, hBound⟩ := F.exists_tsum_nativeGibbsLowerKineticCharge_le v input
  have hTop (c : C) : (∫⁻ z, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K) z
      ∂(input none).exchangePositionMeasure) < ⊤ :=
    lintegral_fockPositionCount_lt_top (input none) _ (measurableSet_exchangeFillingNativeLowerScreenRegion _ _ _)
  have h := hBound hK hF hr hrL hrM hSmall hStats A hA hDensity
  rw [tsum_nativeGibbsTotalCount_eq v input] at h
  have hSumLt := h.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((ENNReal.sum_ne_top.mpr (fun c _ ↦ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hTop c)).ne)).lt_top),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num : (3 : ℝ≥0∞) < ⊤) ENNReal.ofReal_lt_top)⟩)
  have hS := ENNReal.summable_toReal hSumLt.ne
  exact hS.congr fun x ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Finset.prod_nonneg (fun s _ ↦ (input s).fullSpectralWeight_nonneg _))]

/-- The lower arm form realization can use the finite native envelope directly. -/
theorem summable_nativeGibbsLowerKineticEnvelope {H K r : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (hr : 0 < r) (hrL : 6 * r < L.val) (hrM : 6 * r < M.val) (hSmall : 3 * r ≤ K / 8)
    (hStats : ∀ c, (input (some c)).translationInvariantSpatialMeans)
    (A : C → ℝ) (hA : ∀ c, 0 ≤ A c) (hDensity : ∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A c)
    (hE : ∀ s, Summable (input s).weightedSectorEnergy) :
    Summable (fun x : Ω ↦ (∏ s, (input s).fullSpectralWeight (x s)) * F.nativeGibbsLowerKineticEnvelope v input H K r x) := by
  simpa only [nativeGibbsLowerKineticEnvelope, mul_add] using
    (summable_nativeGibbsInputKinetic v input hE).add
      (F.summable_nativeGibbsLowerKineticCharge v input hK hF hr hrL hrM hSmall hStats A hA hDensity)

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
