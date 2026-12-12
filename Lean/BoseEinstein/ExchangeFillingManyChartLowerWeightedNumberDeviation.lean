import BoseEinstein.ExchangeFillingManyChartLowerPureNumberDeviation
import BoseEinstein.ExchangeFillingManyChartLowerCenteredAverage

/-! Measured absolute physical number deviation of the actual lower family. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private gibbsInputCounts gibbsInputJets gibbsInputJets_norm tsum_productWeights_oneCoordinate
  from BoseEinstein.ExchangeFillingManyChartLowerGibbsScreen
open private lintegral_fockPositionCount_lt_top from BoseEinstein.ExchangeFillingManyChartLowerFockMean

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M)
variable (v : Option C → Interaction) (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "S" => Option (C × Bool)
local notation "Ω" => GibbsProductIndex L M v input
local notation "Occ[" N "]" => ExchangeOccupations S (Fintype.card (Fin N))
local instance lowerOutputNumberDeviationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1950000 in
/-- The actual lower Fock-sector absolute deviation about its original
canonical physical number is bounded by the original physical chart count
plus the mean of every independent auxiliary input. -/
theorem tsum_nativeGibbsLower_physicalNumberDeviation_le (H K r : ℝ) (j : ℕ)
    (hFixed : ∀ x : Ω, (x none).1.val = j) {w : Interaction} (out : FockSpectralTrial L w)
    (hNumber : ∀ n, out.numberWeight n = F.nativeGibbsLowerArmNumberMass v input H K r none n) :
    (∑' n, out.numberWeight n * |(n : ℝ) - j|) ≤
      (∫⁻ z, localExchangePositionCount F.physicalChartUnion z ∂(input none).exchangePositionMeasure).toReal +
        ∑ c, (input (some c)).meanParticles := by
  let N := nativeGibbsTotalCount L M v input
  let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r
  let p (x : Ω) := ∏ s, (input s).fullSpectralWeight (x s)
  let D (x : Ω) := ∑ k : Occ[N x], |(k.val none : ℝ) - j| * ‖W x k‖ ^ 2
  let A (x : Ω) := ∑ c : C, ((x (some c)).1.val : ℝ)
  let g := localExchangePositionCount F.physicalChartUnion
  let X := ∫⁻ z, g z ∂(input none).exchangePositionMeasure
  have hp₀ (x : Ω) : 0 ≤ p x := Finset.prod_nonneg (fun z _ ↦ (input z).fullSpectralWeight_nonneg _)
  have hp : HasSum p 1 := hasSum_exchangeFillingFiniteProductWeight _
    (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
  have hN := nativeGibbsTotalCount_hasSum v input
  have hW := F.norm_nativeGibbsLowerOccupationsAtLabel v input H K r
  have hB {m n : ℕ} (h : n ≤ m) : |(n : ℝ) - j| ≤ (m : ℝ) + j := by
    have h' : (n : ℝ) ≤ m := Nat.cast_le.mpr h
    exact abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n],
      by linarith only [h', Nat.cast_nonneg (α := ℝ) j]⟩
  have hMoment : Summable (fun x ↦ p x * ((N x : ℝ) + j)) := by
    simpa only [mul_add] using hN.summable.add (hp.summable.mul_right (j : ℝ))
  have hFiber (n : ℕ) := (hNumber n).trans (F.nativeGibbsLowerArmNumberMass_eq_fiber v input H K r none n)
  have hObs : (∑' n, out.numberWeight n * |(n : ℝ) - j|) = ∑' x, p x * D x :=
    exchangeFilling_numberObservable_eq_occupation (outputSpeciesVolume L M) N none p hp₀ W hW out hFiber
      (fun n ↦ |(n : ℝ) - j|) (fun _ ↦ abs_nonneg _) (fun m ↦ (m : ℝ) + j) (fun _ _ ↦ hB) hMoment
  have hMass (x : Ω) : (∑ k : Occ[N x], ‖W x k‖ ^ 2) = 1 := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (W x)
    have hw : ‖W x‖ = 1 := hW x
    simpa only [hw, ENNReal.toReal_ofNat, Real.rpow_two, one_pow, tsum_fintype] using h.tsum_eq
  have hD₀ (x : Ω) : 0 ≤ D x := Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hD : Summable (fun x ↦ p x * D x) := hMoment.of_nonneg_of_le
    (fun x ↦ mul_nonneg (hp₀ x) (hD₀ x)) (fun x ↦ mul_le_mul_of_nonneg_left (by
      calc
        _ ≤ ∑ k : Occ[N x], ((N x : ℝ) + j) * ‖W x k‖ ^ 2 := by
          refine Finset.sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_right (hB ?_) (sq_nonneg _))
          exact (Finset.single_le_sum (f := k.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ none)).trans_eq
            (k.property.trans (Fintype.card_fin _))
        _ = _ := by rw [← Finset.mul_sum, hMass x, mul_one]) (hp₀ x))
  have hg : Measurable g := measurable_localExchangePositionCount F.measurableSet_physicalChartUnion
  have hX : X ≠ ⊤ := (lintegral_fockPositionCount_lt_top (input none) F.physicalChartUnion
    F.measurableSet_physicalChartUnion).ne
  have hPhysical (x : Ω) : ENNReal.ofReal (D x) ≤
      (∫⁻ z, g z ∂(input none).fullSpectralPositionLaw (x none)) + ENNReal.ofReal (A x) := by
    let y := nativeGibbsTotalIndexEquiv L M v input x
    let q := gibbsInputCounts v input x
    let U := gibbsInputJets v input x
    have h := F.ofReal_nativeGibbsLowerPurePhysicalNumberDeviation_le v input H K r y.1 y.2
    let G : Configuration (inputSpeciesBox L M q none) → CoherentPositionConfiguration (Torus L) :=
      @Sigma.mk ℕ (fun n ↦ Fin n → Torus L) (q none)
    have hMeasure : (inputJetPositionLaw L M q none (U none)).map G = (input none).fullSpectralPositionLaw (x none) := rfl
    have hCast : ENNReal.ofReal (A x) = ∑ c : C, (q (some c) : ℝ≥0∞) := by
      simp only [A, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rfl
    have hMap : (∫⁻ z, g z ∂(input none).fullSpectralPositionLaw (x none)) =
        ∫⁻ z, g (G z) ∂inputJetPositionLaw L M q none (U none) :=
      (congrArg (fun ν : Measure (CoherentPositionConfiguration (Torus L)) ↦ ∫⁻ z, g z ∂ν) hMeasure).symm.trans
        (lintegral_map hg (measurable_coherentPosition_mk (q none)))
    rw [hCast, hMap]
    change ENNReal.ofReal (∑ k : Occ[N x], |(k.val none : ℝ) - j| *
      ‖F.nativeGibbsLowerOccupationsAtSector v input H K r y.1 y.2 k‖ ^ 2) ≤ _
    rw [show j = q none from (hFixed x).symm]
    exact h
  have hWeightedPhysical : (∑' x : Ω, ENNReal.ofReal (p x) * ∫⁻ z, g z ∂(input none).fullSpectralPositionLaw (x none)) = X := by
    let T (i : (input none).FullSpectralIndex) := ∫⁻ z, g z ∂(input none).fullSpectralPositionLaw i
    change (∑' x : Ω, ENNReal.ofReal (p x) * T (x none)) = X
    rw [tsum_productWeights_oneCoordinate (fun s ↦ (input s).fullSpectralWeight)
      (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum) none T]
    let : Countable (input none).FullSpectralIndex := (input none).countable_fullSpectralIndex
    unfold X T
    rw [(input none).exchangePositionMeasure_eq_fullSpectralPositionLaw, lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, smul_eq_mul]
  let B (s : Option C) (i : (input s).FullSpectralIndex) := if s = none then 0 else (i.1.val : ℝ)
  have hAuxSum (s : Option C) :
      HasSum (fun i ↦ (input s).fullSpectralWeight i * B s i) (if s = none then 0 else (input s).meanParticles) := by
    cases s
    · simpa only [B, ite_eq_left rfl, ite_true, mul_zero] using (hasSum_zero : HasSum (fun _ : (input none).FullSpectralIndex ↦ (0 : ℝ)) 0)
    · simpa only [B, Option.some_ne_none, ite_false] using (input (some ‹C›)).fullSpectralWeight_count_hasSum
  have hAux₀ (x : Ω) : 0 ≤ A x := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  have hAux : HasSum (fun x ↦ p x * A x) (∑ c, (input (some c)).meanParticles) := by
    have h := hasSum_exchangeFillingFiniteProductWeight_mul_sum (fun s ↦ (input s).fullSpectralWeight)
      (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
      B (fun s i ↦ by cases s <;> simp [B]) _ hAuxSum
    simpa only [p, A, B, Fintype.sum_option, ite_eq_left rfl, ite_true, Option.some_ne_none, ite_false, zero_add] using h
  have hRhs : 0 ≤ ∑ c, (input (some c)).meanParticles := by
    exact hAux.nonneg (fun x ↦ mul_nonneg (hp₀ x) (hAux₀ x))
  have hBound : ENNReal.ofReal (∑' x, p x * D x) ≤ X + ENNReal.ofReal (∑ c, (input (some c)).meanParticles) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (hp₀ x) (hD₀ x)) hD]
    simp_rw [ENNReal.ofReal_mul (hp₀ _)]
    calc
      _ ≤ ∑' x, ENNReal.ofReal (p x) * ((∫⁻ z, g z ∂(input none).fullSpectralPositionLaw (x none)) + ENNReal.ofReal (A x)) :=
        ENNReal.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (hPhysical x) zero_le)
      _ = _ := by
        simp_rw [mul_add, ← ENNReal.ofReal_mul (hp₀ _)]
        rw [ENNReal.tsum_add, hWeightedPhysical, ← ENNReal.ofReal_tsum_of_nonneg
          (fun x ↦ mul_nonneg (hp₀ x) (hAux₀ x)) hAux.summable, hAux.tsum_eq]
  rw [hObs]
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hRhs)).mp
    (hBound.trans_eq (by rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hRhs, ENNReal.ofReal_toReal hX]))

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
