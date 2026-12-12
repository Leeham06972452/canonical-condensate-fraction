import BoseEinstein.ExchangeFillingManyChartLowerInputShell
import BoseEinstein.ExchangeFillingManyChartLowerGibbsScreen
import BoseEinstein.ExchangeFillingManyChartOutputSpectrum

/-! The genuine lower auxiliary particle mean and its original Gibbs shell error. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped Classical BigOperators ENNReal
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private tsum_productWeights_oneCoordinate from BoseEinstein.ExchangeFillingManyChartLowerGibbsScreen

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (v : Option C → Interaction)
variable (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "Ω" => GibbsProductIndex L M v input
local notation "S" => Option (C × Bool)
local notation "Src[" n "]" => NativeGibbsTotalIndex L M v input n
local instance lowerGibbsNumberOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations S n) := Fintype.ofFinite _

/-- The number in the live auxiliary arm of one genuine lower output occupation wave. -/
def nativeGibbsLowerLiveCountAt (H K r : ℝ) (c : C) (n : ℕ) (x : Src[n]) : ℝ≥0∞ :=
  let W := F.nativeGibbsOutputOccupations v input (fun _ ↦ F.lowerScreenAngle H K r)
    (fun _ ↦ F.measurable_lowerScreenAngle H K r) (fun _ ↦ F.lowerScreenAngle_physical_zero H K r)
    (fun _ ↦ F.lowerScreenAngle_relabel H K r) n x
  ∑ q : ExchangeOccupations S (Fintype.card (Fin n)),
    (q.val (some (c, false)) : ℝ≥0∞) * ENNReal.ofReal (‖W q‖ ^ 2)

/-- The true Gibbs mean of the live auxiliary number for one chart. -/
def nativeGibbsLowerLiveMean (H K r : ℝ) (c : C) : ℝ≥0∞ :=
  ∑' x : Ω, ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s)) *
    F.nativeGibbsLowerLiveCountAt v input H K r c
      (nativeGibbsTotalIndexEquiv L M v input x).1 (nativeGibbsTotalIndexEquiv L M v input x).2

set_option backward.isDefEq.respectTransparency false in
omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem lintegral_gibbsSectorInput_positionCount {n : ℕ} (x : Src[n]) (s : Option C)
    (Q : Set (Torus (inputSpeciesSide L M s))) (hQ : MeasurableSet Q) :
    let k := x.1.val
    let U := nativeGibbsSectorJet L M v input k x.2
    (∫⁻ z : Configuration (inputSpeciesBox L M k s), localExchangePositionCount Q ⟨k s, z⟩
      ∂inputJetPositionLaw L M k s (U s)) =
      ∫⁻ z, localExchangePositionCount Q z
        ∂(input s).fullSpectralPositionLaw ⟨⟨k s, (x.2 s).1⟩, (x.2 s).2⟩ := by
  intro k U
  let f : Configuration (inputSpeciesBox L M k s) → CoherentPositionConfiguration (Torus (inputSpeciesSide L M s)) :=
    @Sigma.mk ℕ (fun p ↦ Fin p → Torus (inputSpeciesSide L M s)) (k s)
  have hf : Measurable f := measurable_coherentPosition_mk (k s)
  have hLaw : (inputJetPositionLaw L M k s (U s)).map f =
    (input s).fullSpectralPositionLaw ⟨⟨k s, (x.2 s).1⟩, (x.2 s).2⟩ := rfl
  rw [← hLaw, lintegral_map (measurable_localExchangePositionCount hQ) hf]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem nativeGibbsLowerLiveCountAt_numberGap {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (r : ℝ) (c : C) (n : ℕ) (x : Src[n]) :
    let k := x.1.val
    let U := nativeGibbsSectorJet L M v input k x.2
    let A := F.nativeGibbsLowerLiveCountAt v input H K r c n x
    let Q := localExchangeCell L (F.physicalOrigin c) H
    let P := ∫⁻ X : Configuration (inputSpeciesBox L M k none), localExchangePositionCount Q ⟨k none, X⟩
      ∂inputJetPositionLaw L M k none (U none)
    let J := (∫⁻ X : Configuration (inputSpeciesBox L M k none), localExchangePositionCount (F.lowerPhysicalShellRegion H K c)
      ⟨k none, X⟩ ∂inputJetPositionLaw L M k none (U none)) +
      ∫⁻ X : Configuration (inputSpeciesBox L M k (some c)), localExchangePositionCount (F.lowerAuxiliaryShellRegion H K c)
        ⟨k (some c), X⟩ ∂inputJetPositionLaw L M k (some c) (U (some c))
    A ≤ P + J ∧ P ≤ A + J := by
  cases n with
  | zero =>
    intro k U A Q P J
    have hk (s : Option C) : k s = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact x.1.property ▸ Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
    have hA : A = 0 := by
      apply Finset.sum_eq_zero
      intro q _
      have hq : q.val (some (c, false)) = 0 := by
        apply Nat.eq_zero_of_le_zero
        have h := Finset.single_le_sum (f := q.val) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (some (c, false)))
        simpa only [q.property, Fintype.card_fin] using h
      simp [hq]
    have hP : P = 0 := by
      have hPoint (X : Configuration (inputSpeciesBox L M k none)) : localExchangePositionCount Q ⟨k none, X⟩ = 0 := by
        unfold localExchangePositionCount
        let : IsEmpty (Fin (k none)) := by rw [hk none]; infer_instance
        simp only [Finset.sum_of_isEmpty]
      simp only [P, hPoint, lintegral_zero]
    simp only [hA, hP, zero_add, zero_le, and_self]
  | succ m =>
    intro k U A Q P J
    have hBos (s : Option C) : IsBosonic (inputSpeciesBox L M k s) (U s).1 :=
      (nativeGibbsSectorJet_mem_formDomain L M v input k x.2 s).2
    have hNorm (s : Option C) : ‖(U s).1‖ = 1 :=
      ((input s).sector (k s) (x.2 s).1).orthonormal_state.norm_eq_one (x.2 s).2
    exact F.lowerProduct_occupation_liveNumberGap_le_inputShell k (nativeGibbsLabelEquiv (m + 1) x.1) U hBos hNorm hK hF r c

set_option backward.isDefEq.respectTransparency false in
private theorem lintegral_fockPositionMeasure_spectralCount {T : SideLength} {w : Interaction}
    (s : FockSpectralTrial T w) (Q : Set (Torus T)) :
    (∫⁻ z, localExchangePositionCount Q z ∂s.exchangePositionMeasure) =
      ∑' i : s.FullSpectralIndex, ENNReal.ofReal (s.fullSpectralWeight i) *
        ∫⁻ z, localExchangePositionCount Q z ∂s.fullSpectralPositionLaw i := by
  rw [s.exchangePositionMeasure_eq_fullSpectralPositionLaw, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, smul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1550000 in
/-- The actual lower exchanged live-arm Gibbs number differs from the original
physical chart count by at most the original two-sided Gibbs shell populations. -/
theorem nativeGibbsLowerLiveMean_numberGap_le_shell {H K : ℝ} (hK : 0 < K) (hF : F.IsCanonicalLower H K)
    (r : ℝ) (c : C) :
    let A := F.nativeGibbsLowerLiveMean v input H K r c
    let P := ∫⁻ z, localExchangePositionCount (localExchangeCell L (F.physicalOrigin c) H) z
      ∂(input none).exchangePositionMeasure
    let J := (∫⁻ z, localExchangePositionCount (F.lowerPhysicalShellRegion H K c) z ∂(input none).exchangePositionMeasure) +
      ∫⁻ z, localExchangePositionCount (F.lowerAuxiliaryShellRegion H K c) z ∂(input (some c)).exchangePositionMeasure
    A ≤ P + J ∧ P ≤ A + J := by
  intro A P J
  let W (x : Ω) := ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s))
  let a (x : Ω) := F.nativeGibbsLowerLiveCountAt v input H K r c (nativeGibbsTotalIndexEquiv L M v input x).1
    (nativeGibbsTotalIndexEquiv L M v input x).2
  let Q := localExchangeCell L (F.physicalOrigin c) H
  let R := F.lowerPhysicalShellRegion H K c
  let Ra := F.lowerAuxiliaryShellRegion H K c
  let p (x : Ω) := ∫⁻ z, localExchangePositionCount Q z ∂(input none).fullSpectralPositionLaw (x none)
  let jP (x : Ω) := ∫⁻ z, localExchangePositionCount R z ∂(input none).fullSpectralPositionLaw (x none)
  let jA (x : Ω) := ∫⁻ z, localExchangePositionCount Ra z ∂(input (some c)).fullSpectralPositionLaw (x (some c))
  have hPure (x : Ω) : a x ≤ p x + (jP x + jA x) ∧ p x ≤ a x + (jP x + jA x) := by
    let y := nativeGibbsTotalIndexEquiv L M v input x
    have h := F.nativeGibbsLowerLiveCountAt_numberGap v input hK hF r c y.1 y.2
    dsimp only at h
    rw [lintegral_gibbsSectorInput_positionCount v input y.2 none Q (measurableSet_localExchangeCell L _ H),
      lintegral_gibbsSectorInput_positionCount v input y.2 none R (F.measurableSet_lowerPhysicalShellRegion H K c),
      lintegral_gibbsSectorInput_positionCount v input y.2 (some c) Ra (F.measurableSet_lowerAuxiliaryShellRegion H K c)] at h
    exact h
  have hMean (s : Option C) (U : Set (Torus (inputSpeciesSide L M s))) :
      (∑' x : Ω, W x * ∫⁻ z, localExchangePositionCount U z ∂(input s).fullSpectralPositionLaw (x s)) =
        ∫⁻ z, localExchangePositionCount U z ∂(input s).exchangePositionMeasure := by
    exact (tsum_productWeights_oneCoordinate (fun s ↦ (input s).fullSpectralWeight)
      (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum) s
      (fun i ↦ ∫⁻ z, localExchangePositionCount U z ∂(input s).fullSpectralPositionLaw i)).trans
        (lintegral_fockPositionMeasure_spectralCount (input s) U).symm
  have hp : ∑' x : Ω, W x * p x = P := hMean none Q
  have hjP : ∑' x : Ω, W x * jP x = ∫⁻ z, localExchangePositionCount R z ∂(input none).exchangePositionMeasure := hMean none R
  have hjA : ∑' x : Ω, W x * jA x = ∫⁻ z, localExchangePositionCount Ra z ∂(input (some c)).exchangePositionMeasure := hMean (some c) Ra
  have ha : ∑' x : Ω, W x * a x = A := rfl
  have h₁ := ENNReal.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (hPure x).1 (zero_le : 0 ≤ W x))
  have h₂ := ENNReal.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (hPure x).2 (zero_le : 0 ≤ W x))
  simp only [mul_add, ENNReal.tsum_add, ha, hp, hjP, hjA] at h₁ h₂
  exact ⟨h₁, h₂⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
