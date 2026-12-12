import BoseEinstein.ExchangeFillingNativeManyChartLowerGradientBound
import BoseEinstein.ExchangeFillingFockSpectralPositionLaw
import BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
import BoseEinstein.ExchangeFillingManyChartInputEntropy
import BoseEinstein.ExchangeFillingManyChartInputMoments
import BoseEinstein.ExchangeFillingNativeManyChartKineticCharges

/-! The actual lower screening charge in the independent interacting Fock product. -/

namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators
noncomputable section

open private piWeight_splitAt from BoseEinstein.ExchangeFillingManyChartInputEntropy
open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum

private theorem tsum_productWeights_oneCoordinate {S : Type*} [Fintype S] {I : S → Type*}
    (w : ∀ s, I s → ℝ) (hw : ∀ s i, 0 ≤ w s i) (hW : ∀ s, HasSum (w s) 1)
    (s : S) (g : I s → ℝ≥0∞) :
    (∑' x : ∀ s, I s, ENNReal.ofReal (∏ s, w s (x s)) * g (x s)) =
      ∑' a : I s, ENNReal.ofReal (w s a) * g a := by
  let R := {t : S // t ≠ s}
  let W (z : ∀ t : R, I t.val) := ∏ t : R, w t.val (z t)
  have hRem : HasSum W 1 := hasSum_exchangeFillingFiniteProductWeight (fun t : R ↦ w t.val)
    (fun t ↦ hw t.val) (fun t ↦ hW t.val)
  have hRem' : ∑' z, ENNReal.ofReal (W z) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Finset.prod_nonneg (fun _ _ ↦ hw _ _))
      hRem.summable, hRem.tsum_eq, ENNReal.ofReal_one]
  rw [← (Equiv.piSplitAt s I).symm.tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro i
  calc
    _ = ∑' z, (ENNReal.ofReal (w s i) * g i) * ENNReal.ofReal (W z) := by
      apply tsum_congr
      intro z
      have hi : (Equiv.piSplitAt s I).symm (i, z) s = i := by simp
      simp only [piWeight_splitAt w s (i, z), hi, ENNReal.ofReal_mul (hw s i), W]
      ac_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left, hRem', mul_one]

private theorem tsum_productWeights_twoCoordinates {S : Type*} [Fintype S] {I : S → Type*}
    (w : ∀ s, I s → ℝ) (hw : ∀ s i, 0 ≤ w s i) (hW : ∀ s, HasSum (w s) 1)
    (s t : S) (hst : t ≠ s) (g : I s → I t → ℝ≥0∞) :
    (∑' x : ∀ s, I s, ENNReal.ofReal (∏ s, w s (x s)) * g (x s) (x t)) =
      ∑' a : I s, ∑' b : I t, ENNReal.ofReal (w s a) * ENNReal.ofReal (w t b) * g a b := by
  let R := {r : S // r ≠ s}
  let t' : R := ⟨t, hst⟩
  rw [← (Equiv.piSplitAt s I).symm.tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro i
  calc
    _ = ENNReal.ofReal (w s i) * ∑' z : ∀ r : R, I r.val, ENNReal.ofReal (∏ r : R, w r.val (z r)) * g i (z t') := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      have hi : (Equiv.piSplitAt s I).symm (i, z) s = i := by simp
      have hJ : (Equiv.piSplitAt s I).symm (i, z) t = z t' := by simp [Equiv.piSplitAt_symm_apply, hst, t']
      rw [piWeight_splitAt w s (i, z), hi, hJ, ENNReal.ofReal_mul (hw s i), mul_assoc]
    _ = _ := by
      rw [tsum_productWeights_oneCoordinate (fun r : R ↦ w r.val) (fun r ↦ hw r.val) (fun r ↦ hW r.val) t' (g i),
        ← ENNReal.tsum_mul_left]
      exact tsum_congr (fun a ↦ (mul_assoc _ _ _).symm)

private theorem FockSpectralTrial.lintegral_fullSpectralPositionLaw_prod {L M : SideLength} {v w : Interaction}
    (P : FockSpectralTrial L v) (Q : FockSpectralTrial M w)
    (g : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M) → ℝ≥0∞) :
    (∫⁻ z, g z ∂(P.exchangePositionMeasure.prod Q.exchangePositionMeasure)) =
      ∑' a : P.FullSpectralIndex, ∑' b : Q.FullSpectralIndex,
        ENNReal.ofReal (P.fullSpectralWeight a) * ENNReal.ofReal (Q.fullSpectralWeight b) *
          ∫⁻ z, g z ∂((P.fullSpectralPositionLaw a).prod (Q.fullSpectralPositionLaw b)) := by
  let : Countable Q.FullSpectralIndex := Q.countable_fullSpectralIndex
  rw [P.exchangePositionMeasure_eq_fullSpectralPositionLaw, Q.exchangePositionMeasure_eq_fullSpectralPositionLaw]
  let : IsProbabilityMeasure (Measure.sum (fun b : Q.FullSpectralIndex ↦ ENNReal.ofReal (Q.fullSpectralWeight b) •
      Q.fullSpectralPositionLaw b)) := by rw [← Q.exchangePositionMeasure_eq_fullSpectralPositionLaw]; infer_instance
  rw [Measure.prod_sum_left, lintegral_sum_measure]
  apply tsum_congr
  intro a
  rw [Measure.prod_sum_right, lintegral_sum_measure]
  apply tsum_congr
  intro b
  rw [Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul, mul_assoc]

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (v : Option C → Interaction)
variable (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "Ω" => GibbsProductIndex L M v input
local notation "X" => ExchangeFillingManyChartInputPoint C L M

private abbrev gibbsInputCounts (x : Ω) := nativeGibbsSpeciesCounts L M v input x

private def gibbsInputJets (x : Ω) : ∀ s, Jet (inputSpeciesBox L M (gibbsInputCounts v input x) s) :=
  nativeGibbsSectorJet L M v input (gibbsInputCounts v input x) (fun s ↦ ⟨(x s).1.property, (x s).2⟩)

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem gibbsInputJets_bosonic (x : Ω) (s : Option C) :
    IsBosonic (inputSpeciesBox L M (gibbsInputCounts v input x) s) (gibbsInputJets v input x s).1 :=
  (nativeGibbsSectorJet_mem_formDomain L M v input _ _ s).2

omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem gibbsInputJets_norm (x : Ω) (s : Option C) : ‖(gibbsInputJets v input x s).1‖ = 1 :=
  ((input s).sector (x s).1.val (x s).1.property).orthonormal_state.norm_eq_one (x s).2

/-- The exact physical-only screening gradient on one actual full spectral input.
The vacuum automatically contributes zero because its label set is empty. -/
def nativeGibbsLowerScreenCharge (H K r : ℝ) (x : Ω) : ℝ≥0∞ :=
  let k := gibbsInputCounts v input x
  let N := nativeGibbsTotalCount L M v input x
  let E := nativeGibbsLabelEquiv N ⟨k, rfl⟩
  let U := (symmetricProductJetAt L M k E (gibbsInputJets v input x)).1
  ∫⁻ z, ENNReal.ofReal (manyChartScreenGradient (F.lowerScreenAngle H K r) z) * ENNReal.ofReal (‖U z‖ ^ 2)
    ∂(Measure.pi (fun _ : Fin N ↦ inputVolume C L M))

/-- The normalized input in the screening charge is the exact wave used by the
canonical simultaneous Gibbs exchange after regrouping by number. -/
theorem nativeGibbsLowerScreenCharge_eq_totalWave (H K r : ℝ) (x : Ω) :
    let j := nativeGibbsTotalIndexEquiv L M v input x
    F.nativeGibbsLowerScreenCharge v input H K r x =
      ∫⁻ z, ENNReal.ofReal (manyChartScreenGradient (F.lowerScreenAngle H K r) z) *
        ENNReal.ofReal (‖nativeGibbsTotalWave L M v input j.1 j.2 z‖ ^ 2)
        ∂(Measure.pi (fun _ : Fin j.1 ↦ inputVolume C L M)) := rfl

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
/-- The actual incident total-number first moment is the sum of the original
Fock particle means of all its independent factors. -/
theorem nativeGibbsTotalCount_hasSum :
    HasSum (fun x : Ω ↦ (∏ s, (input s).fullSpectralWeight (x s)) * (nativeGibbsTotalCount L M v input x : ℝ))
      (∑ s, (input s).meanParticles) := by
  have h := hasSum_exchangeFillingFiniteProductWeight_mul_sum (fun s ↦ (input s).fullSpectralWeight)
    (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
    (fun _ i ↦ (i.1.val : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) (fun s ↦ (input s).meanParticles)
    (fun s ↦ (input s).fullSpectralWeight_count_hasSum)
  simpa only [nativeGibbsTotalCount, nativeGibbsSpeciesCounts, Nat.cast_sum] using h

omit [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem tsum_nativeGibbsTotalCount_eq :
    (∑' x : Ω, ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s)) * (nativeGibbsTotalCount L M v input x : ℝ≥0∞)) =
      ENNReal.ofReal (∑ s, (input s).meanParticles) := by
  let w (x : Ω) := ∏ s, (input s).fullSpectralWeight (x s)
  have hw (x : Ω) : 0 ≤ w x := Finset.prod_nonneg (fun s _ ↦ (input s).fullSpectralWeight_nonneg _)
  have hEach (x : Ω) : ENNReal.ofReal (w x) * (nativeGibbsTotalCount L M v input x : ℝ≥0∞) =
      ENNReal.ofReal (w x * (nativeGibbsTotalCount L M v input x : ℝ)) := by
    rw [ENNReal.ofReal_mul (hw x), ENNReal.ofReal_natCast]
  change (∑' x : Ω, ENNReal.ofReal (w x) * (nativeGibbsTotalCount L M v input x : ℝ≥0∞)) = _
  simp_rw [hEach]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (hw x) (Nat.cast_nonneg _))
    (nativeGibbsTotalCount_hasSum v input).summable, (nativeGibbsTotalCount_hasSum v input).tsum_eq]

set_option backward.isDefEq.respectTransparency false in
omit [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C] in
private theorem lintegral_gibbsInputJet_pair (x : Ω) (c : C)
    (g : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M) → ℝ≥0∞)
    (hg : Measurable g) :
    let k := gibbsInputCounts v input x
    let U := gibbsInputJets v input x
    (∫⁻ xy : Configuration (inputSpeciesBox L M k none) × Configuration (inputSpeciesBox L M k (some c)),
      g (⟨k none, xy.1⟩, ⟨k (some c), xy.2⟩)
      ∂((inputJetPositionLaw L M k none (U none)).prod (inputJetPositionLaw L M k (some c) (U (some c))))) =
      ∫⁻ z, g z ∂(((input none).fullSpectralPositionLaw (x none)).prod ((input (some c)).fullSpectralPositionLaw (x (some c)))) := by
  intro k U
  let P := inputJetPositionLaw L M k none (U none)
  let Q := inputJetPositionLaw L M k (some c) (U (some c))
  let : IsProbabilityMeasure P := isProbabilityMeasure_inputJetPositionLaw L M k none _ (gibbsInputJets_norm v input x none)
  let : IsProbabilityMeasure Q := isProbabilityMeasure_inputJetPositionLaw L M k (some c) _ (gibbsInputJets_norm v input x (some c))
  let fP : Configuration (inputSpeciesBox L M k none) → CoherentPositionConfiguration (Torus L) :=
    @Sigma.mk ℕ (fun n ↦ Fin n → Torus L) (k none)
  let fQ : Configuration (inputSpeciesBox L M k (some c)) → CoherentPositionConfiguration (Torus M) :=
    @Sigma.mk ℕ (fun n ↦ Fin n → Torus M) (k (some c))
  have hfP : Measurable fP := measurable_coherentPosition_mk _
  have hfQ : Measurable fQ := measurable_coherentPosition_mk _
  have hP : P.map fP = (input none).fullSpectralPositionLaw (x none) := rfl
  have hQ : Q.map fQ = (input (some c)).fullSpectralPositionLaw (x (some c)) := rfl
  change (∫⁻ xy, g (Prod.map fP fQ xy) ∂(P.prod Q)) = _
  rw [← hP, ← hQ, Measure.map_prod_map P Q hfP hfQ]
  exact (lintegral_map hg (hfP.prodMap hfQ)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem nativeGibbsLowerScreenCharge_le (D : ℝ) {H K r : ℝ}
    (hPoint : ∀ (c : C) (z : CoherentPositionConfiguration (Torus L) × CoherentPositionConfiguration (Torus M)),
      ENNReal.ofReal (exchangeFillingNativeCrossScreenGradient (F.physicalOrigin c) (F.auxiliaryOrigin c)
        r (canonicalExchangeLowerScreen H K) z.1 z.2) ≤ ENNReal.ofReal (D / r ^ 2) * F.lowerScreenCollision H K r c z)
    (hK : 0 < K) (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val) (x : Ω) :
    F.nativeGibbsLowerScreenCharge v input H K r x ≤
      ∑ c, ENNReal.ofReal (D / r ^ 2) * ∫⁻ z, F.lowerScreenCollision H K r c z
        ∂(((input none).fullSpectralPositionLaw (x none)).prod ((input (some c)).fullSpectralPositionLaw (x (some c)))) := by
  let k := gibbsInputCounts v input x
  let U := gibbsInputJets v input x
  have hp (N : ℕ) (E : (Σ s, Fin (k s)) ≃ Fin N) :
      (∫⁻ z, ENNReal.ofReal (manyChartScreenGradient (F.lowerScreenAngle H K r) z) *
        ENNReal.ofReal (‖(symmetricProductJetAt L M k E U).1 z‖ ^ 2)
          ∂(Measure.pi (fun _ : Fin N ↦ inputVolume C L M))) ≤
        ∑ c, ENNReal.ofReal (D / r ^ 2) * ∫⁻ z, F.lowerScreenCollision H K r c z
          ∂(((input none).fullSpectralPositionLaw (x none)).prod ((input (some c)).fullSpectralPositionLaw (x (some c)))) := by
    cases N with
    | zero => simp [manyChartScreenGradient]
    | succ m =>
      refine (F.lintegral_lowerScreenGradient_le_collisions_of_pointwise k D hPoint E U
        (gibbsInputJets_bosonic v input x) (gibbsInputJets_norm v input x) hK hF hr hrL).trans_eq ?_
      exact Finset.sum_congr rfl (fun c _ ↦ congrArg (ENNReal.ofReal (D / r ^ 2) * ·)
        (lintegral_gibbsInputJet_pair v input x c (F.lowerScreenCollision H K r c) (F.measurable_lowerScreenCollision H K r c)))
  exact hp _ (nativeGibbsLabelEquiv _ ⟨k, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1650000 in
/-- In the actual stationary lower Fock Gibbs product, the mean charge on the
physical-only screen is bounded by the radius times the incident collar populations. -/
theorem exists_tsum_nativeGibbsLowerScreenCharge_le :
    ∃ D > (0 : ℝ), ∀ {H K r : ℝ}, 0 < K → F.IsCanonicalLower H K → 0 < r →
      6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 8 →
      (∀ c, (input (some c)).translationInvariantSpatialMeans) →
      ∀ A : C → ℝ, (∀ c, 0 ≤ A c) → (∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A c) →
      (∑' x : Ω, ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s)) * F.nativeGibbsLowerScreenCharge v input H K r x) ≤
        ENNReal.ofReal (D * r) * ∑ c, ENNReal.ofReal (A c) *
          ∫⁻ z, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K) z
            ∂(input none).exchangePositionMeasure := by
  obtain ⟨D, hD, hDPoint⟩ := exists_lowerCrossGradient_le_lowerScreenCollision (C := C)
  refine ⟨108 * Real.pi * D, by positivity, fun {H K r} hK hF hr hrL hrM hSmall hStats A hA hDen ↦ ?_⟩
  let P := input none
  let Q (c : C) := input (some c)
  let g (c : C) := F.lowerScreenCollision H K r c
  let J (c : C) (i : P.FullSpectralIndex) (a : (Q c).FullSpectralIndex) :=
    ∫⁻ z, g c z ∂((P.fullSpectralPositionLaw i).prod ((Q c).fullSpectralPositionLaw a))
  let W (x : Ω) := ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s))
  let B := ENNReal.ofReal (D / r ^ 2)
  have hL (c : C) : H ≤ L.val := hF.1 c ▸ F.physicalFits c
  have hM (c : C) : H ≤ M.val := hF.1 c ▸ F.auxiliaryFits c
  have hPure (x : Ω) : F.nativeGibbsLowerScreenCharge v input H K r x ≤ ∑ c, B * J c (x none) (x (some c)) :=
    F.nativeGibbsLowerScreenCharge_le v input D
      (fun c ↦ hDPoint L M F c (hL c) (hM c) hK hr hrL hrM hSmall) hK hF hr hrL x
  have hMix (c : C) : (∑' x : Ω, W x * J c (x none) (x (some c))) =
      ∫⁻ z, g c z ∂(P.exchangePositionMeasure.prod (Q c).exchangePositionMeasure) := by
    rw [tsum_productWeights_twoCoordinates (fun s ↦ (input s).fullSpectralWeight)
      (fun s ↦ (input s).fullSpectralWeight_nonneg) (fun s ↦ (input s).fullSpectralWeight_hasSum)
      none (some c) (by simp) (J c)]
    exact (FockSpectralTrial.lintegral_fullSpectralPositionLaw_prod P (Q c) (g c)).symm
  calc
    _ ≤ ∑' x : Ω, W x * ∑ c, B * J c (x none) (x (some c)) :=
      ENNReal.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (hPure x) zero_le)
    _ = ∑ c, B * ∫⁻ z, g c z ∂(P.exchangePositionMeasure.prod (Q c).exchangePositionMeasure) := by
      simp only [Finset.mul_sum]
      rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro c _
      simp_rw [show ∀ x : Ω, W x * (B * J c (x none) (x (some c))) =
        B * (W x * J c (x none) (x (some c))) from fun _ ↦ by ac_rfl]
      rw [ENNReal.tsum_mul_left, hMix c]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro c _
      have hCollision := F.lintegral_lowerScreenCollision_le_stationary (H := H) (K := K) P.exchangePositionMeasure c
        (Q c) (hStats c) hr (hDen c)
      let Z := ∫⁻ x, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K) x
        ∂P.exchangePositionMeasure
      calc
        _ ≤ B * ((ENNReal.ofReal (A c) * ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3)) * Z) :=
          mul_le_mul_of_nonneg_left hCollision zero_le
        _ = _ := by
          have hFactor : D / r ^ 2 * (4 * Real.pi * (3 * r) ^ 3) = (108 * Real.pi * D) * r := by field_simp; ring
          change ENNReal.ofReal (D / r ^ 2) * ((ENNReal.ofReal (A c) * ENNReal.ofReal (4 * Real.pi * (3 * r) ^ 3)) * Z) =
            ENNReal.ofReal ((108 * Real.pi * D) * r) * (ENNReal.ofReal (A c) * Z)
          rw [show ∀ d a f z : ℝ≥0∞, d * ((a * f) * z) = (d * f) * (a * z) from fun _ _ _ _ ↦ by ac_rfl,
            ← ENNReal.ofReal_mul (by positivity), hFactor]

/-- The native lower directional kinetic increment on an input wave in any number sector. -/
def nativeLowerKineticChargeAt (H K r : ℝ) : ∀ n : ℕ,
    Lp ℂ 2 (Measure.pi (fun _ : Fin n ↦ inputVolume C L M)) → ℝ≥0∞
  | 0, _ => 0
  | m + 1, U => ∑ q : Fin (m + 1) × Fin 3, ∫⁻ z,
      F.kineticWeight (F.lowerScreenAngle H K r) q z * ENNReal.ofReal (‖U z‖ ^ 2)
        ∂(Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M))

/-- In every occupied lower sector the measured charge is the original real form increment. -/
theorem nativeLowerKineticChargeAt_succ_eq_ofReal {m : ℕ} {H K r : ℝ} (hK : 0 < K)
    (hF : F.IsCanonicalLower H K) (hr : 0 < r) (hrL : 6 * r < L.val)
    (U : Lp ℂ 2 (Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M))) :
    F.nativeLowerKineticChargeAt H K r (m + 1) U =
      ENNReal.ofReal (∑ q : Fin (m + 1) × Fin 3, ∫ x,
        (F.kineticWeight (F.lowerScreenAngle H K r) q x).toReal * ‖U x‖ ^ 2
        ∂(Measure.pi (fun _ : Fin (m + 1) ↦ inputVolume C L M))) := by
  obtain ⟨B, hB, hBound⟩ := F.exists_kineticWeight_lowerScreenAngle_bound (m := m) hK hF hr hrL
  exact (F.ofReal_sum_integral_kineticWeight_eq (F.lowerScreenAngle H K r) (F.measurable_lowerScreenAngle H K r)
    (fun a i j ↦ F.inputDirectionallyDifferentiable_lowerScreenAngle hK hF hr hrL i a j) B hB hBound U).symm

/-- The full native kinetic increment on one original independent Gibbs label. -/
def nativeGibbsLowerKineticCharge (H K r : ℝ) (x : Ω) : ℝ≥0∞ :=
  let k := gibbsInputCounts v input x
  let N := nativeGibbsTotalCount L M v input x
  let E := nativeGibbsLabelEquiv N ⟨k, rfl⟩
  let U := (symmetricProductJetAt L M k E (gibbsInputJets v input x)).1
  F.nativeLowerKineticChargeAt H K r N U

theorem nativeGibbsLowerKineticCharge_eq_totalWave (H K r : ℝ) (x : Ω) :
    let j := nativeGibbsTotalIndexEquiv L M v input x
    F.nativeGibbsLowerKineticCharge v input H K r x =
      F.nativeLowerKineticChargeAt H K r j.1 (nativeGibbsTotalWave L M v input j.1 j.2) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The full lower kinetic increment on the actual stationary interacting
Gibbs product has an `O(r)` screening term and an inverse-square angular term. -/
theorem exists_tsum_nativeGibbsLowerKineticCharge_le :
    ∃ D > (0 : ℝ), ∃ R > (0 : ℝ), ∀ {H K r : ℝ}, 0 < K → F.IsCanonicalLower H K → 0 < r →
      6 * r < L.val → 6 * r < M.val → 3 * r ≤ K / 8 →
      (∀ c, (input (some c)).translationInvariantSpatialMeans) →
      ∀ A : C → ℝ, (∀ c, 0 ≤ A c) → (∀ c, (input (some c)).meanParticles / M.val ^ 3 ≤ A c) →
      (∑' x : Ω, ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s)) * F.nativeGibbsLowerKineticCharge v input H K r x) ≤
        ENNReal.ofReal (D * r) * (∑ c, ENNReal.ofReal (A c) *
          ∫⁻ z, localExchangePositionCount (exchangeFillingNativeLowerScreenRegion (F.physicalOrigin c) H K) z
            ∂(input none).exchangePositionMeasure) +
        ENNReal.ofReal ((R / (2 * K)) ^ 2) * (3 * ∑' x : Ω,
          ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s)) * (nativeGibbsTotalCount L M v input x : ℝ≥0∞)) := by
  obtain ⟨D, hD, hScreen⟩ := F.exists_tsum_nativeGibbsLowerScreenCharge_le v input
  obtain ⟨R, hR, hRot⟩ := F.exists_sum_lintegral_kineticWeight_le_screenGradient_add_count
  refine ⟨D, hD, R, hR, fun {H K r} hK hF hr hrL hrM hSmall hStats A hA hDen ↦ ?_⟩
  let W (x : Ω) := ENNReal.ofReal (∏ s, (input s).fullSpectralWeight (x s))
  let T (x : Ω) := F.nativeGibbsLowerKineticCharge v input H K r x
  let S (x : Ω) := F.nativeGibbsLowerScreenCharge v input H K r x
  let N (x : Ω) := (nativeGibbsTotalCount L M v input x : ℝ≥0∞)
  let B := ENNReal.ofReal ((R / (2 * K)) ^ 2)
  have hφ (c : C) : F.angle c = canonicalExchangeRotationAngle (F.H c) K (3 * K) := by
    rw [hF.1 c]
    exact hF.2 c
  have hBound (n : ℕ) (U : Lp ℂ 2 (Measure.pi (fun _ : Fin n ↦ inputVolume C L M))) (hNorm : ‖U‖ = 1) :
      F.nativeLowerKineticChargeAt H K r n U ≤
        (∫⁻ z, ENNReal.ofReal (manyChartScreenGradient (F.lowerScreenAngle H K r) z) *
          ENNReal.ofReal (‖U z‖ ^ 2) ∂(Measure.pi (fun _ : Fin n ↦ inputVolume C L M))) + B * (3 * (n : ℝ≥0∞)) := by
    cases n with
    | zero => simp [nativeLowerKineticChargeAt]
    | succ m =>
      simpa only [show 3 * K - K = 2 * K by ring, nativeLowerKineticChargeAt, B] using
        hRot hK (by linarith : K < 3 * K) hφ (F.lowerScreenAngle H K r) (F.measurable_lowerScreenAngle H K r)
          (fun a i j ↦ F.inputDirectionallyDifferentiable_lowerScreenAngle hK hF hr hrL i a j) U hNorm
  have hPure (x : Ω) : T x ≤ S x + B * (3 * N x) := by
    let k := gibbsInputCounts v input x
    let n := nativeGibbsTotalCount L M v input x
    let E := nativeGibbsLabelEquiv n ⟨k, rfl⟩
    let U := (symmetricProductJetAt L M k E (gibbsInputJets v input x)).1
    have hNorm : ‖U‖ = 1 := by
      rw [norm_symmetricProductJetAt_wave L M k E _ (gibbsInputJets_bosonic v input x)]
      exact Finset.prod_eq_one (fun t _ ↦ gibbsInputJets_norm v input x t)
    exact hBound n U hNorm
  calc
    _ ≤ ∑' x : Ω, W x * (S x + B * (3 * N x)) :=
      ENNReal.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_left (hPure x) zero_le)
    _ = (∑' x : Ω, W x * S x) + B * (3 * ∑' x, W x * N x) := by
      simp only [mul_add, ENNReal.tsum_add]
      congr 1
      simp_rw [show ∀ x : Ω, W x * (B * (3 * N x)) = B * (3 * (W x * N x)) from fun _ ↦ by ac_rfl,
        ENNReal.tsum_mul_left]
    _ ≤ _ := add_le_add (hScreen hK hF hr hrL hrM hSmall hStats A hA hDen) le_rfl

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
