import BoseEinstein.ExchangeFillingManyChartLowerShellSurface
import BoseEinstein.ExchangeFillingManyChartNumberObservable

/-! The lower Gibbs number estimate in the mean-particle units of the actual output Fock arm. -/
namespace BoseEinstein
namespace ExchangeFillingNativeChartFamily

open Filter Set MeasureTheory
open scoped Classical BigOperators ENNReal InnerProductSpace
noncomputable section

open private GibbsProductIndex from BoseEinstein.ExchangeFillingManyChartGibbsSpectrum
open private lintegral_fockPositionMeasure_spectralCount from BoseEinstein.ExchangeFillingManyChartLowerGibbsNumber

variable {C : Type} [Fintype C] [DecidableEq C] [MeasurableSpace C] [MeasurableSingletonClass C]
variable {L M : SideLength} (F : ExchangeFillingNativeChartFamily C L M) (v : Option C → Interaction)
variable (input : ∀ s, FockSpectralTrial (inputSpeciesSide L M s) (v s))

local notation "Ω" => GibbsProductIndex L M v input
local notation "Species" => Option (C × Bool)
local notation "η" => outputSpeciesVolume L M (C := C)

/-- The true native occupation wave of one lower Gibbs input label. -/
def nativeGibbsLowerOccupationsAtLabel (H K r : ℝ) (x : Ω) :
    ExchangeOccupationHilbertSum (I := Fin (nativeGibbsTotalCount L M v input x)) η :=
  let y := nativeGibbsTotalIndexEquiv L M v input x
  F.nativeGibbsOutputOccupations v input (fun _ ↦ F.lowerScreenAngle H K r)
    (fun _ ↦ F.measurable_lowerScreenAngle H K r) (fun _ ↦ F.lowerScreenAngle_physical_zero H K r)
    (fun _ ↦ F.lowerScreenAngle_relabel H K r) y.1 y.2

theorem norm_nativeGibbsLowerOccupationsAtLabel (H K r : ℝ) (x : Ω) :
    ‖F.nativeGibbsLowerOccupationsAtLabel v input H K r x‖ = 1 := by
  let y := nativeGibbsTotalIndexEquiv L M v input x
  have h := F.inner_nativeGibbsOutputOccupations v input (fun _ ↦ F.lowerScreenAngle H K r)
    (fun _ ↦ F.measurable_lowerScreenAngle H K r) (fun _ ↦ F.lowerScreenAngle_physical_zero H K r)
    (fun _ ↦ F.lowerScreenAngle_relabel H K r) y.1 y.2 y.2
  have hNorm := (orthonormal_nativeGibbsTotalWave L M v input y.1).norm_eq_one y.2
  apply (sq_eq_sq₀ (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)).mp
  have hRe := congrArg (RCLike.re (K := ℂ)) h
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq, hNorm] at hRe
  exact hRe

local instance lowerFockMeanOccupationFintype (n : ℕ) : Fintype (ExchangeOccupations Species n) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
/-- The mean-particle observable of the genuine lower live Fock arm is its
actual Gibbs weighted native occupation readout. -/
theorem ofReal_meanParticles_eq_nativeGibbsLowerLiveMean (H K r : ℝ) (c : C) {w : Interaction}
    (out : FockSpectralTrial M w)
    (hNumber : ∀ n, out.numberWeight n = ∑' z : ExchangeMixedArmFiber (nativeGibbsTotalCount L M v input) (some (c, false)) n,
      (∏ s, (input s).fullSpectralWeight (z.val.1 s)) *
        ‖F.nativeGibbsLowerOccupationsAtLabel v input H K r z.val.1 z.val.2‖ ^ 2) :
    ENNReal.ofReal out.meanParticles = F.nativeGibbsLowerLiveMean v input H K r c := by
  let N := nativeGibbsTotalCount L M v input
  let p (x : Ω) := ∏ s, (input s).fullSpectralWeight (x s)
  let W := F.nativeGibbsLowerOccupationsAtLabel v input H K r
  let G (x : Ω) := ∑ q : ExchangeOccupations Species (Fintype.card (Fin (N x))),
    (q.val (some (c, false)) : ℝ) * ‖W x q‖ ^ 2
  have hp (x : Ω) : 0 ≤ p x := Finset.prod_nonneg (fun s _ ↦ (input s).fullSpectralWeight_nonneg _)
  have hW (x : Ω) : ‖W x‖ = 1 := F.norm_nativeGibbsLowerOccupationsAtLabel v input H K r x
  have hMoment := (nativeGibbsTotalCount_hasSum v input).summable
  have hRead : out.meanParticles = ∑' x, p x * G x :=
    exchangeFilling_numberObservable_eq_occupation η N (some (c, false)) p hp W hW out hNumber
      (fun n ↦ (n : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (fun n ↦ (n : ℝ)) (fun _ _ h ↦ Nat.cast_le.mpr h) hMoment
  have hG₀ (x : Ω) : 0 ≤ G x := Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hG (x : Ω) : G x ≤ (N x : ℝ) := by
    have hNorm := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (W x)
    have hMass : (∑ q, ‖W x q‖ ^ 2) = 1 := by
      simpa only [hW, ENNReal.toReal_ofNat, Real.rpow_two, one_pow, tsum_fintype] using hNorm.tsum_eq
    calc
      _ ≤ ∑ q, (N x : ℝ) * ‖W x q‖ ^ 2 := Finset.sum_le_sum (fun q _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Finset.single_le_sum (f := q.val) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (some (c, false)))).trans_eq (q.property.trans (Fintype.card_fin _)))) (sq_nonneg _))
      _ = _ := by rw [← Finset.mul_sum, hMass, mul_one]
  have hSummable := hMoment.of_nonneg_of_le (fun x ↦ mul_nonneg (hp x) (hG₀ x))
    (fun x ↦ mul_le_mul_of_nonneg_left (hG x) (hp x))
  rw [hRead, ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (hp x) (hG₀ x)) hSummable]
  apply tsum_congr
  intro x
  have hCount : ENNReal.ofReal (G x) = F.nativeGibbsLowerLiveCountAt v input H K r c
      (nativeGibbsTotalIndexEquiv L M v input x).1 (nativeGibbsTotalIndexEquiv L M v input x).2 := by
    dsimp only [G, nativeGibbsLowerLiveCountAt, W, nativeGibbsLowerOccupationsAtLabel]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
    exact Finset.sum_congr rfl (fun _ _ ↦ by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast])
  rw [ENNReal.ofReal_mul (hp x), hCount]

set_option backward.isDefEq.respectTransparency false in
private theorem lintegral_fockPositionCount_lt_top {T : SideLength} {w : Interaction}
    (s : FockSpectralTrial T w) (Q : Set (Torus T)) (hQ : MeasurableSet Q) :
    (∫⁻ z, localExchangePositionCount Q z ∂s.exchangePositionMeasure) < ⊤ := by
  have hPoint (z : CoherentPositionConfiguration (Torus T)) : localExchangePositionCount Q z ≤ (z.1 : ℝ≥0∞) := by
    unfold localExchangePositionCount
    calc
      _ ≤ ∑ _ : Fin z.1, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun i _ ↦ by by_cases h : z.2 i ∈ Q <;> simp [h])
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hCol (i : s.FullSpectralIndex) :
      (∫⁻ z, localExchangePositionCount Q z ∂s.fullSpectralPositionLaw i) ≤ (i.1.val : ℝ≥0∞) := by
    let b : Box := ⟨i.1.val, T⟩
    let f := (formEmbedding b w ((s.sector i.1.val i.1.property).state i.2)).val
    let P := (volume : Measure (Configuration b)).withDensity (fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2))
    have hP : P univ = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp f).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
          (Eventually.of_forall (fun _ ↦ sq_nonneg _)), integral_lp_norm_sq]
      have h : ‖f‖ = 1 := (s.sector i.1.val i.1.property).orthonormal_state.norm_eq_one i.2
      norm_num [h]
    change (∫⁻ z, localExchangePositionCount Q z ∂P.map (Sigma.mk i.1.val)) ≤ _
    rw [lintegral_map (measurable_localExchangePositionCount hQ) (measurable_coherentPosition_mk _)]
    calc
      _ ≤ ∫⁻ _ : Configuration b, (i.1.val : ℝ≥0∞) ∂P := lintegral_mono (fun x ↦ hPoint ⟨i.1.val, x⟩)
      _ = _ := by rw [lintegral_const, hP, mul_one]
  rw [lintegral_fockPositionMeasure_spectralCount s Q]
  have hCast (i : s.FullSpectralIndex) : ENNReal.ofReal (s.fullSpectralWeight i) * (i.1.val : ℝ≥0∞) =
      ENNReal.ofReal (s.fullSpectralWeight i * (i.1.val : ℝ)) := by
    rw [ENNReal.ofReal_mul (s.fullSpectralWeight_nonneg i), ENNReal.ofReal_natCast]
  refine (ENNReal.tsum_le_tsum fun i ↦ mul_le_mul_of_nonneg_left (hCol i) zero_le).trans_lt ?_
  simp_rw [hCast]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (s.fullSpectralWeight_nonneg i) (Nat.cast_nonneg _))
    s.fullSpectralWeight_count_hasSum.summable, s.fullSpectralWeight_count_hasSum.tsum_eq]
  exact ENNReal.ofReal_lt_top

set_option maxHeartbeats 1200000 in
/-- The lower live-arm chemical-potential comparison in real mean-particle
units, with a surface error from the chart-sized stationary auxiliary. -/
theorem meanParticles_gap_le_nativeGibbsLowerPhysicalShell_add_surface
    {K A : ℝ} (hK : 0 < K) (hKM : K ≤ M.val) (hF : F.IsCanonicalLower M.val K) (r : ℝ) (c : C)
    (hStat : (input (some c)).translationInvariantSpatialMeans) (hA : 0 ≤ A)
    (hDensity : (input (some c)).meanParticles / M.val ^ 3 ≤ A) {w : Interaction} (out : FockSpectralTrial M w)
    (hNumber : ∀ n, out.numberWeight n = ∑' z : ExchangeMixedArmFiber (nativeGibbsTotalCount L M v input) (some (c, false)) n,
      (∏ s, (input s).fullSpectralWeight (z.val.1 s)) *
        ‖F.nativeGibbsLowerOccupationsAtLabel v input M.val K r z.val.1 z.val.2‖ ^ 2) :
    let P := ∫⁻ z, localExchangePositionCount (localExchangeCell L (F.physicalOrigin c) M.val) z
      ∂(input none).exchangePositionMeasure
    let J := ∫⁻ z, localExchangePositionCount (F.lowerPhysicalShellRegion M.val K c) z ∂(input none).exchangePositionMeasure
    |out.meanParticles - P.toReal| ≤ J.toReal + 378 * A * M.val ^ 2 * K := by
  intro P J
  have hP : P < ⊤ := lintegral_fockPositionCount_lt_top (input none) _ (measurableSet_localExchangeCell L _ _)
  have hJ : J < ⊤ := lintegral_fockPositionCount_lt_top (input none) _ (F.measurableSet_lowerPhysicalShellRegion _ _ _)
  have hM := F.ofReal_meanParticles_eq_nativeGibbsLowerLiveMean v input M.val K r c out hNumber
  have h := F.nativeGibbsLowerLiveMean_numberGap_le_physicalShell_add_surface v input hK hKM hF r c hStat hA hDensity
  dsimp only at h
  rw [← hM] at h
  change ENNReal.ofReal out.meanParticles ≤ P + (J + ENNReal.ofReal _) ∧
    P ≤ ENNReal.ofReal out.meanParticles + (J + ENNReal.ofReal _) at h
  have hNum₀ : 0 ≤ out.meanParticles := tsum_nonneg (fun n ↦ mul_nonneg (out.numberWeight_nonneg n) (Nat.cast_nonneg _))
  have hC₀ : 0 ≤ 378 * A * M.val ^ 2 * K := by positivity
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hP.ne, ENNReal.add_ne_top.mpr ⟨hJ.ne, ENNReal.ofReal_ne_top⟩⟩) h.1
  have h₂ := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.add_ne_top.mpr ⟨hJ.ne, ENNReal.ofReal_ne_top⟩⟩) h.2
  have hJJ : J + ENNReal.ofReal (378 * A * M.val ^ 2 * K) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hJ.ne, ENNReal.ofReal_ne_top⟩
  rw [ENNReal.toReal_ofReal hNum₀, ENNReal.toReal_add hP.ne hJJ,
    ENNReal.toReal_add hJ.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hC₀] at h₁
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hJJ, ENNReal.toReal_add hJ.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hC₀, ENNReal.toReal_ofReal hNum₀] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

end
end ExchangeFillingNativeChartFamily
end BoseEinstein
