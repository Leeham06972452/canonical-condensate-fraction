import BoseEinstein.ColdNativeBoundedCutState
import BoseEinstein.ColdCutProbeTiltState

/-! # The negative time-cut Gibbs columns for bounded repulsions -/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

open private canonicalBoundedForm canonicalBoundedForm_jet canonicalBoundedForm_wave
  from BoseEinstein.CanonicalBoundedTranslationCovariance
open private coldCutFieldSum_mem_Icc measurable_coldCutPartial coldCutPartial_sq_le from BoseEinstein.ColdCutProbeEnergy
open private coldCutMultiplier_le_one from BoseEinstein.ColdCutProbeTiltState
open private quadraticEnergy_smul_complex form_norm_sq_le_quadraticEnergy_add_wave from BoseEinstein.ColdNativeBoundedCutState
open private canonicalCutLaw_lintegral_ofReal_eq_bounded_weightedPositionTrace
  from BoseEinstein.ColdNativeBoundedTerminalDiameter

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The squared-probe multiplier has the cold-regime kinetic cost in the
bounded-repulsion canonical eigenbasis. -/
theorem quadraticEnergy_bounded_negativeCut_le (b : Box) (v : BoundedRepulsion)
    (i : BoundedEigenIndex b v) {η : Torus b.side → ℝ} (hm : Measurable η)
    (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
    (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) {z : ℝ} (hz : 0 ≤ z) :
    let u := boundedEigenJet b v i
    let U := multiplyFormJet b (cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z))
      (coldCutMultiplier_memLp b hm hz) (coldCutPartial b η z)
      (coldCutPartial_memLp b hm hη hrange hK₀ hK hz) u
    quadraticEnergy b (.bounded v) U ≤ boundedEigenenergy b v i * ‖U.1‖ ^ 2 +
      (z ^ 2 * K) * ∫ X, cutFieldSum b (fun x ↦ η x ^ 2) X * ‖U.1 X‖ ^ 2 := by
  intro u U
  let c := cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z)
  let S := cutFieldSum b (fun x ↦ η x ^ 2)
  let d := coldCutPartial b η z
  let hc := coldCutMultiplier_memLp b hm hz
  let hd := coldCutPartial_memLp b hm hη hrange hK₀ hK hz
  have hSym (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      c (relabelConfiguration b σ X) = c X := by
    simp only [c, cutFieldMultiplier, cutFieldSum_relabel]
  rw [boundedEigenform_smoothCutoff_energy_eq b v i c hc d hd
    (contDiff_coldCutMultiplier b hη z) (coordinateDerivative_coldCutMultiplier b hη z) hSym]
  apply add_le_add_right
  simp_rw [norm_sq_boundedRealMultiplication_eq_integral]
  have hI (p : Direction b) : Integrable (fun X ↦ d p X ^ 2 * ‖u.1 X‖ ^ 2) :=
    integrable_weighted_norm_sq _ ((measurable_coldCutPartial b hm hη z p).pow_const 2)
      (fun _ ↦ sq_nonneg _) (coldCutPartial_sq_le b hrange hK₀ hK hz p) _
  rw [← integral_finsetSum _ (fun p _ ↦ hI p), ← integral_const_mul]
  have hR : Integrable (fun X ↦ S X * ‖U.1 X‖ ^ 2) :=
    integrable_weighted_norm_sq _ (measurable_cutFieldSum b (hm.pow_const 2))
      (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).1)
      (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).2) _
  refine integral_mono_ae (integrable_finsetSum _ (fun p _ ↦ hI p)) (hR.const_mul _) ?_
  have hUae : U.1 =ᵐ[volume] (fun X ↦ (c X : ℂ) * u.1 X) :=
    boundedRealMultiplication_ae c hc u.1
  filter_upwards [hUae] with X hX
  simp only [← Finset.sum_mul, hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ((z ^ 2 * K) * S X * c X ^ 2) * ‖u.1 X‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (sum_coldCutPartial_sq_le b η hK z X) (sq_nonneg _)
    _ = _ := by ring


section NegativeColumns

variable (b : Box) (v : BoundedRepulsion) (T : Temperature) {η : Torus b.side → ℝ}
  (hm : Measurable η) (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
  (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
  (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) {t : ℝ} (ht : 0 ≤ t)

local notation "Form" => hilbertFormDomain b (Interaction.bounded v)
local notation "J" => formEmbedding b (Interaction.bounded v)
local notation "E" => boundedEigenenergy b v
local notation "P" => boltzmannWeight E T
local notation "Z" => interactionPartitionFunction b (Interaction.bounded v) T
local notation "S" => cutFieldSum b (fun x ↦ η x ^ 2)
local notation "g" => cutFieldMultiplier b (fun x ↦ η x ^ 2) (-t)
local notation "dg" => coldCutPartial b η t
local notation "G" => boundedRealMultiplication g (coldCutMultiplier_memLp b hm ht)

/-- The contractive scalar multiplier acts on the actual bounded-interaction form. -/
def coldBoundedNegativeCutHilbertForm : Form → Form :=
  multiplyHilbertForm b (.bounded v) g (coldCutMultiplier_memLp b hm ht) dg
    (coldCutPartial_memLp b hm hη hrange hK₀ hK ht)
    (contDiff_coldCutMultiplier b hη t)
    (coordinateDerivative_coldCutMultiplier b hη t)
    (fun σ X ↦ by simp only [cutFieldMultiplier, cutFieldSum_relabel])

/-- The Gibbs half-heat columns multiplied by the negative cut weight. -/
def coldBoundedNegativeCutGibbsColumn (i : BoundedEigenIndex b v) : Form :=
  (Real.sqrt (P i) : ℂ) • coldBoundedNegativeCutHilbertForm b v hm hη hrange hK₀ hK ht (canonicalBoundedForm b v i)

local notation "U" => coldBoundedNegativeCutGibbsColumn b v T hm hη hrange hK₀ hK ht

theorem coldBoundedNegativeCutGibbsColumn_wave (i : BoundedEigenIndex b v) :
    (J (U i)).val = (Real.sqrt (P i) : ℂ) • G ((boundedEigenbasis b v i).val) := by
  rw [coldBoundedNegativeCutGibbsColumn, map_smul]
  change _ • (J (coldBoundedNegativeCutHilbertForm b v hm hη hrange hK₀ hK ht (canonicalBoundedForm b v i))).val = _
  simp only [formEmbedding_val, coldBoundedNegativeCutHilbertForm]
  rfl

theorem coldBoundedNegativeCutGibbsColumn_energy_le (i : BoundedEigenIndex b v) :
    let w := (J (U i)).val
    quadraticEnergy b (.bounded v) (hilbertJetEquiv b (U i).val) ≤
      E i * ‖w‖ ^ 2 + (t ^ 2 * K) * ∫ X, S X * ‖w X‖ ^ 2 := by
  let u := coldBoundedNegativeCutHilbertForm b v hm hη hrange hK₀ hK ht (canonicalBoundedForm b v i)
  let w₀ := (J u).val
  have hP : 0 ≤ P i := (boltzmannWeight_pos E T i).le
  dsimp only [coldBoundedNegativeCutGibbsColumn]
  change quadraticEnergy b (.bounded v) (hilbertJetEquiv b ((Real.sqrt (P i) : ℂ) • u.val)) ≤ _
  rw [map_smul, quadraticEnergy_smul_complex, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hP, map_smul]
  change P i * quadraticEnergy b (.bounded v) (hilbertJetEquiv b u.val) ≤
    E i * ‖(Real.sqrt (P i) : ℂ) • w₀‖ ^ 2 +
      (t ^ 2 * K) * ∫ X, S X * ‖((Real.sqrt (P i) : ℂ) • w₀) X‖ ^ 2
  have hInt : (∫ X, S X * ‖((Real.sqrt (P i) : ℂ) • w₀) X‖ ^ 2) =
      P i * ∫ X, S X * ‖w₀ X‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (Real.sqrt (P i) : ℂ) w₀] with X hX
    rw [hX, Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hP]
    ring
  rw [hInt, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hP]
  have hEnergy : quadraticEnergy b (.bounded v) (hilbertJetEquiv b u.val) ≤
      E i * ‖w₀‖ ^ 2 + (t ^ 2 * K) * ∫ X, S X * ‖w₀ X‖ ^ 2 := by
    simp only [w₀, formEmbedding_val, u, coldBoundedNegativeCutHilbertForm]
    exact quadraticEnergy_bounded_negativeCut_le b v i hm hη hrange hK₀ hK ht
  exact (mul_le_mul_of_nonneg_left hEnergy hP).trans_eq (by ring)

private theorem wave_norm_sq_coldBoundedNegativeCutGibbsColumn_le (i : BoundedEigenIndex b v) :
    ‖(J (U i)).val‖ ^ 2 ≤ P i * (1 : ℝ) := by
  rw [coldBoundedNegativeCutGibbsColumn_wave, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (boltzmannWeight_pos E T i).le]
  have hG : ‖G‖ ≤ 1 :=
    norm_boundedRealMultiplication_le _ _ zero_le_one (Eventually.of_forall fun X ↦ by
      rw [abs_of_nonneg (show 0 ≤ g X from Real.exp_nonneg _)]
      exact coldCutMultiplier_le_one b η ht X)
  have hx := ContinuousLinearMap.le_opNorm G (boundedEigenbasis b v i).val
  have hNorm : ‖(boundedEigenbasis b v i).val‖ = 1 := (boundedEigenbasis b v).orthonormal.norm_eq_one i
  rw [hNorm, mul_one] at hx
  exact mul_le_mul_of_nonneg_left (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hx.trans hG) 2)
    (boltzmannWeight_pos E T i).le

private theorem coldBoundedNegativeCutGibbsColumn_position_le (i : BoundedEigenIndex b v) :
    let w := (J (U i)).val
    (∫ X, S X * ‖w X‖ ^ 2) ≤ (b.particles : ℝ) * ‖w‖ ^ 2 := by
  intro w
  have hS := measurable_cutFieldSum b (hm.pow_const 2)
  have hW : Integrable (fun X ↦ ‖w X‖ ^ 2) := (Lp.memLp w).integrable_norm_pow (by norm_num)
  calc
    _ ≤ ∫ X, (b.particles : ℝ) * ‖w X‖ ^ 2 := integral_mono
      (integrable_weighted_norm_sq S hS (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).1)
        (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).2) w) (hW.const_mul b.particles)
      (fun X ↦ mul_le_mul_of_nonneg_right (coldCutFieldSum_mem_Icc b hrange X).2 (sq_nonneg _))
    _ = _ := by rw [integral_const_mul, OAI.IndicatorStrong.norm_sq_integral]

/-- The bounded-sector positive Gibbs columns are square summable in the form norm. -/
theorem summable_coldBoundedNegativeCutGibbsColumn_norm_sq : Summable (fun i ↦ ‖U i‖ ^ 2) := by
  let M := (1 : ℝ)
  let B := t ^ 2 * K * b.particles
  have hZ : 0 < Z := boundedPartitionFunction_pos b v T
  have hE : Summable (fun i ↦ E i * P i) := by
    have h := (summable_gibbsEnergyMoment E T (boundedEigenenergy_nonneg b v) hZ
      (boundedBoltzmannTrace b v (doubleTemperature T)).1).mul_right Z
    exact h.congr fun i ↦ by
      change (E i * (P i / Z)) * Z = _
      rw [mul_assoc, div_mul_cancel₀ _ hZ.ne']
  have hTop : Summable (fun i ↦ M * (E i * P i + (B + 1) * P i)) :=
    (hE.add ((boundedBoltzmannTrace b v T).1.mul_left (B + 1))).mul_left M
  refine hTop.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
  refine (form_norm_sq_le_quadraticEnergy_add_wave b (.bounded v) (U i)).trans ?_
  have hW := wave_norm_sq_coldBoundedNegativeCutGibbsColumn_le b v T hm hη hrange hK₀ hK ht i
  have hPosition := (coldBoundedNegativeCutGibbsColumn_position_le b v T hm hη hrange hK₀ hK ht i).trans
    (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))
  refine (add_le_add (coldBoundedNegativeCutGibbsColumn_energy_le b v T hm hη hrange hK₀ hK ht i) hW).trans ?_
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hW (boundedEigenenergy_nonneg b v i))
    (mul_le_mul_of_nonneg_left hPosition (mul_nonneg (sq_nonneg t) hK₀))) le_rfl).trans_eq (by dsimp [M, B]; ring)

set_option maxHeartbeats 1400000 in
/-- The Gibbs columns read bounded symmetric position observables in the
actual exponentially tilted canonical cut. -/
theorem coldBoundedNegativeCutGibbsColumn_position_hasSum
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T)
    (F : Configuration b → ℝ) (hF : Measurable F) (hF₀ : ∀ X, 0 ≤ F X)
    {C : ℝ} (hC : ∀ X, F X ≤ C)
    :
    HasSum (fun i ↦ ∫ X, F X * ‖(J (U i)).val X‖ ^ 2)
      (interactionPartitionFunction b (.bounded v) T *
        ∫ X, F X * Real.exp (-t * S X) ∂canonicalCutLaw b (.bounded v) T) := by
  let μ := canonicalCutLaw b (.bounded v) T
  let Fg (X : Configuration b) := F X * Real.exp (-t * S X)
  let f (i : BoundedEigenIndex b v) := (boundedEigenbasis b v i).val
  let w (i : BoundedEigenIndex b v) := (J (U i)).val
  let B (i : BoundedEigenIndex b v) := ∫ X, F X * ‖w i X‖ ^ 2
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b (.bounded v) T) :=
    isProbabilityMeasure_canonicalLoopMeasure b (.bounded v) T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  have hS := measurable_cutFieldSum b (hm.pow_const 2)
  have hFg : Measurable Fg := hF.mul (hS.const_mul (-t)).exp
  have hFg₀ (X : Configuration b) : 0 ≤ Fg X := mul_nonneg (hF₀ X) (Real.exp_nonneg _)
  have hFgB (X : Configuration b) : Fg X ≤ C :=
    (mul_le_of_le_one_right (hF₀ X) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (coldCutFieldSum_mem_Icc b hrange X).1))).trans (hC X)
  have hFgI : Integrable Fg μ := by
    refine (integrable_const C).mono' hFg.aestronglyMeasurable ?_
    exact Eventually.of_forall fun X ↦ (Real.norm_of_nonneg (hFg₀ X)).symm ▸ hFgB X
  have hDiag := canonicalCutLaw_lintegral_ofReal_eq_bounded_weightedPositionTrace b v T hZ
    hFg
  have hTerm₀ (i : BoundedEigenIndex b v) : 0 ≤ B i := integral_nonneg fun X ↦ mul_nonneg (hF₀ X) (sq_nonneg _)
  have hTerm (i : BoundedEigenIndex b v) :
      ENNReal.ofReal (B i) = ENNReal.ofReal (P i) *
        ∫⁻ X, ENNReal.ofReal (Fg X) * ENNReal.ofReal (‖f i X‖ ^ 2) := by
    have hW := coldBoundedNegativeCutGibbsColumn_wave b v T hm hη hrange hK₀ hK ht i
    change w i = (Real.sqrt (P i) : ℂ) • G (f i) at hW
    have hPoint : ∀ᵐ X : Configuration b ∂volume,
        F X * ‖w i X‖ ^ 2 = P i * (Fg X * ‖f i X‖ ^ 2) := by
      rw [hW]
      filter_upwards [Lp.coeFn_smul (Real.sqrt (P i) : ℂ) (G (f i)),
        boundedRealMultiplication_ae g (coldCutMultiplier_memLp b hm ht) (f i)] with X hX hgX
      rw [hX, Pi.smul_apply, hgX, norm_smul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (show 0 ≤ g X from Real.exp_nonneg _), Real.sq_sqrt (boltzmannWeight_pos E T i).le,
        cutFieldMultiplier_sq]
      dsimp only [Fg]
      ring
    have hM : Measurable (fun X ↦ ENNReal.ofReal (Fg X) * ENNReal.ofReal (‖f i X‖ ^ 2)) :=
      hFg.ennreal_ofReal.mul (((Lp.stronglyMeasurable (f i)).measurable.norm.pow_const 2).ennreal_ofReal)
    have hBI := integrable_weighted_norm_sq F hF hF₀ hC (w i)
    rw [show B i = _ from rfl, ofReal_integral_eq_lintegral_ofReal hBI
      (Eventually.of_forall fun X ↦ mul_nonneg (hF₀ X) (sq_nonneg _)), ← lintegral_const_mul _ hM]
    apply lintegral_congr_ae
    filter_upwards [hPoint] with X hX
    rw [hX, ENNReal.ofReal_mul (boltzmannWeight_pos E T i).le, ENNReal.ofReal_mul (hFg₀ X)]
  change ENNReal.ofReal Z * (∫⁻ X, ENNReal.ofReal (Fg X) ∂μ) =
    ∑' i, ENNReal.ofReal (P i) * (∫⁻ X, ENNReal.ofReal (Fg X) * ENNReal.ofReal (‖f i X‖ ^ 2)) at hDiag
  simp_rw [← hTerm] at hDiag
  rw [← ofReal_integral_eq_lintegral_ofReal hFgI (Eventually.of_forall hFg₀), ← ENNReal.ofReal_mul hZ.le] at hDiag
  have hFin : (∑' i, ENNReal.ofReal (B i)) ≠ ∞ := hDiag ▸ ENNReal.ofReal_ne_top
  have h := ENNReal.hasSum_toReal hFin
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), ← hDiag,
    ENNReal.toReal_ofReal (mul_nonneg hZ.le (integral_nonneg hFg₀))] at h
  simpa only [ENNReal.toReal_ofReal (hTerm₀ _), B, w, Fg] using h

theorem coldBoundedNegativeCutGibbsColumn_mass_eq (hZ : 0 < interactionPartitionFunction b (.bounded v) T) :
    scatteringTrialSectorMass U = interactionPartitionFunction b (.bounded v) T *
      staticFieldPartitionRatio (canonicalCutLaw b (.bounded v) T) S (-t) := by
  have h := (coldBoundedNegativeCutGibbsColumn_position_hasSum b v T hm hη hrange hK₀ hK ht hZ
    (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)).tsum_eq
  change (∑' i, ‖(J (U i)).val‖ ^ 2) = _
  simpa only [staticFieldPartitionRatio, one_mul,
    ← OAI.IndicatorStrong.norm_sq_integral] using h

theorem coldBoundedNegativeCutGibbsColumn_mass_pos
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T) : 0 < scatteringTrialSectorMass U := by
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b (.bounded v) T) :=
    isProbabilityMeasure_canonicalLoopMeasure b (.bounded v) T hZ
  let _ : IsProbabilityMeasure (canonicalCutLaw b (.bounded v) T) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  rw [coldBoundedNegativeCutGibbsColumn_mass_eq b v T hm hη hrange hK₀ hK ht hZ]
  refine mul_pos hZ (staticFieldPartitionRatio_pos _ (measurable_cutFieldSum b (hm.pow_const 2))
    (C := (b.particles : ℝ)) ?_ (-t))
  intro X
  rw [abs_of_nonneg (coldCutFieldSum_mem_Icc b hrange X).1]
  exact (coldCutFieldSum_mem_Icc b hrange X).2

/-- The physically tilted bounded-repulsion Gibbs state as a spectral trial in
the actual form domain. -/
def coldBoundedNegativeCutGibbsTrial (hZ : 0 < interactionPartitionFunction b (.bounded v) T) :
    SectorSpectralTrial b (.bounded v) :=
  scatteringTrialSectorSpectralTrial U (summable_coldBoundedNegativeCutGibbsColumn_norm_sq b v T hm hη hrange hK₀ hK ht)
    (coldBoundedNegativeCutGibbsColumn_mass_pos b v T hm hη hrange hK₀ hK ht hZ)

/-- Mean unperturbed energy in the coefficient-space Gram state of the
negative cut Gibbs columns. -/
def coldBoundedNegativeCutGibbsBaseline : ℝ :=
  (∑' i, E i * ‖(J (U i)).val‖ ^ 2) / scatteringTrialSectorMass U

set_option maxHeartbeats 950000 in
/-- The negative-cut spectral state pays the local occupation times the
squared-gradient cost above its Gibbs Gram energy. -/
theorem coldBoundedNegativeCutGibbsTrial_energy_le (hZ : 0 < interactionPartitionFunction b (.bounded v) T) :
    (coldBoundedNegativeCutGibbsTrial b v T hm hη hrange hK₀ hK ht hZ).energy ≤
      coldBoundedNegativeCutGibbsBaseline b v T hm hη hrange hK₀ hK ht +
        (t ^ 2 * K) * staticFieldTiltedMean (canonicalCutLaw b (.bounded v) T) S (-t) := by
  let R := scatteringTrialSectorMass U
  let μ := canonicalCutLaw b (.bounded v) T
  let A (i : BoundedEigenIndex b v) := quadraticEnergy b (.bounded v) (hilbertJetEquiv b (U i).val)
  let B (i : BoundedEigenIndex b v) := E i * ‖(J (U i)).val‖ ^ 2
  let F (i : BoundedEigenIndex b v) := ∫ X, S X * ‖(J (U i)).val X‖ ^ 2
  let M := (1 : ℝ)

  have hBS : Summable (fun i ↦ E i * P i) := by
    have h := (summable_gibbsEnergyMoment E T (boundedEigenenergy_nonneg b v) hZ
      (boundedBoltzmannTrace b v (doubleTemperature T)).1).mul_right Z
    exact h.congr fun i ↦ by
      change E i * (P i / Z) * Z = _
      rw [mul_assoc, div_mul_cancel₀ _ hZ.ne']
  have hB : Summable B := (hBS.mul_right M).of_nonneg_of_le
    (fun i ↦ mul_nonneg (boundedEigenenergy_nonneg b v i) (sq_nonneg _)) (fun i ↦ by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (wave_norm_sq_coldBoundedNegativeCutGibbsColumn_le b v T hm hη hrange hK₀ hK ht i)
        (boundedEigenenergy_nonneg b v i))
  let C := t ^ 2 * K * b.particles * M
  have hA : Summable A := (hB.add ((boundedBoltzmannTrace b v T).1.mul_left C)).of_nonneg_of_le
    (fun _ ↦ quadraticEnergy_nonneg b _ _) (fun i ↦ by
      refine (coldBoundedNegativeCutGibbsColumn_energy_le b v T hm hη hrange hK₀ hK ht i).trans ?_
      have hColumn := (coldBoundedNegativeCutGibbsColumn_position_le b v T hm hη hrange hK₀ hK ht i).trans
        (mul_le_mul_of_nonneg_left (wave_norm_sq_coldBoundedNegativeCutGibbsColumn_le b v T hm hη hrange hK₀ hK ht i)
          (Nat.cast_nonneg _))
      exact add_le_add (le_refl _) ((mul_le_mul_of_nonneg_left hColumn (mul_nonneg (sq_nonneg t) hK₀)).trans_eq
        (by dsimp only [C, M]; ring)))
  have hF : HasSum F (Z * ∫ X, S X * Real.exp (-t * S X) ∂μ) :=
    coldBoundedNegativeCutGibbsColumn_position_hasSum b v T hm hη hrange hK₀ hK ht hZ S
      (measurable_cutFieldSum b (hm.pow_const 2)) (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).1)
      (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).2)
  have hComp := hasSum_le (fun i ↦ coldBoundedNegativeCutGibbsColumn_energy_le b v T hm hη hrange hK₀ hK ht i)
    hA.hasSum (hB.hasSum.add (hF.mul_left (t ^ 2 * K)))
  have hR : 0 < R := coldBoundedNegativeCutGibbsColumn_mass_pos b v T hm hη hrange hK₀ hK ht hZ
  have hMass : R = Z * staticFieldPartitionRatio μ S (-t) := coldBoundedNegativeCutGibbsColumn_mass_eq b v T hm hη hrange hK₀ hK ht hZ
  have hMean : (Z * ∫ X, S X * Real.exp (-t * S X) ∂μ) / R = staticFieldTiltedMean μ S (-t) := by
    rw [hMass, mul_div_mul_left _ _ hZ.ne']
    rfl
  rw [coldBoundedNegativeCutGibbsTrial, scatteringTrialSectorSpectralTrial_energy]
  change (∑' i, A i) / R ≤ (∑' i, B i) / R + (t ^ 2 * K) * staticFieldTiltedMean μ S (-t)
  have h := div_le_div_of_nonneg_right hComp hR.le
  rw [add_div, mul_div_assoc, hMean] at h
  exact h

set_option maxHeartbeats 950000 in
/-- The density weight in the positive spectral state is the mean occupation
of the actual physical cut after exponential tilting. -/
theorem coldBoundedNegativeCutGibbsTrial_occupation_hasSum (hZ : 0 < interactionPartitionFunction b (.bounded v) T) :
    let s := coldBoundedNegativeCutGibbsTrial b v T hm hη hrange hK₀ hK ht hZ
    HasSum (fun j ↦ s.weight j * ∫ X, S X * ‖(J (s.state j)).val X‖ ^ 2)
      (staticFieldTiltedMean (canonicalCutLaw b (.bounded v) T) S (-t)) := by
  intro s
  let hU := summable_coldBoundedNegativeCutGibbsColumn_norm_sq b v T hm hη hrange hK₀ hK ht
  let R := scatteringTrialSectorMass U
  let μ := canonicalCutLaw b (.bounded v) T
  let f (X : Configuration b) := Real.sqrt (S X)
  have hmS : Measurable S := measurable_cutFieldSum b (hm.pow_const 2)
  have hf : MemLp (fun X ↦ (f X : ℂ)) ∞ volume := by
    refine memLp_top_of_bound
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hmS)).aestronglyMeasurable
      (Real.sqrt b.particles) (Eventually.of_forall fun X ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (coldCutFieldSum_mem_Icc b hrange X).2
  let A := (boundedRealMultiplication f hf).comp ((bosonicSubmodule b).subtypeL.comp J)
  have hA (u : Form) : ‖A u‖ ^ 2 = ∫ X, S X * ‖(J u).val X‖ ^ 2 := by
    change ‖boundedRealMultiplication f hf (J u).val‖ ^ 2 = _
    rw [norm_sq_boundedRealMultiplication_eq_integral]
    apply integral_congr_ae
    exact Eventually.of_forall (fun X ↦ congrArg (fun y : ℝ ↦ y * ‖(J u).val X‖ ^ 2)
      (Real.sq_sqrt (coldCutFieldSum_mem_Icc b hrange X).1))
  have hColumn := (coldBoundedNegativeCutGibbsColumn_position_hasSum b v T hm hη hrange hK₀ hK ht hZ S hmS
    (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).1) (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).2)
    ).tsum_eq
  have hTrace := (scatteringTrialSynthesis_map_normSq_hasSum J (formEmbedding_injective b (.bounded v))
    (isCompactOperator_formEmbedding b (.bounded v)) U hU A).div_const R
  have hMass : R = Z * staticFieldPartitionRatio μ S (-t) :=
    coldBoundedNegativeCutGibbsColumn_mass_eq b v T hm hη hrange hK₀ hK ht hZ
  have hValue : (∑' i, ‖A (U i)‖ ^ 2) / R = staticFieldTiltedMean μ S (-t) := by
    simp_rw [hA]
    rw [hColumn, hMass, mul_div_mul_left _ _ hZ.ne']
    rfl
  rw [hValue] at hTrace
  refine hTrace.congr_fun (fun j ↦ ?_)
  change (scatteringTrialEigenvalue j / R) * (∫ X, S X * ‖(J (s.state j)).val X‖ ^ 2) =
    (scatteringTrialEigenvalue j * ‖A (s.state j)‖ ^ 2) / R
  rw [hA, div_mul_eq_mul_div]

end NegativeColumns

end
end BoseEinstein
