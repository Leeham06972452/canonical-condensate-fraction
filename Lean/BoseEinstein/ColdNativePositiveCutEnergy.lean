import BoseEinstein.ColdCutProbeTiltState
import BoseEinstein.CanonicalColdDiagonalTrace

/-! # Energy cost of the positive physical time-cut tilt -/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal

open private coldCutFieldSum_mem_Icc measurable_coldCutPartial from BoseEinstein.ColdCutProbeEnergy
open private hardSphereForm_norm_sq_eq_energy_add_wave from BoseEinstein.ColdCutProbeTiltState

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable (b : Box) {η : Torus b.side → ℝ} (hm : Measurable η)
  (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
  (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
  (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) {t : ℝ} (ht : 0 ≤ t)

local notation "S" => cutFieldSum b (fun x ↦ η x ^ 2)
local notation "g" => cutFieldMultiplier b (fun x ↦ η x ^ 2) t
local notation "dg" => coldCutPartial b η (-t)

include hrange ht in
private theorem coldPositiveCutMultiplier_le (X : Configuration b) :
    g X ≤ Real.exp (t * b.particles / 2) := by
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (coldCutFieldSum_mem_Icc b hrange X).2 ht) (by norm_num))

include hm hrange ht in
theorem coldPositiveCutMultiplier_memLp : MemLp (fun X ↦ (g X : ℂ)) ∞ volume :=
  cutFieldMultiplier_memLp b (hm.pow_const 2) (C := 1)
    (fun x ↦ pow_le_one₀ (hrange x).1 (hrange x).2) ht

include hrange hK₀ hK ht in
private theorem coldPositiveCutPartial_sq_le (p : Direction b) (X : Configuration b) :
    dg p X ^ 2 ≤ (t ^ 2 * K) * b.particles * Real.exp (t * b.particles / 2) ^ 2 := by
  have hSum := sum_coldCutPartial_sq_le b η hK (-t) X
  rw [neg_sq, neg_neg] at hSum
  have hSingle : dg p X ^ 2 ≤ ∑ i, dg i X ^ 2 :=
    Finset.single_le_sum (f := fun i : Direction b ↦ dg i X ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
  refine hSingle.trans (hSum.trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (coldCutFieldSum_mem_Icc b hrange X).2 (by positivity))
    (pow_le_pow_left₀ (Real.exp_nonneg _) (coldPositiveCutMultiplier_le b hrange ht X) 2)
    (sq_nonneg _) (by positivity)

include hm hη hrange hK₀ hK ht in
theorem coldPositiveCutPartial_memLp (p : Direction b) : MemLp (fun X ↦ (dg p X : ℂ)) ∞ volume := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
    (measurable_coldCutPartial b hm hη (-t) p)).aestronglyMeasurable
    (Real.sqrt ((t ^ 2 * K) * b.particles * Real.exp (t * b.particles / 2) ^ 2))
    (Eventually.of_forall fun X ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
  exact coldPositiveCutPartial_sq_le b hrange hK₀ hK ht p X

/-- In each hard-sphere eigenform the positive cut gains the same local
gradient cost as the negative cutoff. The cost uses the tilted density. -/
theorem quadraticEnergy_hardSphere_positiveCut_le
    (a : {a : ℝ // 0 < a}) (i : HardSphereEigenIndex b a) :
    let u := hilbertJetEquiv b (hardSphereEigenform b a i).val
    let U := multiplyFormJet b g (coldPositiveCutMultiplier_memLp b hm hrange ht) dg
      (coldPositiveCutPartial_memLp b hm hη hrange hK₀ hK ht) u
    quadraticEnergy b (.hardSphere a) U ≤ hardSphereEigenenergy b a i * ‖U.1‖ ^ 2 +
      (t ^ 2 * K) * ∫ X, S X * ‖U.1 X‖ ^ 2 := by
  intro u U
  let hg := coldPositiveCutMultiplier_memLp b hm hrange ht
  let hd := coldPositiveCutPartial_memLp b hm hη hrange hK₀ hK ht
  have hSym (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
      g (relabelConfiguration b σ X) = g X := by simp only [cutFieldMultiplier, cutFieldSum_relabel]
  have hSmooth : ContDiff ℝ smoothOrder (fun X : LiftedConfiguration b ↦ (g (projectConfiguration b X) : ℂ)) := by
    simpa only [neg_neg] using contDiff_coldCutMultiplier b hη (-t)
  have hDeriv (p : Direction b) (X : Configuration b) :
      coordinateDerivative b (fun x ↦ (g x : ℂ)) p X = (dg p X : ℂ) := by
    simpa only [neg_neg] using coordinateDerivative_coldCutMultiplier b hη (-t) p X
  rw [hardSphereEigenform_smoothCutoff_energy_eq b a i g hg dg hd hSmooth hDeriv hSym]
  apply add_le_add_right
  simp_rw [norm_sq_boundedRealMultiplication_eq_integral]
  have hI (p : Direction b) : Integrable (fun X ↦ dg p X ^ 2 * ‖u.1 X‖ ^ 2) :=
    integrable_weighted_norm_sq _ ((measurable_coldCutPartial b hm hη (-t) p).pow_const 2)
      (fun _ ↦ sq_nonneg _) (coldPositiveCutPartial_sq_le b hrange hK₀ hK ht p) _
  rw [← integral_finsetSum _ (fun p _ ↦ hI p), ← integral_const_mul]
  have hR : Integrable (fun X ↦ S X * ‖U.1 X‖ ^ 2) :=
    integrable_weighted_norm_sq _ (measurable_cutFieldSum b (hm.pow_const 2))
      (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).1)
      (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).2) _
  refine integral_mono_ae (integrable_finsetSum _ (fun p _ ↦ hI p)) (hR.const_mul _) ?_
  have hWave : U.1 =ᵐ[volume] (fun X ↦ (g X : ℂ) * u.1 X) :=
    boundedRealMultiplication_ae _ hg u.1
  filter_upwards [hWave] with X hX
  simp only [← Finset.sum_mul, hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ((t ^ 2 * K) * S X * g X ^ 2) * ‖u.1 X‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [neg_sq, neg_neg] using sum_coldCutPartial_sq_le b η hK (-t) X
    _ = _ := by ring

section GibbsColumns

variable (a : {a : ℝ // 0 < a}) (T : Temperature)

local notation "Form" => hilbertFormDomain b (Interaction.hardSphere a)
local notation "J" => formEmbedding b (Interaction.hardSphere a)
local notation "E" => hardSphereEigenenergy b a
local notation "P" => boltzmannWeight E T
local notation "G" => boundedRealMultiplication g (coldPositiveCutMultiplier_memLp b hm hrange ht)

/-- The smooth positive multiplier acts in the actual hard-sphere form domain. -/
def coldPositiveCutHilbertForm : Form → Form :=
  multiplyHilbertForm b (.hardSphere a) g (coldPositiveCutMultiplier_memLp b hm hrange ht) dg
    (coldPositiveCutPartial_memLp b hm hη hrange hK₀ hK ht)
    (by simpa only [neg_neg] using contDiff_coldCutMultiplier b hη (-t))
    (by simpa only [neg_neg] using coordinateDerivative_coldCutMultiplier b hη (-t))
    (fun σ X ↦ by simp only [cutFieldMultiplier, cutFieldSum_relabel])

/-- Columns of the product of the positive cut multiplier and the square
root of the physical unnormalized Gibbs operator. -/
def coldPositiveCutGibbsColumn (i : HardSphereEigenIndex b a) : Form :=
  (Real.sqrt (P i) : ℂ) • coldPositiveCutHilbertForm b hm hη hrange hK₀ hK ht a (hardSphereEigenform b a i)

local notation "U" => coldPositiveCutGibbsColumn b hm hη hrange hK₀ hK ht a T

theorem coldPositiveCutGibbsColumn_wave (i : HardSphereEigenIndex b a) :
    (J (U i)).val = (Real.sqrt (P i) : ℂ) • G ((hardSphereEigenbasis b a i).val.val) := by
  rw [coldPositiveCutGibbsColumn, map_smul]
  change _ • (J (coldPositiveCutHilbertForm b hm hη hrange hK₀ hK ht a (hardSphereEigenform b a i))).val = _
  simp only [formEmbedding_val, coldPositiveCutHilbertForm]
  change _ • G (hilbertJetEquiv b (hardSphereEigenform b a i).val).1 = _
  rw [← hardSphereEigenJet, hardSphereEigenJet_fst]
  rfl

theorem coldPositiveCutGibbsColumn_energy_le (i : HardSphereEigenIndex b a) :
    let w := (J (U i)).val
    quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (U i).val) ≤
      E i * ‖w‖ ^ 2 + (t ^ 2 * K) * ∫ X, S X * ‖w X‖ ^ 2 := by
  let u := coldPositiveCutHilbertForm b hm hη hrange hK₀ hK ht a (hardSphereEigenform b a i)
  let w₀ := (J u).val
  have hP : 0 ≤ P i := (boltzmannWeight_pos E T i).le
  have hScale (x : Form) :
      quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (((Real.sqrt (P i) : ℂ) • x).val)) =
        P i * quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b x.val) := by
    rw [← sub_eq_of_eq_add (hardSphereForm_norm_sq_eq_energy_add_wave b a _),
      ← sub_eq_of_eq_add (hardSphereForm_norm_sq_eq_energy_add_wave b a x), map_smul]
    change ‖(Real.sqrt (P i) : ℂ) • x‖ ^ 2 - ‖(Real.sqrt (P i) : ℂ) • (J x).val‖ ^ 2 = _
    simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hP, mul_sub]
  dsimp only [coldPositiveCutGibbsColumn]
  change quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (((Real.sqrt (P i) : ℂ) • u).val)) ≤ _
  rw [hScale, map_smul]
  change P i * quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val) ≤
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
  have hEnergy : quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val) ≤
      E i * ‖w₀‖ ^ 2 + (t ^ 2 * K) * ∫ X, S X * ‖w₀ X‖ ^ 2 := by
    simp only [w₀, formEmbedding_val, u, coldPositiveCutHilbertForm]
    exact quadraticEnergy_hardSphere_positiveCut_le b hm hη hrange hK₀ hK ht a i
  exact (mul_le_mul_of_nonneg_left hEnergy hP).trans_eq (by ring)

private theorem wave_norm_sq_coldPositiveCutGibbsColumn_le (i : HardSphereEigenIndex b a) :
    ‖(J (U i)).val‖ ^ 2 ≤ P i * Real.exp (t * b.particles / 2) ^ 2 := by
  rw [coldPositiveCutGibbsColumn_wave, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (boltzmannWeight_pos E T i).le]
  have hG : ‖G‖ ≤ Real.exp (t * b.particles / 2) :=
    norm_boundedRealMultiplication_le _ _ (Real.exp_nonneg _) (Eventually.of_forall fun X ↦ by
      rw [abs_of_nonneg (show 0 ≤ g X from Real.exp_nonneg _)]
      exact coldPositiveCutMultiplier_le b hrange ht X)
  have hx := ContinuousLinearMap.le_opNorm G (hardSphereEigenbasis b a i).val.val
  have hNorm : ‖(hardSphereEigenbasis b a i).val.val‖ = 1 := (hardSphereEigenbasis b a).orthonormal.norm_eq_one i
  rw [hNorm, mul_one] at hx
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx.trans hG) 2)
    (boltzmannWeight_pos E T i).le

private theorem coldPositiveCutGibbsColumn_position_le (i : HardSphereEigenIndex b a) :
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

/-- The physical tilted columns remain square summable in the form norm. -/
theorem summable_coldPositiveCutGibbsColumn_norm_sq
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    Summable (fun i ↦ ‖U i‖ ^ 2) := by
  let M := Real.exp (t * b.particles / 2) ^ 2
  let B := t ^ 2 * K * b.particles
  have hE : Summable (fun i ↦ E i * P i) := by
    have h := (summable_gibbsEnergyMoment E T (hardSphereEigenenergy_nonneg b a) hZ
      (hardSphereBoltzmannTrace b a (doubleTemperature T)).1).mul_right (interactionPartitionFunction b (.hardSphere a) T)
    exact h.congr fun i ↦ by
      change (E i * (P i / interactionPartitionFunction b (.hardSphere a) T)) * _ = _
      rw [mul_assoc, div_mul_cancel₀ _ hZ.ne']
  have hTop : Summable (fun i ↦ M * (E i * P i + (B + 1) * P i)) :=
    (hE.add ((hardSphereBoltzmannTrace b a T).1.mul_left (B + 1))).mul_left M
  refine hTop.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
  rw [hardSphereForm_norm_sq_eq_energy_add_wave]
  have hW := wave_norm_sq_coldPositiveCutGibbsColumn_le b hm hη hrange hK₀ hK ht a T i
  have hPosition := (coldPositiveCutGibbsColumn_position_le b hm hη hrange hK₀ hK ht a T i).trans
    (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))
  refine (add_le_add (coldPositiveCutGibbsColumn_energy_le b hm hη hrange hK₀ hK ht a T i) hW).trans ?_
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hW (hardSphereEigenenergy_nonneg b a i))
    (mul_le_mul_of_nonneg_left hPosition (mul_nonneg (sq_nonneg t) hK₀))) le_rfl).trans_eq (by dsimp [M, B]; ring)

set_option maxHeartbeats 1400000 in
/-- The Gibbs columns read bounded symmetric position observables in the
actual exponentially tilted canonical cut. -/
theorem coldPositiveCutGibbsColumn_position_hasSum
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (F : Configuration b → ℝ) (hF : Measurable F) (hF₀ : ∀ X, 0 ≤ F X)
    {C : ℝ} (hC : ∀ X, F X ≤ C)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, F (relabelConfiguration b σ X) = F X) :
    HasSum (fun i ↦ ∫ X, F X * ‖(J (U i)).val X‖ ^ 2)
      (interactionPartitionFunction b (.hardSphere a) T *
        ∫ X, F X * Real.exp (t * S X) ∂canonicalCutLaw b (.hardSphere a) T) := by
  let μ := canonicalCutLaw b (.hardSphere a) T
  let Z := interactionPartitionFunction b (.hardSphere a) T
  let Fg (X : Configuration b) := F X * Real.exp (t * S X)
  let f (i : HardSphereEigenIndex b a) := (hardSphereEigenbasis b a i).val.val
  let w (i : HardSphereEigenIndex b a) := (J (U i)).val
  let B (i : HardSphereEigenIndex b a) := ∫ X, F X * ‖w i X‖ ^ 2
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b (.hardSphere a) T) :=
    isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  have hS := measurable_cutFieldSum b (hm.pow_const 2)
  have hFg : Measurable Fg := hF.mul (hS.const_mul t).exp
  have hFg₀ (X : Configuration b) : 0 ≤ Fg X := mul_nonneg (hF₀ X) (Real.exp_nonneg _)
  have hC₀ : 0 ≤ C := (hF₀ 0).trans (hC 0)
  have hFgB (X : Configuration b) : Fg X ≤ C * Real.exp (t * b.particles) :=
    mul_le_mul (hC X) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (coldCutFieldSum_mem_Icc b hrange X).2 ht))
      (Real.exp_nonneg _) hC₀
  have hFgI : Integrable Fg μ := by
    refine (integrable_const (C * Real.exp (t * b.particles))).mono' hFg.aestronglyMeasurable ?_
    exact Eventually.of_forall fun X ↦ (Real.norm_of_nonneg (hFg₀ X)).symm ▸ hFgB X
  have hDiag := canonicalCutLaw_lintegral_ofReal_eq_hardSphere_weightedPositionTrace b a T hZ
    hFg hFg₀ hFgB (fun σ X ↦ by simp only [Fg, hSym, cutFieldSum_relabel])
  have hTerm₀ (i : HardSphereEigenIndex b a) : 0 ≤ B i := integral_nonneg fun X ↦ mul_nonneg (hF₀ X) (sq_nonneg _)
  have hTerm (i : HardSphereEigenIndex b a) :
      ENNReal.ofReal (B i) = ENNReal.ofReal (P i) *
        ∫⁻ X, ENNReal.ofReal (Fg X) * ENNReal.ofReal (‖f i X‖ ^ 2) := by
    have hW := coldPositiveCutGibbsColumn_wave b hm hη hrange hK₀ hK ht a T i
    change w i = (Real.sqrt (P i) : ℂ) • G (f i) at hW
    have hPoint : ∀ᵐ X : Configuration b ∂volume,
        F X * ‖w i X‖ ^ 2 = P i * (Fg X * ‖f i X‖ ^ 2) := by
      rw [hW]
      filter_upwards [Lp.coeFn_smul (Real.sqrt (P i) : ℂ) (G (f i)),
        boundedRealMultiplication_ae g (coldPositiveCutMultiplier_memLp b hm hrange ht) (f i)] with X hX hgX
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

theorem coldPositiveCutGibbsColumn_mass_eq (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    scatteringTrialSectorMass U = interactionPartitionFunction b (.hardSphere a) T *
      staticFieldPartitionRatio (canonicalCutLaw b (.hardSphere a) T) S t := by
  have h := (coldPositiveCutGibbsColumn_position_hasSum b hm hη hrange hK₀ hK ht a T hZ
    (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ _ ↦ rfl)).tsum_eq
  change (∑' i, ‖(J (U i)).val‖ ^ 2) = _
  simpa only [staticFieldPartitionRatio, one_mul,
    ← OAI.IndicatorStrong.norm_sq_integral] using h

theorem coldPositiveCutGibbsColumn_mass_pos
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) : 0 < scatteringTrialSectorMass U := by
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b (.hardSphere a) T) :=
    isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T hZ
  let _ : IsProbabilityMeasure (canonicalCutLaw b (.hardSphere a) T) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  rw [coldPositiveCutGibbsColumn_mass_eq b hm hη hrange hK₀ hK ht a T hZ]
  refine mul_pos hZ (staticFieldPartitionRatio_pos _ (measurable_cutFieldSum b (hm.pow_const 2))
    (C := (b.particles : ℝ)) ?_ t)
  intro X
  rw [abs_of_nonneg (coldCutFieldSum_mem_Icc b hrange X).1]
  exact (coldCutFieldSum_mem_Icc b hrange X).2

/-- The physically tilted hard-sphere Gibbs state as a spectral trial in
the actual form domain. -/
def coldPositiveCutGibbsTrial (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    SectorSpectralTrial b (.hardSphere a) :=
  scatteringTrialSectorSpectralTrial U (summable_coldPositiveCutGibbsColumn_norm_sq b hm hη hrange hK₀ hK ht a T hZ)
    (coldPositiveCutGibbsColumn_mass_pos b hm hη hrange hK₀ hK ht a T hZ)

/-- Mean unperturbed energy in the coefficient-space Gram state of the
positive cut Gibbs columns. -/
def coldPositiveCutGibbsBaseline : ℝ :=
  (∑' i, E i * ‖(J (U i)).val‖ ^ 2) / scatteringTrialSectorMass U

set_option maxHeartbeats 950000 in
/-- The positive-cut spectral state pays the local occupation times the
squared-gradient cost above its Gibbs Gram energy. -/
theorem coldPositiveCutGibbsTrial_energy_le (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    (coldPositiveCutGibbsTrial b hm hη hrange hK₀ hK ht a T hZ).energy ≤
      coldPositiveCutGibbsBaseline b hm hη hrange hK₀ hK ht a T +
        (t ^ 2 * K) * staticFieldTiltedMean (canonicalCutLaw b (.hardSphere a) T) S t := by
  let R := scatteringTrialSectorMass U
  let Z := interactionPartitionFunction b (.hardSphere a) T
  let μ := canonicalCutLaw b (.hardSphere a) T
  let A (i : HardSphereEigenIndex b a) := quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (U i).val)
  let B (i : HardSphereEigenIndex b a) := E i * ‖(J (U i)).val‖ ^ 2
  let F (i : HardSphereEigenIndex b a) := ∫ X, S X * ‖(J (U i)).val X‖ ^ 2
  let M := Real.exp (t * b.particles / 2) ^ 2
  have hA : Summable A := (summable_coldPositiveCutGibbsColumn_norm_sq b hm hη hrange hK₀ hK ht a T hZ).of_nonneg_of_le
    (fun _ ↦ quadraticEnergy_nonneg b _ _) (fun i ↦ by
      rw [hardSphereForm_norm_sq_eq_energy_add_wave]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hBS : Summable (fun i ↦ E i * P i) := by
    have h := (summable_gibbsEnergyMoment E T (hardSphereEigenenergy_nonneg b a) hZ
      (hardSphereBoltzmannTrace b a (doubleTemperature T)).1).mul_right Z
    exact h.congr fun i ↦ by
      change E i * (P i / Z) * Z = _
      rw [mul_assoc, div_mul_cancel₀ _ hZ.ne']
  have hB : Summable B := (hBS.mul_right M).of_nonneg_of_le
    (fun i ↦ mul_nonneg (hardSphereEigenenergy_nonneg b a i) (sq_nonneg _)) (fun i ↦ by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (wave_norm_sq_coldPositiveCutGibbsColumn_le b hm hη hrange hK₀ hK ht a T i)
        (hardSphereEigenenergy_nonneg b a i))
  have hF : HasSum F (Z * ∫ X, S X * Real.exp (t * S X) ∂μ) :=
    coldPositiveCutGibbsColumn_position_hasSum b hm hη hrange hK₀ hK ht a T hZ S
      (measurable_cutFieldSum b (hm.pow_const 2)) (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).1)
      (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).2) (cutFieldSum_relabel b (fun x ↦ η x ^ 2))
  have hComp := hasSum_le (fun i ↦ coldPositiveCutGibbsColumn_energy_le b hm hη hrange hK₀ hK ht a T i)
    hA.hasSum (hB.hasSum.add (hF.mul_left (t ^ 2 * K)))
  have hR : 0 < R := coldPositiveCutGibbsColumn_mass_pos b hm hη hrange hK₀ hK ht a T hZ
  have hMass : R = Z * staticFieldPartitionRatio μ S t := coldPositiveCutGibbsColumn_mass_eq b hm hη hrange hK₀ hK ht a T hZ
  have hMean : (Z * ∫ X, S X * Real.exp (t * S X) ∂μ) / R = staticFieldTiltedMean μ S t := by
    rw [hMass, mul_div_mul_left _ _ hZ.ne']
    rfl
  rw [coldPositiveCutGibbsTrial, scatteringTrialSectorSpectralTrial_energy]
  change (∑' i, A i) / R ≤ (∑' i, B i) / R + (t ^ 2 * K) * staticFieldTiltedMean μ S t
  have h := div_le_div_of_nonneg_right hComp hR.le
  rw [add_div, mul_div_assoc, hMean] at h
  exact h

set_option maxHeartbeats 950000 in
/-- The density weight in the positive spectral state is the mean occupation
of the actual physical cut after exponential tilting. -/
theorem coldPositiveCutGibbsTrial_occupation_hasSum (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    let s := coldPositiveCutGibbsTrial b hm hη hrange hK₀ hK ht a T hZ
    HasSum (fun j ↦ s.weight j * ∫ X, S X * ‖(J (s.state j)).val X‖ ^ 2)
      (staticFieldTiltedMean (canonicalCutLaw b (.hardSphere a) T) S t) := by
  intro s
  let hU := summable_coldPositiveCutGibbsColumn_norm_sq b hm hη hrange hK₀ hK ht a T hZ
  let R := scatteringTrialSectorMass U
  let Z := interactionPartitionFunction b (.hardSphere a) T
  let μ := canonicalCutLaw b (.hardSphere a) T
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
  have hColumn := (coldPositiveCutGibbsColumn_position_hasSum b hm hη hrange hK₀ hK ht a T hZ S hmS
    (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).1) (fun X ↦ (coldCutFieldSum_mem_Icc b hrange X).2)
    (cutFieldSum_relabel b (fun x ↦ η x ^ 2))).tsum_eq
  have hTrace := (scatteringTrialSynthesis_map_normSq_hasSum J (formEmbedding_injective b (.hardSphere a))
    (isCompactOperator_formEmbedding b (.hardSphere a)) U hU A).div_const R
  have hMass : R = Z * staticFieldPartitionRatio μ S t :=
    coldPositiveCutGibbsColumn_mass_eq b hm hη hrange hK₀ hK ht a T hZ
  have hValue : (∑' i, ‖A (U i)‖ ^ 2) / R = staticFieldTiltedMean μ S t := by
    simp_rw [hA]
    rw [hColumn, hMass, mul_div_mul_left _ _ hZ.ne']
    rfl
  rw [hValue] at hTrace
  refine hTrace.congr_fun (fun j ↦ ?_)
  change (scatteringTrialEigenvalue j / R) * (∫ X, S X * ‖(J (s.state j)).val X‖ ^ 2) =
    (scatteringTrialEigenvalue j * ‖A (s.state j)‖ ^ 2) / R
  rw [hA, div_mul_eq_mul_div]

end GibbsColumns

end
end BoseEinstein
