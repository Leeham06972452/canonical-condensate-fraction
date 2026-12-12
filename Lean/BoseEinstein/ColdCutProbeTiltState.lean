import BoseEinstein.ColdCutProbeEnergy
import BoseEinstein.ColdCutProbePressure
import BoseEinstein.SparseFieldTimeCutTrace
import BoseEinstein.ScatteringTrialDensityMatrixSector
import BoseEinstein.IdealAnnulusSpectralEntropy

/-!
# The hard-sphere Gibbs state tilted at a cold time cut

The square-root cutoff acts on the actual hard-sphere form domain. Its
Gibbs-weighted columns give the normalized state used at the time cut.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate

open private scatteringTrialSectorWaveSynthesis scatteringTrialSectorWaveSynthesis_compact
  scatteringTrialSectorSynthesis from BoseEinstein.ScatteringTrialDensityMatrixSector

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem coldCutSum_mem_Icc (b : Box) {η : Torus b.side → ℝ}
    (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) (X : Configuration b) :
    cutFieldSum b (fun x ↦ η x ^ 2) X ∈ Icc (0 : ℝ) b.particles := by
  refine ⟨Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _), ?_⟩
  calc
    _ ≤ ∑ _i : Fin b.particles, (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ ↦ pow_le_one₀ (hrange (X i)).1 (hrange (X i)).2)
    _ = _ := by simp

private theorem coldCutMultiplier_le_one (b : Box) (η : Torus b.side → ℝ)
    {z : ℝ} (hz : 0 ≤ z) (X : Configuration b) :
    cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) X ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (by norm_num))

private theorem coldCutMultiplier_relabel (b : Box) (η : Torus b.side → ℝ) (z : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (X : Configuration b) :
    cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) (relabelConfiguration b σ X) =
      cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) X := by
  simp only [cutFieldMultiplier, cutFieldSum_relabel]

/-- Multiplication by the actual smooth square-root cutoff in the
hard-sphere form domain. -/
def coldCutHilbertForm (b : Box) (a : {a : ℝ // 0 < a}) {η : Torus b.side → ℝ}
    (hm : Measurable η) (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
    (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) {z : ℝ} (hz : 0 ≤ z) :
    hilbertFormDomain b (.hardSphere a) → hilbertFormDomain b (.hardSphere a) :=
  multiplyHilbertForm b (.hardSphere a) (cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z))
    (coldCutMultiplier_memLp b hm hz) (coldCutPartial b η z)
    (coldCutPartial_memLp b hm hη hrange hK₀ hK hz) (contDiff_coldCutMultiplier b hη z)
    (coordinateDerivative_coldCutMultiplier b hη z) (coldCutMultiplier_relabel b η z)

theorem coldCutHilbertForm_wave (b : Box) (a : {a : ℝ // 0 < a}) {η : Torus b.side → ℝ}
    (hm : Measurable η) (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
    (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) {z : ℝ} (hz : 0 ≤ z)
    (u : hilbertFormDomain b (.hardSphere a)) :
    (formEmbedding b (.hardSphere a) (coldCutHilbertForm b a hm hη hrange hK₀ hK hz u)).val =
      boundedRealMultiplication (cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z))
        (coldCutMultiplier_memLp b hm hz) (formEmbedding b (.hardSphere a) u).val := by
  rw [formEmbedding_val, formEmbedding_val, coldCutHilbertForm,
    hilbertJetEquiv_multiplyHilbertForm]
  rfl

private theorem quadraticEnergy_coldCutHilbertForm_le (b : Box) (a : {a : ℝ // 0 < a})
    (i : HardSphereEigenIndex b a) {η : Torus b.side → ℝ} (hm : Measurable η)
    (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η)) (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K)
    {z : ℝ} (hz : 0 ≤ z) :
    let u := coldCutHilbertForm b a hm hη hrange hK₀ hK hz (hardSphereEigenform b a i)
    let w := (formEmbedding b (.hardSphere a) u).val
    quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val) ≤
      hardSphereEigenenergy b a i * ‖w‖ ^ 2 +
        (z ^ 2 * K) * ∫ X, cutFieldSum b (fun x ↦ η x ^ 2) X * ‖w X‖ ^ 2 := by
  dsimp only
  rw [formEmbedding_val, coldCutHilbertForm, hilbertJetEquiv_multiplyHilbertForm]
  exact quadraticEnergy_hardSphere_coldCut_le b a i hm hη hrange hK₀ hK hz

private theorem coldCut_referenceMean_le {I : Type*} (T : Temperature) (E m : I → ℝ)
    (hE : ∀ i, 0 ≤ E i) (hm : ∀ i, 0 ≤ m i) (hM : HasSum m 1)
    {q r : ℝ} (hq : 0 < q) (hr : r ≤ 1)
    (hR : HasSum (fun i ↦ m i * (q / boltzmannWeight E T i)) r) :
    ∃ e, HasSum (fun i ↦ E i * m i) e ∧ e ≤ -T.val * Real.log q := by
  let B (i : I) := T.val * (m i * (q / boltzmannWeight E T i) - (1 + Real.log q) * m i)
  have hB : HasSum B (T.val * (r - (1 + Real.log q))) := by
    simpa only [mul_one] using (hR.sub (hM.mul_left (1 + Real.log q))).mul_left T.val
  have hPoint (i : I) : E i * m i ≤ B i := by
    have hw := boltzmannWeight_pos E T i
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq hw)
    have hEq : Real.log (boltzmannWeight E T i) = -(E i / T.val) := by
      rw [boltzmannWeight, Real.log_exp, neg_div]
    rw [Real.log_div hq.ne' hw.ne', hEq] at hlog
    have h := mul_le_mul_of_nonneg_left
      (show E i / T.val ≤ q / boltzmannWeight E T i - (1 + Real.log q) by linarith only [hlog])
      T.property.le
    rw [mul_comm T.val, div_mul_cancel₀ _ T.property.ne'] at h
    exact (mul_le_mul_of_nonneg_right h (hm i)).trans_eq (by unfold B; ring)
  have hs := hB.summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hE i) (hm i)) hPoint
  refine ⟨_, hs.hasSum, (hasSum_le hPoint hs.hasSum hB).trans ?_⟩
  have h := mul_le_mul_of_nonneg_left hr T.property.le
  linarith only [h]

set_option maxHeartbeats 650000 in
private theorem coldCut_gram_coordinates_hasSum {C H : Type*}
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : C →L[ℂ] H) (hA : IsCompactOperator A) (x : C) :
    HasSum (fun j ↦ scatteringTrialEigenvalue j *
      ‖⟪(scatteringTrialGramBasis A hA j : C), x⟫_ℂ‖ ^ 2) (‖A x‖ ^ 2) := by
  let Q := formWaveSpace A.adjoint
  let B := scatteringTrialGramBasis A hA
  let q := Q.orthogonalProjectionOnto x
  let y := formWaveEmbedding A.adjoint (A x)
  have hq (j : ScatteringTrialEigenIndex A) : ⟪q, B j⟫_ℂ = ⟪x, (B j : C)⟫_ℂ :=
    Q.inner_orthogonalProjectionOnto_eq_of_mem_right (B j) x
  have hy (j : ScatteringTrialEigenIndex A) :
      ⟪B j, y⟫_ℂ = (scatteringTrialEigenvalue j : ℂ) * ⟪(B j : C), x⟫_ℂ := by
    change ⟪(B j : C), A.adjoint (A x)⟫_ℂ = _
    rw [A.adjoint_inner_right, ← A.adjoint_inner_left]
    change ⟪scatteringTrialGram A (B j : C), x⟫_ℂ = _
    rw [scatteringTrialGram_eigen A hA j, inner_smul_left, Complex.conj_ofReal]
  have hSum := (B.hasSum_inner_mul_inner q y).mapL Complex.reCLM
  convert hSum using 1
  · funext j
    change _ = (⟪q, B j⟫_ℂ * ⟪B j, y⟫_ℂ).re
    rw [hq, hy, ← inner_conj_symm x (B j : C)]
    rw [← mul_assoc, mul_comm (conj _) (scatteringTrialEigenvalue j : ℂ), mul_assoc,
      mul_comm (conj _) (⟪(B j : C), x⟫_ℂ), Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  · change _ = (⟪q, y⟫_ℂ).re
    rw [show ⟪q, y⟫_ℂ = ⟪x, (y : C)⟫_ℂ from Q.inner_orthogonalProjectionOnto_eq_of_mem_right y x]
    change _ = (⟪x, A.adjoint (A x)⟫_ℂ).re
    rw [A.adjoint_inner_right]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (A x)).symm

section Columns

variable (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
  {η : Torus b.side → ℝ} (hm : Measurable η)
  (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η)) (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1)
  {K : ℝ} (hK₀ : 0 ≤ K) (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K)
  {z : ℝ} (hz : 0 ≤ z)

/-- Columns of the cutoff times the square root of the unnormalized
hard-sphere Gibbs operator, lifted to the form domain. -/
def coldCutGibbsColumn (i : HardSphereEigenIndex b a) : hilbertFormDomain b (.hardSphere a) :=
  (Real.sqrt (boltzmannWeight (hardSphereEigenenergy b a) T i) : ℂ) •
    coldCutHilbertForm b a hm hη hrange hK₀ hK hz (hardSphereEigenform b a i)

private theorem hardSphereForm_norm_sq_eq_energy_add_wave (u : hilbertFormDomain b (.hardSphere a)) :
    ‖u‖ ^ 2 = quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val) +
      ‖(formEmbedding b (.hardSphere a) u).val‖ ^ 2 := by
  change ‖u.val‖ ^ 2 = _
  rw [hilbertJet_norm_sq, formEmbedding_val, quadraticEnergy]
  simp only [Interaction.pairEnergy, zero_mul, integral_zero, add_zero]
  exact add_comm _ _

private theorem coldCutGibbsColumn_wave (i : HardSphereEigenIndex b a) :
    (formEmbedding b (.hardSphere a) (coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz i)).val =
      (Real.sqrt (boltzmannWeight (hardSphereEigenenergy b a) T i) : ℂ) •
        boundedRealMultiplication (cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z))
          (coldCutMultiplier_memLp b hm hz) (hardSphereEigenbasis b a i).val.val := by
  rw [coldCutGibbsColumn, map_smul]
  change _ • (formEmbedding b (.hardSphere a) (coldCutHilbertForm b a hm hη hrange hK₀ hK hz
    (hardSphereEigenform b a i))).val = _
  rw [coldCutHilbertForm_wave, formEmbedding_val, ← hardSphereEigenJet, hardSphereEigenJet_fst]
  rfl

private theorem coldCutMultiplier_opNorm_le_one :
    ‖boundedRealMultiplication (cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z))
      (coldCutMultiplier_memLp b hm hz)‖ ≤ 1 :=
  norm_boundedRealMultiplication_le _ _ zero_le_one (Eventually.of_forall fun X ↦ by
    rw [abs_of_nonneg (show 0 ≤ cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z) X from (Real.exp_pos _).le)]
    exact coldCutMultiplier_le_one b η hz X)

private theorem wave_norm_sq_coldCutGibbsColumn_le (i : HardSphereEigenIndex b a) :
    ‖(formEmbedding b (.hardSphere a) (coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz i)).val‖ ^ 2 ≤
      boltzmannWeight (hardSphereEigenenergy b a) T i := by
  rw [coldCutGibbsColumn_wave, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (boltzmannWeight_pos _ _ _).le]
  apply mul_le_of_le_one_right (boltzmannWeight_pos _ _ _).le
  have hnorm : ‖(hardSphereEigenbasis b a i).val.val‖ = 1 :=
    (hardSphereEigenbasis b a).orthonormal.norm_eq_one i
  have h := (boundedRealMultiplication (cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z))
    (coldCutMultiplier_memLp b hm hz)).le_opNorm ((hardSphereEigenbasis b a i).val.val)
  rw [hnorm, mul_one] at h
  exact pow_le_one₀ (norm_nonneg _) (h.trans (coldCutMultiplier_opNorm_le_one b hm hz))

private theorem coldCutGibbsColumn_energy_le (i : HardSphereEigenIndex b a) :
    let u := coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz i
    let w := (formEmbedding b (.hardSphere a) u).val
    quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val) ≤
      hardSphereEigenenergy b a i * ‖w‖ ^ 2 +
        (z ^ 2 * K) * ∫ X, cutFieldSum b (fun x ↦ η x ^ 2) X * ‖w X‖ ^ 2 := by
  let u₀ := coldCutHilbertForm b a hm hη hrange hK₀ hK hz (hardSphereEigenform b a i)
  let p := boltzmannWeight (hardSphereEigenenergy b a) T i
  let w₀ := (formEmbedding b (.hardSphere a) u₀).val
  have hp : 0 ≤ p := (boltzmannWeight_pos _ _ _).le
  have hScale (x : hilbertFormDomain b (.hardSphere a)) :
      quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (((Real.sqrt p : ℂ) • x).val)) =
        p * quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b x.val) := by
    rw [← sub_eq_of_eq_add (hardSphereForm_norm_sq_eq_energy_add_wave b a _),
      ← sub_eq_of_eq_add (hardSphereForm_norm_sq_eq_energy_add_wave b a x), map_smul]
    change ‖(Real.sqrt p : ℂ) • x‖ ^ 2 -
      ‖(Real.sqrt p : ℂ) • (formEmbedding b (.hardSphere a) x).val‖ ^ 2 = _
    simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hp, mul_sub]
  dsimp only [coldCutGibbsColumn]
  change quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (((Real.sqrt p : ℂ) • u₀).val)) ≤ _
  rw [hScale, map_smul]
  change p * quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u₀.val) ≤
    hardSphereEigenenergy b a i * ‖(Real.sqrt p : ℂ) • w₀‖ ^ 2 +
      (z ^ 2 * K) * ∫ X, cutFieldSum b (fun x ↦ η x ^ 2) X * ‖((Real.sqrt p : ℂ) • w₀) X‖ ^ 2
  have hIntegral : (∫ X, cutFieldSum b (fun x ↦ η x ^ 2) X * ‖((Real.sqrt p : ℂ) • w₀) X‖ ^ 2) =
      p * ∫ X, cutFieldSum b (fun x ↦ η x ^ 2) X * ‖w₀ X‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (Real.sqrt p : ℂ) w₀] with X hX
    rw [hX, Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]
    ring
  rw [hIntegral, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hp]
  have h := mul_le_mul_of_nonneg_left (quadraticEnergy_coldCutHilbertForm_le b a i hm hη hrange hK₀ hK hz) hp
  exact h.trans_eq (by dsimp only [w₀, u₀]; ring)

private theorem coldCutGibbsColumn_position_le (i : HardSphereEigenIndex b a) :
    let w := (formEmbedding b (.hardSphere a) (coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz i)).val
    (∫ X, cutFieldSum b (fun x ↦ η x ^ 2) X * ‖w X‖ ^ 2) ≤
      b.particles * boltzmannWeight (hardSphereEigenenergy b a) T i := by
  intro w
  let S := cutFieldSum b (fun x ↦ η x ^ 2)
  have hI : Integrable (fun X ↦ ‖w X‖ ^ 2) := (Lp.memLp w).integrable_norm_pow (by norm_num)
  calc
    _ ≤ ∫ X, (b.particles : ℝ) * ‖w X‖ ^ 2 :=
      integral_mono (integrable_weighted_norm_sq S (measurable_cutFieldSum b (hm.pow_const 2))
        (fun X ↦ (coldCutSum_mem_Icc b hrange X).1) (fun X ↦ (coldCutSum_mem_Icc b hrange X).2) w)
        (hI.const_mul b.particles) (fun X ↦ mul_le_mul_of_nonneg_right
          (coldCutSum_mem_Icc b hrange X).2 (sq_nonneg _))
    _ = (b.particles : ℝ) * ‖w‖ ^ 2 := by rw [integral_const_mul, OAI.IndicatorStrong.norm_sq_integral]
    _ ≤ _ := mul_le_mul_of_nonneg_left (wave_norm_sq_coldCutGibbsColumn_le b a T hm hη hrange hK₀ hK hz i)
      (Nat.cast_nonneg _)

/-- Smooth cutoff Gibbs columns are square-summable in the actual
hard-sphere form norm. -/
theorem summable_coldCutGibbsColumn_norm_sq
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    Summable (fun i ↦ ‖coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz i‖ ^ 2) := by
  let E := hardSphereEigenenergy b a
  let p := boltzmannWeight E T
  let Z := interactionPartitionFunction b (.hardSphere a) T
  have hE : Summable (fun i ↦ E i * p i) := by
    have h := (summable_gibbsEnergyMoment E T (hardSphereEigenenergy_nonneg b a) hZ
      (hardSphereBoltzmannTrace b a (doubleTemperature T)).1).mul_right Z
    refine h.congr fun i ↦ ?_
    change (E i * (p i / Z)) * Z = _
    rw [mul_assoc, div_mul_cancel₀ _ hZ.ne']
  refine (hE.add ((hardSphereBoltzmannTrace b a T).1.mul_left
    ((z ^ 2 * K) * b.particles + 1))).of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
  rw [hardSphereForm_norm_sq_eq_energy_add_wave]
  refine (add_le_add (coldCutGibbsColumn_energy_le b a T hm hη hrange hK₀ hK hz i)
    (wave_norm_sq_coldCutGibbsColumn_le b a T hm hη hrange hK₀ hK hz i)).trans ?_
  have h := add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (wave_norm_sq_coldCutGibbsColumn_le b a T hm hη hrange hK₀ hK hz i)
      (hardSphereEigenenergy_nonneg b a i))
    (mul_le_mul_of_nonneg_left (coldCutGibbsColumn_position_le b a T hm hη hrange hK₀ hK hz i)
      (mul_nonneg (sq_nonneg z) hK₀))) (le_refl (p i))
  exact h.trans_eq (by dsimp only [p, E]; ring)

set_option maxHeartbeats 800000 in
/-- Bounded nonnegative symmetric position observables in the filtered
hard-sphere columns give the physically tilted cut integral, with the
original canonical partition function as its normalization. -/
theorem coldCutGibbsColumn_position_hasSum
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (F : Configuration b → ℝ) (hF : Measurable F) (hF₀ : ∀ X, 0 ≤ F X)
    {C : ℝ} (hC : ∀ X, F X ≤ C)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, F (relabelConfiguration b σ X) = F X) :
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    let w (i : HardSphereEigenIndex b a) :=
      (formEmbedding b (.hardSphere a) (coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz i)).val
    HasSum (fun i ↦ ∫ X, F X * ‖w i X‖ ^ 2)
      (interactionPartitionFunction b (.hardSphere a) T *
        ∫ X, F X * Real.exp (-z * S X) ∂canonicalCutLaw b (.hardSphere a) T) := by
  intro S w
  let μ := canonicalCutLaw b (.hardSphere a) T
  let Z := interactionPartitionFunction b (.hardSphere a) T
  let c := cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z)
  let g (X : Configuration b) := Real.sqrt (F X) * c X
  let p := boltzmannWeight (hardSphereEigenenergy b a) T
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b (.hardSphere a) T) :=
    isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  have hg : Measurable g := (Real.continuous_sqrt.measurable.comp hF).mul
    (measurable_cutFieldMultiplier b (hm.pow_const 2) (-z))
  have hg₀ (X : Configuration b) : 0 ≤ g X := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hgC (X : Configuration b) : g X ≤ Real.sqrt C :=
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) (coldCutMultiplier_le_one b η hz X)).trans
      (Real.sqrt_le_sqrt (hC X))
  have hgLp : MemLp (fun X ↦ (g X : ℂ)) ∞ volume := by
    refine memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable
      (Real.sqrt C) (Eventually.of_forall fun X ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ X)]
    exact hgC X
  have hgsq (X : Configuration b) : g X ^ 2 = F X * Real.exp (-z * S X) := by
    unfold g
    rw [mul_pow, Real.sq_sqrt (hF₀ X), cutFieldMultiplier_sq]
  have hTerm₀ (i : HardSphereEigenIndex b a) : 0 ≤ ∫ X, F X * ‖w i X‖ ^ 2 :=
    integral_nonneg (fun X ↦ mul_nonneg (hF₀ X) (sq_nonneg _))
  have hTerm (i : HardSphereEigenIndex b a) :
      (∫ X, F X * ‖w i X‖ ^ 2) =
        p i * ‖boundedRealMultiplication g hgLp (hardSphereEigenbasis b a i).val.val‖ ^ 2 := by
    let ψ := (hardSphereEigenbasis b a i).val.val
    let v := boundedRealMultiplication c (coldCutMultiplier_memLp b hm hz) ψ
    have hw : w i = (Real.sqrt (p i) : ℂ) • v := coldCutGibbsColumn_wave b a T hm hη hrange hK₀ hK hz i
    rw [hw, norm_sq_boundedRealMultiplication_eq_integral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (Real.sqrt (p i) : ℂ) v,
      boundedRealMultiplication_ae c (coldCutMultiplier_memLp b hm hz) ψ] with X hX hv
    rw [hX, Pi.smul_apply, hv, norm_smul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ c X from (Real.exp_pos _).le), Real.sq_sqrt (boltzmannWeight_pos _ _ _).le]
    rw [show g X ^ 2 = F X * c X ^ 2 by dsimp only [g]; rw [mul_pow, Real.sq_sqrt (hF₀ X)]]
    ring
  have hTrace := canonicalCutLaw_multiplierSq_eq_physicalTrace b (.hardSphere a) T hZ g hg hg₀ hgC
    (fun σ X ↦ by simp only [g, hSym σ X, c, coldCutMultiplier_relabel]) hgLp
  change ENNReal.ofReal Z * (∫⁻ X, ENNReal.ofReal (g X ^ 2) ∂μ) =
    ∑' i, ENNReal.ofReal (p i * ‖boundedRealMultiplication g hgLp (hardSphereEigenbasis b a i).val.val‖ ^ 2) at hTrace
  simp_rw [← hTerm] at hTrace
  have hI : Integrable (fun X ↦ g X ^ 2) μ := by
    apply memLp_one_iff_integrable.mp
    refine MemLp.of_bound (hg.pow_const 2).aestronglyMeasurable ((Real.sqrt C) ^ 2)
      (Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hg₀ X) (hgC X) _
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun X ↦ sq_nonneg (g X))),
    ← ENNReal.ofReal_mul hZ.le] at hTrace
  have hFin : (∑' i, ENNReal.ofReal (∫ X, F X * ‖w i X‖ ^ 2)) ≠ ⊤ :=
    hTrace ▸ ENNReal.ofReal_ne_top
  have h := ENNReal.hasSum_toReal hFin
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top), ← hTrace,
    ENNReal.toReal_ofReal (mul_nonneg hZ.le (integral_nonneg fun X ↦ sq_nonneg (g X)))] at h
  simp_rw [ENNReal.toReal_ofReal (hTerm₀ _), hgsq] at h
  exact h

private theorem coldCutGibbsColumn_mass_eq
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    scatteringTrialSectorMass (coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz) =
      interactionPartitionFunction b (.hardSphere a) T *
        staticFieldPartitionRatio (canonicalCutLaw b (.hardSphere a) T)
          (cutFieldSum b (fun x ↦ η x ^ 2)) (-z) := by
  have h := coldCutGibbsColumn_position_hasSum b a T hm hη hrange hK₀ hK hz hZ
    (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (fun _ _ ↦ rfl)
  have ht := h.tsum_eq
  change (∑' i, ‖(formEmbedding b (.hardSphere a) (coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz i)).val‖ ^ 2) = _
  simpa only [staticFieldPartitionRatio, one_mul,
    ← OAI.IndicatorStrong.norm_sq_integral] using ht

private theorem coldCutGibbsColumn_mass_pos
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    0 < scatteringTrialSectorMass (coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz) := by
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b (.hardSphere a) T) :=
    isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T hZ
  let _ : IsProbabilityMeasure (canonicalCutLaw b (.hardSphere a) T) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  rw [coldCutGibbsColumn_mass_eq b a T hm hη hrange hK₀ hK hz hZ]
  refine mul_pos hZ (staticFieldPartitionRatio_pos _ (measurable_cutFieldSum b (hm.pow_const 2))
    (C := (b.particles : ℝ)) ?_ (-z))
  intro X
  rw [abs_of_nonneg (coldCutSum_mem_Icc b hrange X).1]
  exact (coldCutSum_mem_Icc b hrange X).2

/-- Spectral resolution of the actual normalized cutoff Gibbs state. -/
def coldCutGibbsTrial (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    SectorSpectralTrial b (.hardSphere a) :=
  scatteringTrialSectorSpectralTrial (coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz)
    (summable_coldCutGibbsColumn_norm_sq b a T hm hη hrange hK₀ hK hz hZ)
    (coldCutGibbsColumn_mass_pos b a T hm hη hrange hK₀ hK hz hZ)

/-- Unperturbed Gibbs energy read in the coefficient-space Gram state
of the cutoff columns, with the trace normalization of the tilted state. -/
def coldCutGibbsBaseline : ℝ :=
  let u := coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz
  (∑' i, hardSphereEigenenergy b a i * ‖formEmbedding b (.hardSphere a) (u i)‖ ^ 2) /
    scatteringTrialSectorMass u

set_option maxHeartbeats 800000 in
/-- The kinetic energy of the normalized physical tilt exceeds the
Gram-state energy by at most the squared-probe gradient cost times the
tilted occupation of the actual canonical cut. -/
theorem coldCutGibbsTrial_energy_le
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    (coldCutGibbsTrial b a T hm hη hrange hK₀ hK hz hZ).energy ≤
      coldCutGibbsBaseline b a T hm hη hrange hK₀ hK hz +
        (z ^ 2 * K) * staticFieldTiltedMean (canonicalCutLaw b (.hardSphere a) T)
          (cutFieldSum b (fun x ↦ η x ^ 2)) (-z) := by
  let u := coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz
  let hu := summable_coldCutGibbsColumn_norm_sq b a T hm hη hrange hK₀ hK hz hZ
  let Z := interactionPartitionFunction b (.hardSphere a) T
  let R := scatteringTrialSectorMass u
  let S := cutFieldSum b (fun x ↦ η x ^ 2)
  let μ := canonicalCutLaw b (.hardSphere a) T
  let E := hardSphereEigenenergy b a
  let A (i : HardSphereEigenIndex b a) := quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (u i).val)
  let B (i : HardSphereEigenIndex b a) := E i * ‖formEmbedding b (.hardSphere a) (u i)‖ ^ 2
  let F (i : HardSphereEigenIndex b a) := ∫ X, S X * ‖(formEmbedding b (.hardSphere a) (u i)).val X‖ ^ 2
  have hA : Summable A := hu.of_nonneg_of_le (fun i ↦ quadraticEnergy_nonneg b _ _) (fun i ↦ by
    rw [hardSphereForm_norm_sq_eq_energy_add_wave]
    exact le_add_of_nonneg_right (sq_nonneg _))
  have hBS : Summable (fun i ↦ E i * boltzmannWeight E T i) := by
    have h := (summable_gibbsEnergyMoment E T (hardSphereEigenenergy_nonneg b a) hZ
      (hardSphereBoltzmannTrace b a (doubleTemperature T)).1).mul_right Z
    refine h.congr fun i ↦ ?_
    change E i * (boltzmannWeight E T i / Z) * Z = _
    rw [mul_assoc, div_mul_cancel₀ _ hZ.ne']
  have hB : Summable B := hBS.of_nonneg_of_le
    (fun i ↦ mul_nonneg (hardSphereEigenenergy_nonneg b a i) (sq_nonneg _))
    (fun i ↦ mul_le_mul_of_nonneg_left (wave_norm_sq_coldCutGibbsColumn_le b a T hm hη hrange hK₀ hK hz i)
      (hardSphereEigenenergy_nonneg b a i))
  have hF : HasSum F (Z * ∫ X, S X * Real.exp (-z * S X) ∂μ) :=
    coldCutGibbsColumn_position_hasSum b a T hm hη hrange hK₀ hK hz hZ S
      (measurable_cutFieldSum b (hm.pow_const 2)) (fun X ↦ (coldCutSum_mem_Icc b hrange X).1)
      (fun X ↦ (coldCutSum_mem_Icc b hrange X).2) (cutFieldSum_relabel b (fun x ↦ η x ^ 2))
  have hComp := hasSum_le (fun i ↦ coldCutGibbsColumn_energy_le b a T hm hη hrange hK₀ hK hz i)
    hA.hasSum (hB.hasSum.add (hF.mul_left (z ^ 2 * K)))
  have hR : 0 < R := coldCutGibbsColumn_mass_pos b a T hm hη hrange hK₀ hK hz hZ
  have hMass : R = Z * staticFieldPartitionRatio μ S (-z) :=
    coldCutGibbsColumn_mass_eq b a T hm hη hrange hK₀ hK hz hZ
  have hMean : (Z * ∫ X, S X * Real.exp (-z * S X) ∂μ) / R = staticFieldTiltedMean μ S (-z) := by
    rw [hMass, mul_div_mul_left _ _ hZ.ne']
    rfl
  rw [coldCutGibbsTrial, scatteringTrialSectorSpectralTrial_energy]
  change (∑' i, A i) / R ≤ (∑' i, B i) / R + (z ^ 2 * K) * staticFieldTiltedMean μ S (-z)
  have h := div_le_div_of_nonneg_right hComp hR.le
  rw [add_div, mul_div_assoc, hMean] at h
  exact h

set_option maxHeartbeats 850000 in
/-- The soft probe occupation in the spectral resolution agrees with the
tilted occupation in the physical cut law. -/
theorem coldCutGibbsTrial_occupation_hasSum
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    let s := coldCutGibbsTrial b a T hm hη hrange hK₀ hK hz hZ
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    HasSum (fun j ↦ s.weight j * ∫ X, S X * ‖(formEmbedding b (.hardSphere a) (s.state j)).val X‖ ^ 2)
      (staticFieldTiltedMean (canonicalCutLaw b (.hardSphere a) T) S (-z)) := by
  intro s S
  let u := coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz
  let hu := summable_coldCutGibbsColumn_norm_sq b a T hm hη hrange hK₀ hK hz hZ
  let J := formEmbedding b (.hardSphere a)
  let R := scatteringTrialSectorMass u
  let Z := interactionPartitionFunction b (.hardSphere a) T
  let μ := canonicalCutLaw b (.hardSphere a) T
  let g (X : Configuration b) := Real.sqrt (S X)
  have hmS : Measurable S := measurable_cutFieldSum b (hm.pow_const 2)
  have hg : MemLp (fun X ↦ (g X : ℂ)) ∞ volume := by
    refine memLp_top_of_bound
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hmS)).aestronglyMeasurable
      (Real.sqrt b.particles) (Eventually.of_forall fun X ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (coldCutSum_mem_Icc b hrange X).2
  let P := (boundedRealMultiplication g hg).comp ((bosonicSubmodule b).subtypeL.comp J)
  have hP (v : hilbertFormDomain b (.hardSphere a)) :
      ‖P v‖ ^ 2 = ∫ X, S X * ‖(J v).val X‖ ^ 2 := by
    change ‖boundedRealMultiplication g hg (J v).val‖ ^ 2 = _
    rw [norm_sq_boundedRealMultiplication_eq_integral]
    apply integral_congr_ae
    exact Eventually.of_forall (fun X ↦ congrArg (fun y : ℝ ↦ y * ‖(J v).val X‖ ^ 2)
      (Real.sq_sqrt (coldCutSum_mem_Icc b hrange X).1))
  have hColumn := (coldCutGibbsColumn_position_hasSum b a T hm hη hrange hK₀ hK hz hZ S hmS
    (fun X ↦ (coldCutSum_mem_Icc b hrange X).1) (fun X ↦ (coldCutSum_mem_Icc b hrange X).2)
    (cutFieldSum_relabel b (fun x ↦ η x ^ 2))).tsum_eq
  have hTrace := (scatteringTrialSynthesis_map_normSq_hasSum J (formEmbedding_injective b (.hardSphere a))
    (isCompactOperator_formEmbedding b (.hardSphere a)) u hu P).div_const R
  have hMass : R = Z * staticFieldPartitionRatio μ S (-z) :=
    coldCutGibbsColumn_mass_eq b a T hm hη hrange hK₀ hK hz hZ
  have hValue : (∑' i, ‖P (u i)‖ ^ 2) / R = staticFieldTiltedMean μ S (-z) := by
    simp_rw [hP]
    rw [hColumn, hMass, mul_div_mul_left _ _ hZ.ne']
    rfl
  rw [hValue] at hTrace
  refine hTrace.congr_fun (fun j ↦ ?_)
  change (scatteringTrialEigenvalue j / R) * (∫ X, S X * ‖(J (s.state j)).val X‖ ^ 2) =
    (scatteringTrialEigenvalue j * ‖P (s.state j)‖ ^ 2) / R
  rw [hP, div_mul_eq_mul_div]

set_option maxHeartbeats 3100000 in
/-- The countable normalized Gram spectrum controls its mean unperturbed
energy by the entropy of the physical cutoff state. The cutoff is a
contraction for every nonnegative tilt parameter. -/
theorem coldCutGibbsBaseline_sub_temperature_entropy_le
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    coldCutGibbsBaseline b a T hm hη hrange hK₀ hK hz -
        T.val * (coldCutGibbsTrial b a T hm hη hrange hK₀ hK hz hZ).entropy ≤
      -T.val * Real.log (scatteringTrialSectorMass (coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz)) := by
  classical
  let u := coldCutGibbsColumn b a T hm hη hrange hK₀ hK hz
  let hu := summable_coldCutGibbsColumn_norm_sq b a T hm hη hrange hK₀ hK hz hZ
  let J := formEmbedding b (.hardSphere a)
  let A := scatteringTrialSectorWaveSynthesis u hu
  let hA := scatteringTrialSectorWaveSynthesis_compact u hu
  let B := scatteringTrialGramBasis A hA
  let s := coldCutGibbsTrial b a T hm hη hrange hK₀ hK hz hZ
  let R := scatteringTrialSectorMass u
  let E := hardSphereEigenenergy b a
  let W := boltzmannWeight E T
  let eigenvalue (j : s.Index) := scatteringTrialEigenvalue (A := A) j
  let c := cutFieldMultiplier b (fun x ↦ η x ^ 2) (-z)
  let M := boundedRealMultiplication c (coldCutMultiplier_memLp b hm hz)
  let e (i : HardSphereEigenIndex b a) := (hardSphereEigenvector b a i).val
  let m (j : s.Index) (i : HardSphereEigenIndex b a) := ‖(B j : lp (fun _ ↦ ℂ) 2) i‖ ^ 2
  let q (i : HardSphereEigenIndex b a) := ‖J (u i)‖ ^ 2 / R
  have hR : 0 < R := coldCutGibbsColumn_mass_pos b a T hm hη hrange hK₀ hK hz hZ
  have hEigen (j : s.Index) : 0 < eigenvalue j := scatteringTrialEigenvalue_pos A hA j
  have hOrtho : Orthonormal ℂ e := by
    simpa only [e, hardSphereEigenJet_fst] using orthonormal_hardSphereEigenJet_fst b a
  have hM : ‖M‖ ≤ 1 := coldCutMultiplier_opNorm_le_one b hm hz
  have hMd (x y : ConfigurationL2 b) : ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_boundedRealMultiplication c _) x y
  have hRows (j : s.Index) : HasSum (m j) 1 := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (B j : lp (fun _ : HardSphereEigenIndex b a ↦ ℂ) 2)
    have hn : ‖(B j : lp (fun _ : HardSphereEigenIndex b a ↦ ℂ) 2)‖ = 1 :=
      B.orthonormal.norm_eq_one j
    simpa only [m, ENNReal.toReal_ofNat, Real.rpow_two, hn, one_pow] using h
  have hMix (i : HardSphereEigenIndex b a) : HasSum (fun j ↦ s.weight j * m j i) (q i) := by
    let x : lp (fun _ : HardSphereEigenIndex b a ↦ ℂ) 2 := lp.single 2 i 1
    have h := (coldCut_gram_coordinates_hasSum A hA x).div_const R
    have hWave : A x = J (u i) := by
      change J (scatteringTrialSynthesis u hu (lp.single 2 i 1)) = _
      rw [scatteringTrialSynthesis_single]
    rw [hWave] at h
    refine h.congr_fun (fun j ↦ ?_)
    let g := (B j : lp (fun _ : HardSphereEigenIndex b a ↦ ℂ) 2)
    have hi : ‖⟪g, x⟫_ℂ‖ = ‖g i‖ := by
      rw [norm_inner_symm (𝕜 := ℂ) g x]
      change ‖⟪lp.single 2 i (1 : ℂ), g⟫_ℂ‖ = _
      rw [lp.inner_single_left]
      simp [RCLike.inner_apply]
    change eigenvalue j / R * m j i = eigenvalue j * ‖⟪g, x⟫_ℂ‖ ^ 2 / R
    rw [hi]
    exact div_mul_eq_mul_div _ _ _
  have hLocal (j : s.Index) : ∃ E', HasSum (fun i ↦ E i * m j i) E' ∧ E' ≤ -T.val * Real.log (eigenvalue j) := by
    let φ := J (s.state j)
    let g := (B j : lp (fun _ : HardSphereEigenIndex b a ↦ ℂ) 2)
    have hNorm : ‖φ.val‖ = 1 := s.orthonormal_state.norm_eq_one j
    have hAdj : A.adjoint φ = (Real.sqrt (eigenvalue j) : ℂ) • g := by
      change A.adjoint (J ((Real.sqrt (eigenvalue j) : ℂ)⁻¹ • (scatteringTrialSectorSynthesis u hu) g)) = _
      rw [map_smul, map_smul]
      change (Real.sqrt (eigenvalue j) : ℂ)⁻¹ • scatteringTrialGram A g = _
      have hg : scatteringTrialGram A g = (eigenvalue j : ℂ) • g := scatteringTrialGram_eigen A hA j
      rw [hg, smul_smul]
      congr 1
      have hs : (Real.sqrt (eigenvalue j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hEigen j)).ne'
      field_simp [hs]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hEigen j).le]
    have hPoint (i : HardSphereEigenIndex b a) :
        m j i * (eigenvalue j / W i) = ‖⟪e i, M φ.val⟫_ℂ‖ ^ 2 := by
      have hLeft : A.adjoint φ i = (Real.sqrt (W i) : ℂ) * ⟪e i, M φ.val⟫_ℂ := by
        change (J.comp (scatteringTrialSynthesis u hu)).adjoint φ i = _
        rw [scatteringTrialSynthesis_comp_adjoint_apply]
        change ⟪(J (u i)).val, φ.val⟫_ℂ = _
        rw [coldCutGibbsColumn_wave, inner_smul_left, Complex.conj_ofReal, hMd]
        rfl
      have hc := congrArg (fun x : lp (fun _ : HardSphereEigenIndex b a ↦ ℂ) 2 ↦ ‖x i‖ ^ 2) hAdj
      change ‖A.adjoint φ i‖ ^ 2 = ‖((Real.sqrt (eigenvalue j) : ℂ) • g) i‖ ^ 2 at hc
      rw [hLeft, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hc
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hEigen j).le] at hc
      rw [Real.sq_sqrt (show 0 ≤ W i from (boltzmannWeight_pos E T i).le)] at hc
      rw [← mul_div_assoc]
      apply (div_eq_iff (show W i ≠ 0 from (boltzmannWeight_pos E T i).ne')).mpr
      calc
        m j i * eigenvalue j = eigenvalue j * m j i := mul_comm _ _
        _ = W i * ‖⟪e i, M φ.val⟫_ℂ‖ ^ 2 := hc.symm
        _ = _ := mul_comm _ _
    have hs := (hOrtho.inner_products_summable (M φ.val)).hasSum
    have hb := hOrtho.tsum_inner_products_le (M φ.val)
    have hb' := (M.le_opNorm φ.val).trans (mul_le_of_le_one_left (norm_nonneg _) hM)
    rw [hNorm] at hb'
    exact coldCut_referenceMean_le T E (m j) (hardSphereEigenenergy_nonneg b a)
      (fun _ ↦ sq_nonneg _) (hRows j) (hEigen j)
      (hb.trans (pow_le_one₀ (norm_nonneg _) hb')) (hs.congr_fun hPoint)
  have hLog (j : s.Index) : Real.log (eigenvalue j) = Real.log (s.weight j) + Real.log R := by
    change Real.log (eigenvalue j) = Real.log (eigenvalue j / R) + Real.log R
    rw [Real.log_div (hEigen j).ne' hR.ne']
    ring
  have hTerm (j : s.Index) : s.weight j * (-T.val * Real.log (eigenvalue j)) =
      T.val * Real.negMulLog (s.weight j) - (T.val * Real.log R) * s.weight j := by
    rw [hLog, Real.negMulLog]
    ring
  have hEntropy := (s.canonicalFreeEnergy_le T).2.1
  have hEnergy : HasSum (fun j ↦ s.weight j * (-T.val * Real.log (eigenvalue j)))
      (T.val * s.entropy - T.val * Real.log R) := by
    have h := (hEntropy.hasSum.mul_left T.val).sub (s.weight_sum.mul_left (T.val * Real.log R))
    rw [mul_one] at h
    exact h.congr_fun hTerm
  have hBound := (expectation_le_of_measurement_matrix s.weight q m E (fun j ↦ -T.val * Real.log (eigenvalue j))
    s.weight_nonneg (fun i ↦ div_nonneg (sq_nonneg _) hR.le) (fun _ _ ↦ sq_nonneg _)
    (hardSphereEigenenergy_nonneg b a) hMix hLocal hEnergy.summable).2
  rw [hEnergy.tsum_eq] at hBound
  have hQ : (∑' i, q i * E i) = coldCutGibbsBaseline b a T hm hη hrange hK₀ hK hz := by
    unfold coldCutGibbsBaseline
    change (∑' i, q i * E i) = (∑' i, E i * ‖J (u i)‖ ^ 2) / R
    rw [← tsum_div_const]
    apply tsum_congr
    intro i
    unfold q
    ring
  rw [hQ] at hBound
  linarith only [hBound]

/-- Cold-regime tilting bound for the actual hard-sphere spectral state.
The logarithmic cost is the canonical cut normalization and the gradient
cost is controlled by the corresponding physical tilted occupation. -/
theorem coldCutGibbsTrial_excessFreeEnergy_le
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T) :
    let s := coldCutGibbsTrial b a T hm hη hrange hK₀ hK hz hZ
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    let μ := canonicalCutLaw b (.hardSphere a) T
    s.energy - T.val * s.entropy - canonicalFreeEnergy b (.hardSphere a) T ≤
      -T.val * Real.log (staticFieldPartitionRatio μ S (-z)) +
        (z ^ 2 * K) * staticFieldTiltedMean μ S (-z) := by
  intro s S μ
  let U := staticFieldPartitionRatio μ S (-z)
  have hMass := coldCutGibbsColumn_mass_eq b a T hm hη hrange hK₀ hK hz hZ
  have hPos := coldCutGibbsColumn_mass_pos b a T hm hη hrange hK₀ hK hz hZ
  rw [hMass] at hPos
  have hU : 0 < U := pos_of_mul_pos_right hPos hZ.le
  have hEntropy := coldCutGibbsBaseline_sub_temperature_entropy_le b a T hm hη hrange hK₀ hK hz hZ
  rw [hMass, Real.log_mul hZ.ne' hU.ne'] at hEntropy
  have hEnergy := coldCutGibbsTrial_energy_le b a T hm hη hrange hK₀ hK hz hZ
  change s.energy - T.val * s.entropy -
      (-T.val * Real.log (interactionPartitionFunction b (.hardSphere a) T)) ≤ _
  linarith only [hEntropy, hEnergy]

end Columns

end
end BoseEinstein
