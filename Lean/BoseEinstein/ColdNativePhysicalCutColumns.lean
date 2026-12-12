import BoseEinstein.ColdNativeColumnIntegral
import BoseEinstein.ColdCutPreparationInputEnergy
import BoseEinstein.ColdGraphBathDiagonal
import BoseEinstein.HardSphereSpectralKernelRows

/-! # The actual closed cut and its coefficient-space column density -/

namespace BoseEinstein

open Filter MeasureTheory Set OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private bathNormalizer bathHalfRow from BoseEinstein.ColdGraphBathDiagonal
open private scatteringTrialCoordinateBasis_apply from BoseEinstein.ScatteringTrialDensityMatrixTrace
open private scatteringTrialSectorWaveSynthesis scatteringTrialSectorWaveSynthesis_compact
  scatteringTrialSectorSynthesis from BoseEinstein.ScatteringTrialDensityMatrixSector
open private hardSphereForm_norm_sq_eq_energy_add_wave from BoseEinstein.ColdCutProbeTiltState

noncomputable section

variable (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)

local notation "I" => HardSphereEigenIndex b a
local notation "L" => ConfigurationL2 b
local notation "H" => lp (fun _ : I ↦ ℂ) 2
local notation "P" => boltzmannWeight (hardSphereEigenenergy b a) T
local notation "Z" => interactionPartitionFunction b (Interaction.hardSphere a) T

/-- The reference Gibbs half-heat columns carry the square roots of the
original physical Boltzmann weights. -/
def coldHardSphereReferenceWave (i : I) : L :=
  (Real.sqrt (P i) : ℂ) • (hardSphereZeroExtension b a (hardSphereEigenbasis b a i))

theorem norm_sq_coldHardSphereReferenceWave (i : I) :
    ‖coldHardSphereReferenceWave b a T i‖ ^ 2 = P i := by
  have hU : ‖hardSphereZeroExtension b a (hardSphereEigenbasis b a i)‖ = 1 :=
    (hardSphereEigenbasis b a).orthonormal.norm_eq_one i
  rw [coldHardSphereReferenceWave, norm_smul, hU, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (boltzmannWeight_pos _ _ _).le]

theorem summable_coldHardSphereReferenceWave : Summable (fun i ↦ ‖coldHardSphereReferenceWave b a T i‖ ^ 2) := by
  simpa only [norm_sq_coldHardSphereReferenceWave] using (hardSphereBoltzmannTrace b a T).1

set_option maxHeartbeats 2300000 in
/-- The squared norm of the coefficient column is the canonical Gibbs
cut density before normalization, almost everywhere. -/
theorem coldHardSphereReferenceColumn_density_ae (hZ : 0 < Z) (φ : Configuration b → H)
    (hCoord : ∀ᵐ x ∂(volume : Measure (Configuration b)), ∀ i,
      φ x i = conj (coldHardSphereReferenceWave b a T i x)) :
    ∀ᵐ x ∂(volume : Measure (Configuration b)),
      MarkedSegment.coldGraphBathCutDensity b (.hardSphere a) T x = ENNReal.ofReal (‖φ x‖ ^ 2 / Z) := by
  let B := hardSphereEigenbasis b a
  let J := hardSphereZeroExtension b a
  let d := T.val⁻¹ / 4
  have hd : 0 < d := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hTime : d + d = T.val⁻¹ / 2 := by dsimp [d]; ring
  have hHeat := projectedHardSphereKernelRow_hasSum_ae b a hd hd
  let _ : Countable I := countable_hardSphereEigenIndex b a
  have hWave : ∀ᵐ x ∂(volume : Measure (Configuration b)), ∀ i,
      coldHardSphereReferenceWave b a T i x = (Real.sqrt (P i) : ℂ) * (J (B i)) x := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (Real.sqrt (P i) : ℂ) (J (B i))] with x hx
    exact hx
  filter_upwards [hCoord, hHeat, hWave] with x hx hHeatX hWaveX
  let y := B.repr.symm (φ x)
  have hy : B.repr y = φ x := B.repr.apply_symm_apply _
  have hβ (i : I) : Real.exp (-(d + d) * hardSphereEigenenergy b a i) = Real.sqrt (P i) := by
    rw [boltzmannWeight, ← Real.exp_half, hTime]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have hY : J y = (projectedHeatKernelRow b (.hardSphere a) (add_pos hd hd) x).val := by
    have h := (B.hasSum_repr y).mapL J
    simp only [map_smul, hy] at h
    refine h.unique (hHeatX.congr_fun fun i ↦ ?_)
    rw [hx, hWaveX, hβ]
  have hNorm : ‖(projectedHeatKernelRow b (.hardSphere a) (add_pos hd hd) x).val‖ = ‖φ x‖ := by
    rw [← hY]
    change ‖y‖ = _
    exact B.repr.symm.norm_map _
  have hRow := projectedHeatKernelRow_ae_symmetrizedKernel b (.hardSphere a) (add_pos hd hd) x
  have hInt : (∫⁻ Y, bathHalfRow b (.hardSphere a) T (x, Y) *
      bathHalfRow b (.hardSphere a) T (x, Y)) = ENNReal.ofReal (‖φ x‖ ^ 2) := by
    rw [← hNorm, ← lintegral_ofReal_sq_norm_Lp]
    apply lintegral_congr_ae
    filter_upwards [hRow] with Y hRowY
    rw [hRowY, Complex.norm_real, Real.norm_of_nonneg (symmetrizedHeatKernel_nonneg b (.hardSphere a) _ _), hTime]
    simp only [bathHalfRow, pow_two, ENNReal.ofReal_mul (symmetrizedHeatKernel_nonneg b (.hardSphere a) _ _)]
  rw [MarkedSegment.coldGraphBathCutDensity, hInt, ENNReal.ofReal_div_of_pos hZ]
  exact mul_comm _ _

/-- The actual hard-sphere cut measure is the normalized column norm density. -/
theorem canonicalCutLaw_eq_coldHardSphereReferenceColumn (hZ : 0 < Z) (φ : Configuration b → H)
    (hCoord : ∀ᵐ x ∂(volume : Measure (Configuration b)), ∀ i,
      φ x i = conj (coldHardSphereReferenceWave b a T i x)) :
    canonicalCutLaw b (.hardSphere a) T = (volume : Measure (Configuration b)).withDensity
      (fun x ↦ ENNReal.ofReal (‖φ x‖ ^ 2 / Z)) := by
  rw [← withDensity_congr_ae (coldHardSphereReferenceColumn_density_ae b a T hZ φ hCoord)]
  apply Measure.ext
  intro s hs
  let F := s.indicator (fun _ : Configuration b ↦ (1 : ℝ≥0∞))
  rw [withDensity_apply _ hs, ← lintegral_indicator hs]
  calc
    _ = ∫⁻ x, F x ∂canonicalCutLaw b (.hardSphere a) T := by
      rw [show F = s.indicator 1 from rfl, lintegral_indicator_one hs]
    _ = ∫⁻ x, MarkedSegment.coldGraphBathCutDensity b (.hardSphere a) T x * F x :=
      (MarkedSegment.lintegral_coldGraphBathCutDensity_mul b (.hardSphere a) T (measurable_const.indicator hs)).symm
    _ = _ := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ s <;> simp [F, hx]

set_option maxHeartbeats 1350000 in
/-- The unweighted columns read the physical Gibbs operator in its original
energy coordinates. -/
theorem coldHardSphereReferenceColumn_trace (φ : Configuration b → H)
    (hφ : AEStronglyMeasurable φ volume) (hMem : Integrable (fun x ↦ ‖φ x‖ ^ 2))
    (hCoord : ∀ᵐ x ∂(volume : Measure (Configuration b)), ∀ i,
      φ x i = conj (coldHardSphereReferenceWave b a T i x)) (V : H →L[ℂ] H) :
    Integrable (fun x ↦ (⟪φ x, V (φ x)⟫_ℂ).re) ∧
      (∫ x, (⟪φ x, V (φ x)⟫_ℂ).re) = ∑' i, P i *
        (⟪coldPositiveCutInputBasis b a i, V (coldPositiveCutInputBasis b a i)⟫_ℂ).re := by
  classical
  let _ : Countable I := countable_hardSphereEigenIndex b a
  let F := coldPositiveCutInputBasis b a
  let w := coldHardSphereReferenceWave b a T
  let hw := summable_coldHardSphereReferenceWave b a T
  let A := scatteringTrialSynthesis w hw
  have hF (i : I) : F i = lp.single 2 i (1 : ℂ) := scatteringTrialCoordinateBasis_apply i
  have hInner (i j : I) : ⟪w i, w j⟫_ℂ = if i = j then (P j : ℂ) else 0 := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K]
      change ((‖w i‖ : ℝ) : ℂ) ^ 2 = _
      rw [← Complex.ofReal_pow]
      exact congrArg Complex.ofReal (norm_sq_coldHardSphereReferenceWave b a T i)
    · rw [ite_eq_right h]
      simp only [w, coldHardSphereReferenceWave, inner_smul_left, inner_smul_right]
      have hEq : ⟪hardSphereZeroExtension b a (hardSphereEigenbasis b a i),
          hardSphereZeroExtension b a (hardSphereEigenbasis b a j)⟫_ℂ =
          ⟪hardSphereEigenbasis b a i, hardSphereEigenbasis b a j⟫_ℂ := rfl
      rw [hEq, (orthonormal_iff_ite.mp (hardSphereEigenbasis b a).orthonormal) i j, ite_eq_right h, mul_zero, mul_zero]
  have hEig (i : I) : scatteringTrialGram A (F i) = (P i : ℂ) • F i := by
    simp only [hF, scatteringTrialGram, ContinuousLinearMap.comp_apply, A, scatteringTrialSynthesis_single]
    apply Subtype.ext
    funext j
    rw [scatteringTrialSynthesis_adjoint_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, hInner]
    by_cases h : j = i
    · simp [h]
    · simp [h]
  have hExpansion : ∀ᵐ x ∂(volume : Measure (Configuration b)),
      HasSum (fun j ↦ ⟪F j, φ x⟫_ℂ • F j) (φ x) := by
    exact Eventually.of_forall fun x ↦ by simpa only [HilbertBasis.repr_apply_apply] using F.hasSum_repr (φ x)
  exact coldCutColumn_integral_inner_eq_gramTrace w hw φ hφ hMem hCoord F F.orthonormal P hEig hExpansion V

section PositiveTrace

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {η : Torus b.side → ℝ} (hm : Measurable η)
  (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η)) (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1)
  {K : ℝ} (hK₀ : 0 ≤ K) (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K)
  {t : ℝ} (ht : 0 ≤ t)

local notation "U" => coldPositiveCutGibbsColumn b hm hη hrange hK₀ hK ht a T
local notation "J₀" => formEmbedding b (Interaction.hardSphere a)

/-- Positive Gibbs columns read in the ambient labelled position space. -/
def coldHardSpherePositiveWave (i : I) : L := (J₀ (U i)).val

local notation "W" => coldHardSpherePositiveWave b a T hm hη hrange hK₀ hK ht

/-- Multiplication by the same positive exponential tilts all physical
Gibbs half-heat columns. -/
theorem coldHardSpherePositiveWave_ae_referenceWave :
    ∀ᵐ x ∂(volume : Measure (Configuration b)), ∀ i,
      W i x = (Real.exp (t * cutFieldSum b (fun z ↦ η z ^ 2) x / 2) : ℂ) *
        coldHardSphereReferenceWave b a T i x := by
  let _ : Countable I := countable_hardSphereEigenIndex b a
  let g := cutFieldMultiplier b (fun z ↦ η z ^ 2) t
  let G := boundedRealMultiplication g (coldPositiveCutMultiplier_memLp b hm hrange ht)
  apply ae_all_iff.mpr
  intro i
  have hW : W i = G (coldHardSphereReferenceWave b a T i) := by
    rw [coldHardSpherePositiveWave, coldPositiveCutGibbsColumn_wave, coldHardSphereReferenceWave, map_smul]
    rfl
  rw [hW]
  exact boundedRealMultiplication_ae g (coldPositiveCutMultiplier_memLp b hm hrange ht) (coldHardSphereReferenceWave b a T i)

theorem summable_coldHardSpherePositiveWave (hZ : 0 < Z) : Summable (fun i ↦ ‖W i‖ ^ 2) := by
  have hU := summable_coldPositiveCutGibbsColumn_norm_sq b hm hη hrange hK₀ hK ht a T hZ
  refine hU.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
  rw [hardSphereForm_norm_sq_eq_energy_add_wave]
  exact le_add_of_nonneg_left (quadraticEnergy_nonneg b _ _)

set_option maxHeartbeats 1900000 in
/-- The positive columns read the unnormalized tilted operator in its
actual input-side Gram spectral basis. -/
theorem coldHardSpherePositiveColumn_trace (hZ : 0 < Z) (φ : Configuration b → H)
    (hφ : AEStronglyMeasurable φ volume) (hMem : Integrable (fun x ↦ ‖φ x‖ ^ 2))
    (hMass : (∫ x, ‖φ x‖ ^ 2) = scatteringTrialSectorMass U)
    (hCoord : ∀ᵐ x ∂(volume : Measure (Configuration b)), ∀ i, φ x i = conj (W i x)) (V : H →L[ℂ] H) :
    let s := coldPositiveCutGibbsTrial b hm hη hrange hK₀ hK ht a T hZ
    let B := coldPositiveCutInputEigenvectors b hm hη hrange hK₀ hK ht a T hZ
    Integrable (fun x ↦ (⟪φ x, V (φ x)⟫_ℂ).re) ∧
      (∫ x, (⟪φ x, V (φ x)⟫_ℂ).re) =
        scatteringTrialSectorMass U * ∑' i, s.weight i * (⟪B i, V (B i)⟫_ℂ).re := by
  classical
  intro s B
  let hU := summable_coldPositiveCutGibbsColumn_norm_sq b hm hη hrange hK₀ hK ht a T hZ
  let A₀ := scatteringTrialSectorWaveSynthesis U hU
  let hA₀ := scatteringTrialSectorWaveSynthesis_compact U hU
  let A := scatteringTrialSynthesis W (summable_coldHardSpherePositiveWave b a T hm hη hrange hK₀ hK ht hZ)
  let J := (bosonicSubmodule b).subtypeL
  have hA : A = J.comp A₀ := by
    have h := scatteringTrialSynthesis_eq_filter (J.comp J₀) (ContinuousLinearMap.id ℂ L)
      U W hU (summable_coldHardSpherePositiveWave b a T hm hη hrange hK₀ hK ht hZ) (fun _ ↦ rfl)
    simpa only [A₀, scatteringTrialSectorWaveSynthesis, scatteringTrialSectorSynthesis, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.id_comp] using h.symm
  have hGram : scatteringTrialGram A = scatteringTrialGram A₀ := by
    ext x : 1
    apply ext_inner_right ℂ
    intro y
    simp only [hA, scatteringTrialGram, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rfl
  let M := formWaveSpace (A₀).adjoint
  let E := scatteringTrialGramBasis A₀ hA₀
  let weights (j : ScatteringTrialEigenIndex A₀) := scatteringTrialEigenvalue j
  have hwS : HasSum weights (scatteringTrialSectorMass U) := scatteringTrialSectorEigenvalue_hasSum U hU
  let _ : Countable (ScatteringTrialEigenIndex A₀) := by
    have hSupport : Function.support weights = univ := Set.eq_univ_of_forall
      (fun j ↦ (scatteringTrialEigenvalue_pos A₀ hA₀ j).ne')
    exact Set.countable_univ_iff.mp (hSupport ▸ hwS.summable.countable_support)
  let _ : Countable (coldPositiveCutGibbsTrial b hm hη hrange hK₀ hK ht a T hZ).Index := by
    change Countable (ScatteringTrialEigenIndex A₀)
    infer_instance
  have hEig (j : ScatteringTrialEigenIndex A₀) : scatteringTrialGram A (E j : H) = (weights j : ℂ) • (E j : H) := by
    rw [hGram]
    exact scatteringTrialGram_eigen A₀ hA₀ j
  have hExpand := coldCutColumn_ae_expansion_of_gramMass W
    (summable_coldHardSpherePositiveWave b a T hm hη hrange hK₀ hK ht hZ) φ hφ hMem hCoord
    M E weights (fun j ↦ (scatteringTrialEigenvalue_pos A₀ hA₀ j).le) hEig (hMass.symm ▸ hwS)
  have hRead := coldCutColumn_integral_inner_eq_gramTrace W
    (summable_coldHardSpherePositiveWave b a T hm hη hrange hK₀ hK ht hZ) φ hφ hMem hCoord
    B (coldPositiveCutInputEigenvectors_orthonormal b hm hη hrange hK₀ hK ht a T hZ) weights hEig hExpand V
  refine ⟨hRead.1, hRead.2.trans ?_⟩
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  have hR := (coldPositiveCutGibbsColumn_mass_pos b hm hη hrange hK₀ hK ht a T hZ).ne'
  change weights j * (⟪B j, V (B j)⟫_ℂ).re =
    scatteringTrialSectorMass U * (weights j / scatteringTrialSectorMass U * (⟪B j, V (B j)⟫_ℂ).re)
  rw [← mul_assoc, mul_comm (scatteringTrialSectorMass U), div_mul_cancel₀ _ hR]

end PositiveTrace

end
end BoseEinstein
