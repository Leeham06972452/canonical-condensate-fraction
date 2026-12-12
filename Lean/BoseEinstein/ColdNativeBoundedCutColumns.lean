import BoseEinstein.ColdNativeBoundedCutDensity
import BoseEinstein.ColdNativeColumnIntegral
import BoseEinstein.ColdNativeBoundedCutInputEnergy

/-! # Physical position columns of the bounded-repulsion cut -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

open private map_canonicalLoopMeasure_closing_eq_cut from BoseEinstein.CanonicalSubperiodActualShortageReduction
open private countable_boundedEigenIndex from BoseEinstein.CanonicalTerminalBoundedPosition
open private scatteringTrialCoordinateBasis scatteringTrialCoordinateBasis_apply from BoseEinstein.ScatteringTrialDensityMatrixTrace
open private scatteringTrialSectorWaveSynthesis scatteringTrialSectorWaveSynthesis_compact
  scatteringTrialSectorSynthesis from BoseEinstein.ScatteringTrialDensityMatrixSector

noncomputable section

variable (b : Box) (v : BoundedRepulsion) (T : Temperature)

local notation "I" => BoundedEigenIndex b v
local notation "L" => ConfigurationL2 b
local notation "H" => lp (fun _ : I ↦ ℂ) 2
local notation "P" => boltzmannWeight (boundedEigenenergy b v) T
local notation "Z" => interactionPartitionFunction b (Interaction.bounded v) T


set_option maxHeartbeats 1350000 in
/-- The unweighted columns read the physical Gibbs operator in its original
energy coordinates. -/
theorem coldBoundedReferenceColumn_trace (φ : Configuration b → H)
    (hφ : AEStronglyMeasurable φ volume) (hMem : Integrable (fun x ↦ ‖φ x‖ ^ 2))
    (hCoord : ∀ᵐ x ∂(volume : Measure (Configuration b)), ∀ i,
      φ x i = conj (coldBoundedReferenceWave b v T i x)) (V : H →L[ℂ] H) :
    Integrable (fun x ↦ (⟪φ x, V (φ x)⟫_ℂ).re) ∧
      (∫ x, (⟪φ x, V (φ x)⟫_ℂ).re) = ∑' i, P i *
        (⟪coldBoundedPositiveCutInputBasis b v i, V (coldBoundedPositiveCutInputBasis b v i)⟫_ℂ).re := by
  classical
  let _ : Countable I := countable_boundedEigenIndex b v
  let F := coldBoundedPositiveCutInputBasis b v
  let w := coldBoundedReferenceWave b v T
  let hw := summable_coldBoundedReferenceWave b v T
  let A := scatteringTrialSynthesis w hw
  have hF (i : I) : F i = lp.single 2 i (1 : ℂ) := scatteringTrialCoordinateBasis_apply i
  have hInner (i j : I) : ⟪w i, w j⟫_ℂ = if i = j then (P j : ℂ) else 0 := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K]
      change ((‖w i‖ : ℝ) : ℂ) ^ 2 = _
      rw [← Complex.ofReal_pow]
      exact congrArg Complex.ofReal (norm_sq_coldBoundedReferenceWave b v T i)
    · rw [ite_eq_right h]
      simp only [w, coldBoundedReferenceWave, inner_smul_left, inner_smul_right]
      have hEq : ⟪(boundedEigenbasis b v i).val, (boundedEigenbasis b v j).val⟫_ℂ =
          ⟪boundedEigenbasis b v i, boundedEigenbasis b v j⟫_ℂ := rfl
      rw [hEq, (orthonormal_iff_ite.mp (boundedEigenbasis b v).orthonormal) i j, ite_eq_right h, mul_zero, mul_zero]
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

local notation "U" => coldBoundedPositiveCutGibbsColumn b v T hm hη hrange hK₀ hK ht
local notation "J₀" => formEmbedding b (Interaction.bounded v)

/-- Positive Gibbs columns read in the ambient labelled position space. -/
def coldBoundedPositiveWave (i : I) : L := (J₀ (U i)).val

local notation "W" => coldBoundedPositiveWave b v T hm hη hrange hK₀ hK ht

/-- Multiplication by the same positive exponential tilts all physical
Gibbs half-heat columns. -/
theorem coldBoundedPositiveWave_ae_referenceWave :
    ∀ᵐ x ∂(volume : Measure (Configuration b)), ∀ i,
      W i x = (Real.exp (t * cutFieldSum b (fun z ↦ η z ^ 2) x / 2) : ℂ) *
        coldBoundedReferenceWave b v T i x := by
  let _ : Countable I := countable_boundedEigenIndex b v
  let g := cutFieldMultiplier b (fun z ↦ η z ^ 2) t
  let G := boundedRealMultiplication g (coldPositiveCutMultiplier_memLp b hm hrange ht)
  apply ae_all_iff.mpr
  intro i
  have hW : W i = G (coldBoundedReferenceWave b v T i) := by
    rw [coldBoundedPositiveWave, coldBoundedPositiveCutGibbsColumn_wave, coldBoundedReferenceWave, map_smul]
  rw [hW]
  exact boundedRealMultiplication_ae g (coldPositiveCutMultiplier_memLp b hm hrange ht) (coldBoundedReferenceWave b v T i)

theorem summable_coldBoundedPositiveWave : Summable (fun i ↦ ‖W i‖ ^ 2) := by
  have hU := summable_coldBoundedPositiveCutGibbsColumn_norm_sq b v T hm hη hrange hK₀ hK ht
  refine hU.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
  -- This summability bound uses only continuity of the physical embedding.
  have hW : ‖W i‖ ≤ ‖U i‖ := by
    change ‖(J₀ (U i)).val‖ ≤ ‖(U i).val‖
    rw [formEmbedding_val]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hilbertJet_norm_sq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) hW 2

set_option maxHeartbeats 1900000 in
/-- The positive columns read the unnormalized tilted operator in its
actual input-side Gram spectral basis. -/
theorem coldBoundedPositiveColumn_trace (hZ : 0 < Z) (φ : Configuration b → H)
    (hφ : AEStronglyMeasurable φ volume) (hMem : Integrable (fun x ↦ ‖φ x‖ ^ 2))
    (hMass : (∫ x, ‖φ x‖ ^ 2) = scatteringTrialSectorMass U)
    (hCoord : ∀ᵐ x ∂(volume : Measure (Configuration b)), ∀ i, φ x i = conj (W i x)) (V : H →L[ℂ] H) :
    let s := coldBoundedPositiveCutGibbsTrial b v T hm hη hrange hK₀ hK ht hZ
    let B := coldBoundedPositiveCutInputEigenvectors b v T hm hη hrange hK₀ hK ht hZ
    Integrable (fun x ↦ (⟪φ x, V (φ x)⟫_ℂ).re) ∧
      (∫ x, (⟪φ x, V (φ x)⟫_ℂ).re) =
        scatteringTrialSectorMass U * ∑' i, s.weight i * (⟪B i, V (B i)⟫_ℂ).re := by
  classical
  intro s B
  let hU := summable_coldBoundedPositiveCutGibbsColumn_norm_sq b v T hm hη hrange hK₀ hK ht
  let A₀ := scatteringTrialSectorWaveSynthesis U hU
  let hA₀ := scatteringTrialSectorWaveSynthesis_compact U hU
  let A := scatteringTrialSynthesis W (summable_coldBoundedPositiveWave b v T hm hη hrange hK₀ hK ht)
  let J := (bosonicSubmodule b).subtypeL
  have hA : A = J.comp A₀ := by
    have h := scatteringTrialSynthesis_eq_filter (J.comp J₀) (ContinuousLinearMap.id ℂ L)
      U W hU (summable_coldBoundedPositiveWave b v T hm hη hrange hK₀ hK ht) (fun _ ↦ rfl)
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
  let _ : Countable (coldBoundedPositiveCutGibbsTrial b v T hm hη hrange hK₀ hK ht hZ).Index := by
    change Countable (ScatteringTrialEigenIndex A₀)
    infer_instance
  have hEig (j : ScatteringTrialEigenIndex A₀) : scatteringTrialGram A (E j : H) = (weights j : ℂ) • (E j : H) := by
    rw [hGram]
    exact scatteringTrialGram_eigen A₀ hA₀ j
  have hExpand := coldCutColumn_ae_expansion_of_gramMass W
    (summable_coldBoundedPositiveWave b v T hm hη hrange hK₀ hK ht) φ hφ hMem hCoord
    M E weights (fun j ↦ (scatteringTrialEigenvalue_pos A₀ hA₀ j).le) hEig (hMass.symm ▸ hwS)
  have hRead := coldCutColumn_integral_inner_eq_gramTrace W
    (summable_coldBoundedPositiveWave b v T hm hη hrange hK₀ hK ht) φ hφ hMem hCoord
    B (coldBoundedPositiveCutInputEigenvectors_orthonormal b v T hm hη hrange hK₀ hK ht hZ) weights hEig hExpand V
  refine ⟨hRead.1, hRead.2.trans ?_⟩
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  have hR := (coldBoundedPositiveCutGibbsColumn_mass_pos b v T hm hη hrange hK₀ hK ht hZ).ne'
  change weights j * (⟪B j, V (B j)⟫_ℂ).re =
    scatteringTrialSectorMass U * (weights j / scatteringTrialSectorMass U * (⟪B j, V (B j)⟫_ℂ).re)
  rw [← mul_assoc, mul_comm (scatteringTrialSectorMass U), div_mul_cancel₀ _ hR]

end PositiveTrace

end
end BoseEinstein
