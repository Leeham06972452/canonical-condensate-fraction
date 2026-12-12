import BoseEinstein.ColdNativeBoundedCutState
import BoseEinstein.ColdCutPreparationInputEnergy

/-! # Coefficient-space Gibbs preparation for bounded repulsions -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

open private scatteringTrialCoordinateBasis scatteringTrialCoordinateBasis_apply from BoseEinstein.ScatteringTrialDensityMatrixTrace
open private scatteringTrialSectorWaveSynthesis scatteringTrialSectorWaveSynthesis_compact
  scatteringTrialSectorSynthesis from BoseEinstein.ScatteringTrialDensityMatrixSector
open private wave_norm_sq_coldBoundedPositiveCutGibbsColumn_le from BoseEinstein.ColdNativeBoundedCutState
open private coldCutFieldSum_mem_Icc from BoseEinstein.ColdCutProbeEnergy

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section PositiveState

variable (b : Box) (v : BoundedRepulsion) (T : Temperature) {η : Torus b.side → ℝ} (hm : Measurable η)
  (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
  (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
  (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) {t : ℝ} (ht : 0 ≤ t)
  (hZ : 0 < interactionPartitionFunction b (.bounded v) T)

local notation "J" => BoundedEigenIndex b v
local notation "U" => coldBoundedPositiveCutGibbsColumn b v T hm hη hrange hK₀ hK ht
local notation "hU" => summable_coldBoundedPositiveCutGibbsColumn_norm_sq b v T hm hη hrange hK₀ hK ht
local notation "A" => scatteringTrialSectorWaveSynthesis U hU
local notation "hA" => scatteringTrialSectorWaveSynthesis_compact U hU
local notation "s" => coldBoundedPositiveCutGibbsTrial b v T hm hη hrange hK₀ hK ht hZ

/-- Coefficient-space Gibbs coordinates, in the original physical energy order. -/
def coldBoundedPositiveCutInputBasis : HilbertBasis J ℂ (lp (fun _ : J ↦ ℂ) 2) :=
  scatteringTrialCoordinateBasis

/-- The occupied spectrum of the input-side Gram operator uses the same weights as the
physical tilted state. -/
def coldBoundedPositiveCutInputEigenvectors (i : (s).Index) : lp (fun _ : J ↦ ℂ) 2 :=
  (scatteringTrialGramBasis A hA i).val

set_option maxHeartbeats 1000000 in
theorem coldBoundedPositiveCutInputEigenvectors_orthonormal :
    Orthonormal ℂ (coldBoundedPositiveCutInputEigenvectors b v T hm hη hrange hK₀ hK ht hZ) := by
  exact (scatteringTrialGramBasis A hA).orthonormal.comp_linearIsometry (formWaveSpace (A).adjoint).subtypeₗᵢ

set_option maxHeartbeats 1000000 in
/-- The positive preparation's input-side thermal energy is exactly the baseline in the
physical product-rule estimate. -/
theorem coldBoundedPositiveCutInputEnergy_hasSum :
    HasSum (fun p : (s).Index × J ↦ (s).weight p.1 *
      Complex.normSq ⟪coldBoundedPositiveCutInputBasis b v p.2,
        coldBoundedPositiveCutInputEigenvectors b v T hm hη hrange hK₀ hK ht hZ p.1⟫_ℂ *
      boundedEigenenergy b v p.2) (coldBoundedPositiveCutGibbsBaseline b v T hm hη hrange hK₀ hK ht) := by
  classical
  let E := boundedEigenenergy b v
  let F := coldBoundedPositiveCutInputBasis b v
  let P := boltzmannWeight E T
  let Z := interactionPartitionFunction b (.bounded v) T
  let R := scatteringTrialSectorMass U
  let M := Real.exp (t * b.particles / 2) ^ 2
  have hR : 0 < R := coldBoundedPositiveCutGibbsColumn_mass_pos b v T hm hη hrange hK₀ hK ht hZ
  have hS : Summable (fun i ↦ E i * P i) := by
    have h := (summable_gibbsEnergyMoment E T (boundedEigenenergy_nonneg b v) hZ
      (boundedBoltzmannTrace b v (doubleTemperature T)).1).mul_right Z
    exact h.congr fun i ↦ by
      change E i * (P i / Z) * Z = _
      rw [mul_assoc, div_mul_cancel₀ _ hZ.ne']
  have hCol (i : J) : A (F i) = formEmbedding b (.bounded v) (U i) := by
    have hF : F i = lp.single 2 i (1 : ℂ) := scatteringTrialCoordinateBasis_apply i
    rw [hF]
    change (formEmbedding b (.bounded v)) (scatteringTrialSynthesis U hU (lp.single 2 i 1)) = _
    rw [scatteringTrialSynthesis_single]
  have hEnergy : Summable (fun i ↦ E i * ‖A (F i)‖ ^ 2) := by
    refine (hS.mul_right M).of_nonneg_of_le (fun i ↦ mul_nonneg (boundedEigenenergy_nonneg b v i) (sq_nonneg _)) ?_
    intro i
    rw [hCol, mul_assoc]
    exact mul_le_mul_of_nonneg_left (wave_norm_sq_coldBoundedPositiveCutGibbsColumn_le b v T hm hη hrange hK₀ hK ht i)
      (boundedEigenenergy_nonneg b v i)
  have h := preparationGram_weightedEnergy_hasSum A hA F E (boundedEigenenergy_nonneg b v) hR hEnergy
  simp_rw [hCol] at h
  exact h

set_option maxHeartbeats 1800000 in
/-- The sharp positive time-cut energy inequality for the actual tilted state, once its normalized
half-heat columns have been identified in the two bounded-observable traces. -/
theorem coldBoundedPositiveCutGibbsTrial_excessFreeEnergy_of_trace :
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    let μ := canonicalCutLaw b (.bounded v) T
    let Z' := staticFieldPartitionRatio μ S t
    let ν := staticFieldTiltedLaw μ S t
    let F := coldBoundedPositiveCutInputBasis b v
    let B := coldBoundedPositiveCutInputEigenvectors b v T hm hη hrange hK₀ hK ht hZ
    ∀ (φ : Configuration b → lp (fun _ : J ↦ ℂ) 2),
      AEStronglyMeasurable φ ν → (∀ᵐ X ∂ν, ‖φ X‖ ≤ 1) →
      (∀ V : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2,
        Integrable (fun X ↦ (⟪φ X, V (φ X)⟫_ℂ).re) ν ∧
          (∫ X, (⟪φ X, V (φ X)⟫_ℂ).re ∂ν) = ∑' i, (s).weight i * (⟪B i, V (B i)⟫_ℂ).re) →
      (∀ V : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2,
        Integrable (fun X ↦ (Z' * Real.exp (-(t * S X))) * (⟪φ X, V (φ X)⟫_ℂ).re) ν ∧
          (∫ X, (Z' * Real.exp (-(t * S X))) * (⟪φ X, V (φ X)⟫_ℂ).re ∂ν) =
            ∑' j, ((boltzmannWeight (boundedEigenenergy b v) T j) /
              interactionPartitionFunction b (.bounded v) T) * (⟪F j, V (F j)⟫_ℂ).re) →
      (s).energy - T.val * (s).entropy - canonicalFreeEnergy b (.bounded v) T ≤
        -(T.val * Real.log Z') + (T.val * t + t ^ 2 * K) * staticFieldTiltedMean μ S t := by
  intro S μ Z' ν F B φ hφ hφNorm hPrepareP hPrepareQ
  let Z := interactionPartitionFunction b (.bounded v) T
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b (.bounded v) T) :=
    isProbabilityMeasure_canonicalLoopMeasure b (.bounded v) T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  have hS : Measurable S := measurable_cutFieldSum b (hm.pow_const 2)
  have hBound (X : Configuration b) : |S X| ≤ (b.particles : ℝ) := by
    rw [abs_of_nonneg (coldCutFieldSum_mem_Icc b hrange X).1]
    exact (coldCutFieldSum_mem_Icc b hrange X).2
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_staticFieldTiltedLaw μ hS hBound t
  have hZ' : 0 < Z' := staticFieldPartitionRatio_pos μ hS hBound t
  have hI : Integrable (fun X ↦ t * S X) ν := by
    apply (integrable_const (t * b.particles)).mono' (hS.const_mul t).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro X
    rw [Real.norm_of_nonneg (mul_nonneg ht (coldCutFieldSum_mem_Icc b hrange X).1)]
    exact mul_le_mul_of_nonneg_left (coldCutFieldSum_mem_Icc b hrange X).2 ht
  have hR : 0 < scatteringTrialSectorMass U := coldBoundedPositiveCutGibbsColumn_mass_pos b v T hm hη hrange hK₀ hK ht hZ
  have hPos (i : (s).Index) : 0 < (s).weight i := div_pos (scatteringTrialEigenvalue_pos A hA i) hR
  have hEntropy : Summable (fun i ↦ (s).weight i * Real.log ((s).weight i)) := by
    apply (((s).canonicalFreeEnergy_le T).2.1).neg.congr
    intro i
    rw [Real.negMulLog]
    ring
  have hEntropyEq : (∑' i, (s).weight i * Real.log ((s).weight i)) = -(s).entropy := by
    rw [SectorSpectralTrial.entropy, ← tsum_neg]
    exact tsum_congr (fun i ↦ by rw [Real.negMulLog]; ring)
  have hGram := coldBoundedPositiveCutInputEnergy_hasSum b v T hm hη hrange hK₀ hK ht hZ
  have hGibbs := preparation_gibbsFreeEnergy_le ν φ hφ hφNorm (fun X ↦ t * S X) (hS.const_mul t) hI
    B F (coldBoundedPositiveCutInputEigenvectors_orthonormal b v T hm hη hrange hK₀ hK ht hZ)
    (s).weight hPos (s).weight_sum hEntropy T (boundedEigenenergy b v) hZ hZ' hGram.summable hPrepareP hPrepareQ
  rw [hGram.tsum_eq, hEntropyEq, integral_const_mul, integral_staticFieldTiltedLaw μ hS hBound t] at hGibbs
  have hProduct := coldBoundedPositiveCutGibbsTrial_energy_le b v T hm hη hrange hK₀ hK ht hZ
  change (s).energy - T.val * (s).entropy - (-T.val * Real.log Z) ≤ _
  linarith only [hGibbs, hProduct]

end PositiveState

end
end BoseEinstein
