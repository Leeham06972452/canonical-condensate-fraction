import BoseEinstein.ColdCutPreparationGibbs
import BoseEinstein.ColdNativePositiveCutEnergy

/-! # The coefficient-space energy of a positive Gibbs preparation -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

open private coldCut_gram_coordinates_hasSum from BoseEinstein.ColdCutProbeTiltState
open private scatteringTrialCoordinateBasis scatteringTrialCoordinateBasis_apply from BoseEinstein.ScatteringTrialDensityMatrixTrace
open private scatteringTrialSectorWaveSynthesis scatteringTrialSectorWaveSynthesis_compact
  scatteringTrialSectorSynthesis from BoseEinstein.ScatteringTrialDensityMatrixSector
open private wave_norm_sq_coldPositiveCutGibbsColumn_le from BoseEinstein.ColdNativePositiveCutEnergy
open private coldCutFieldSum_mem_Icc from BoseEinstein.ColdCutProbeEnergy

noncomputable section

variable {C H J : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C] [CompleteSpace C]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The energy read from the input Gram eigenvectors is the original energy-weighted sum of
column norms. The two spectral coordinates are summable together. -/
theorem preparationGram_weightedEnergy_hasSum (A : C →L[ℂ] H) (hA : IsCompactOperator A)
    (F : HilbertBasis J ℂ C) (E : J → ℝ) (hE : ∀ j, 0 ≤ E j)
    {R : ℝ} (hR : 0 < R) (hEnergy : Summable (fun j ↦ E j * ‖A (F j)‖ ^ 2)) :
    HasSum (fun p : ScatteringTrialEigenIndex A × J ↦
      (scatteringTrialEigenvalue p.1 / R) *
        Complex.normSq ⟪F p.2, (scatteringTrialGramBasis A hA p.1 : C)⟫_ℂ * E p.2)
      ((∑' j, E j * ‖A (F j)‖ ^ 2) / R) := by
  let I := ScatteringTrialEigenIndex A
  let B := scatteringTrialGramBasis A hA
  let G (p : I × J) := (scatteringTrialEigenvalue p.1 / R) * Complex.normSq ⟪F p.2, (B p.1 : C)⟫_ℂ * E p.2
  have hCol (j : J) : HasSum (fun i ↦ G (i, j)) ((E j * ‖A (F j)‖ ^ 2) / R) := by
    have h := ((coldCut_gram_coordinates_hasSum A hA (F j)).mul_left (E j)).div_const R
    refine h.congr_fun (fun i ↦ ?_)
    dsimp only [G]
    rw [Complex.normSq_eq_norm_sq, norm_inner_symm (𝕜 := ℂ) (F j)]
    ring
  let σ := Equiv.prodComm J I
  have hS : Summable (G ∘ σ) := (summable_prod_of_nonneg (fun (p : J × I) ↦
    mul_nonneg (mul_nonneg (div_nonneg (scatteringTrialEigenvalue_pos A hA p.2).le hR.le)
      (Complex.normSq_nonneg _)) (hE p.1))).mpr
    ⟨fun j ↦ (hCol j).summable, (hEnergy.div_const R).congr (fun j ↦ (hCol j).tsum_eq.symm)⟩
  have hEq : (∑' p, (G ∘ σ) p) = (∑' j, E j * ‖A (F j)‖ ^ 2) / R := by
    rw [hS.tsum_prod, ← tsum_div_const]
    exact tsum_congr (fun j ↦ (hCol j).tsum_eq)
  exact σ.hasSum_iff.mp (hEq ▸ hS.hasSum)

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section PositiveState

variable (b : Box) {η : Torus b.side → ℝ} (hm : Measurable η)
  (hη : ContDiff ℝ smoothOrder (coldProbeLift b.side η))
  (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1) {K : ℝ} (hK₀ : 0 ≤ K)
  (hK : ∀ x, (∑ j, coldProbePartial b.side η j x ^ 2) ≤ K) {t : ℝ} (ht : 0 ≤ t)
  (a : {a : ℝ // 0 < a}) (T : Temperature) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)

local notation "J" => HardSphereEigenIndex b a
local notation "U" => coldPositiveCutGibbsColumn b hm hη hrange hK₀ hK ht a T
local notation "hU" => summable_coldPositiveCutGibbsColumn_norm_sq b hm hη hrange hK₀ hK ht a T hZ
local notation "A" => scatteringTrialSectorWaveSynthesis U hU
local notation "hA" => scatteringTrialSectorWaveSynthesis_compact U hU
local notation "s" => coldPositiveCutGibbsTrial b hm hη hrange hK₀ hK ht a T hZ

/-- Coefficient-space Gibbs coordinates, in the original physical energy order. -/
def coldPositiveCutInputBasis : HilbertBasis J ℂ (lp (fun _ : J ↦ ℂ) 2) :=
  scatteringTrialCoordinateBasis

/-- The occupied spectrum of the input-side Gram operator uses the same weights as the
physical tilted state. -/
def coldPositiveCutInputEigenvectors (i : (s).Index) : lp (fun _ : J ↦ ℂ) 2 :=
  (scatteringTrialGramBasis A hA i).val

set_option maxHeartbeats 1000000 in
theorem coldPositiveCutInputEigenvectors_orthonormal :
    Orthonormal ℂ (coldPositiveCutInputEigenvectors b hm hη hrange hK₀ hK ht a T hZ) := by
  exact (scatteringTrialGramBasis A hA).orthonormal.comp_linearIsometry (formWaveSpace (A).adjoint).subtypeₗᵢ

set_option maxHeartbeats 1000000 in
/-- The positive preparation's input-side thermal energy is exactly the baseline in the
physical product-rule estimate. -/
theorem coldPositiveCutInputEnergy_hasSum :
    HasSum (fun p : (s).Index × J ↦ (s).weight p.1 *
      Complex.normSq ⟪coldPositiveCutInputBasis b a p.2,
        coldPositiveCutInputEigenvectors b hm hη hrange hK₀ hK ht a T hZ p.1⟫_ℂ *
      hardSphereEigenenergy b a p.2) (coldPositiveCutGibbsBaseline b hm hη hrange hK₀ hK ht a T) := by
  classical
  let E := hardSphereEigenenergy b a
  let F := coldPositiveCutInputBasis b a
  let P := boltzmannWeight E T
  let Z := interactionPartitionFunction b (.hardSphere a) T
  let R := scatteringTrialSectorMass U
  let M := Real.exp (t * b.particles / 2) ^ 2
  have hR : 0 < R := coldPositiveCutGibbsColumn_mass_pos b hm hη hrange hK₀ hK ht a T hZ
  have hS : Summable (fun i ↦ E i * P i) := by
    have h := (summable_gibbsEnergyMoment E T (hardSphereEigenenergy_nonneg b a) hZ
      (hardSphereBoltzmannTrace b a (doubleTemperature T)).1).mul_right Z
    exact h.congr fun i ↦ by
      change E i * (P i / Z) * Z = _
      rw [mul_assoc, div_mul_cancel₀ _ hZ.ne']
  have hCol (i : J) : A (F i) = formEmbedding b (.hardSphere a) (U i) := by
    have hF : F i = lp.single 2 i (1 : ℂ) := scatteringTrialCoordinateBasis_apply i
    rw [hF]
    change (formEmbedding b (.hardSphere a)) (scatteringTrialSynthesis U hU (lp.single 2 i 1)) = _
    rw [scatteringTrialSynthesis_single]
  have hEnergy : Summable (fun i ↦ E i * ‖A (F i)‖ ^ 2) := by
    refine (hS.mul_right M).of_nonneg_of_le (fun i ↦ mul_nonneg (hardSphereEigenenergy_nonneg b a i) (sq_nonneg _)) ?_
    intro i
    rw [hCol, mul_assoc]
    exact mul_le_mul_of_nonneg_left (wave_norm_sq_coldPositiveCutGibbsColumn_le b hm hη hrange hK₀ hK ht a T i)
      (hardSphereEigenenergy_nonneg b a i)
  have h := preparationGram_weightedEnergy_hasSum A hA F E (hardSphereEigenenergy_nonneg b a) hR hEnergy
  simp_rw [hCol] at h
  exact h

set_option maxHeartbeats 1800000 in
/-- The sharp positive time-cut energy inequality for the actual tilted state, once its normalized
half-heat columns have been identified in the two bounded-observable traces. -/
theorem coldPositiveCutGibbsTrial_excessFreeEnergy_of_trace :
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    let μ := canonicalCutLaw b (.hardSphere a) T
    let Z' := staticFieldPartitionRatio μ S t
    let ν := staticFieldTiltedLaw μ S t
    let F := coldPositiveCutInputBasis b a
    let B := coldPositiveCutInputEigenvectors b hm hη hrange hK₀ hK ht a T hZ
    ∀ (φ : Configuration b → lp (fun _ : J ↦ ℂ) 2),
      AEStronglyMeasurable φ ν → (∀ᵐ X ∂ν, ‖φ X‖ ≤ 1) →
      (∀ V : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2,
        Integrable (fun X ↦ (⟪φ X, V (φ X)⟫_ℂ).re) ν ∧
          (∫ X, (⟪φ X, V (φ X)⟫_ℂ).re ∂ν) = ∑' i, (s).weight i * (⟪B i, V (B i)⟫_ℂ).re) →
      (∀ V : lp (fun _ : J ↦ ℂ) 2 →L[ℂ] lp (fun _ : J ↦ ℂ) 2,
        Integrable (fun X ↦ (Z' * Real.exp (-(t * S X))) * (⟪φ X, V (φ X)⟫_ℂ).re) ν ∧
          (∫ X, (Z' * Real.exp (-(t * S X))) * (⟪φ X, V (φ X)⟫_ℂ).re ∂ν) =
            ∑' j, ((boltzmannWeight (hardSphereEigenenergy b a) T j) /
              interactionPartitionFunction b (.hardSphere a) T) * (⟪F j, V (F j)⟫_ℂ).re) →
      (s).energy - T.val * (s).entropy - canonicalFreeEnergy b (.hardSphere a) T ≤
        -(T.val * Real.log Z') + (T.val * t + t ^ 2 * K) * staticFieldTiltedMean μ S t := by
  intro S μ Z' ν F B φ hφ hφNorm hPrepareP hPrepareQ
  let Z := interactionPartitionFunction b (.hardSphere a) T
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b (.hardSphere a) T) :=
    isProbabilityMeasure_canonicalLoopMeasure b (.hardSphere a) T hZ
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
  have hR : 0 < scatteringTrialSectorMass U := coldPositiveCutGibbsColumn_mass_pos b hm hη hrange hK₀ hK ht a T hZ
  have hPos (i : (s).Index) : 0 < (s).weight i := div_pos (scatteringTrialEigenvalue_pos A hA i) hR
  have hEntropy : Summable (fun i ↦ (s).weight i * Real.log ((s).weight i)) := by
    apply (((s).canonicalFreeEnergy_le T).2.1).neg.congr
    intro i
    rw [Real.negMulLog]
    ring
  have hEntropyEq : (∑' i, (s).weight i * Real.log ((s).weight i)) = -(s).entropy := by
    rw [SectorSpectralTrial.entropy, ← tsum_neg]
    exact tsum_congr (fun i ↦ by rw [Real.negMulLog]; ring)
  have hGram := coldPositiveCutInputEnergy_hasSum b hm hη hrange hK₀ hK ht a T hZ
  have hGibbs := preparation_gibbsFreeEnergy_le ν φ hφ hφNorm (fun X ↦ t * S X) (hS.const_mul t) hI
    B F (coldPositiveCutInputEigenvectors_orthonormal b hm hη hrange hK₀ hK ht a T hZ)
    (s).weight hPos (s).weight_sum hEntropy T (hardSphereEigenenergy b a) hZ hZ' hGram.summable hPrepareP hPrepareQ
  rw [hGram.tsum_eq, hEntropyEq, integral_const_mul, integral_staticFieldTiltedLaw μ hS hBound t] at hGibbs
  have hProduct := coldPositiveCutGibbsTrial_energy_le b hm hη hrange hK₀ hK ht a T hZ
  change (s).energy - T.val * (s).entropy - (-T.val * Real.log Z) ≤ _
  linarith only [hGibbs, hProduct]

end PositiveState

end
end BoseEinstein
