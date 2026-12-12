import BoseEinstein.SharpScatteringCanonicalLocalization
import BoseEinstein.SharpScatteringCartesianRestriction

/-!
# Spectral transfer of the local shell cutoff bound
-/

namespace BoseEinstein

open Filter Function MeasureTheory Set
open scoped Classical ENNReal NNReal InnerProductSpace
open private canonicalBoundedForm_wave from BoseEinstein.CanonicalBoundedTranslationCovariance

noncomputable section

variable {b : Box} {v : Interaction} {Q : Set (Fin 3 → ℝ)}
  (hQ : MeasurableSet Q) (hSub : Q ⊆ localHalfOpenCube 0 b.side.val)
  [IsFiniteMeasure ((volume : Measure (Fin 3 → ℝ)).restrict Q)]
  {I J : Finset (Fin b.particles) → Type*} [∀ S, Countable (I S)]
  (A : ∀ S, HilbertBasis (I S) ℂ (Lp ℂ 2 (cutInsideMeasure b S Q)))
  (B : ∀ S, HilbertBasis (J S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S Q)))

include A in
/-- A quadratic-form bound on pure-wave Cartesian cut expectations
persists for the countable spectral mixture in the canonical state. -/
theorem SectorSpectralTrial.cartesianCutSpectralExpectation_le_observable_of_wave
    (s : SectorSpectralTrial b v) (T : ConfigurationL2 b →L[ℂ] ConfigurationL2 b)
    (U : CartesianCutFock Q →L[ℂ] CartesianCutFock Q)
    (hWave : ∀ f, (cartesianCutWaveExpectation b hQ hSub B f U).re ≤ (⟪f, T f⟫_ℂ).re) :
    (cartesianCutSpectralExpectation b hQ hSub B s.weight
      (fun i ↦ (formEmbedding b v (s.state i)).val) U).re ≤ s.sharpScatteringObservableMean T := by
  let ψ (i : s.Index) := (formEmbedding b v (s.state i)).val
  let w := s.weight
  let p (i : s.Index) := (w i : ℂ) • cartesianCutWaveExpectation b hQ hSub B (ψ i)
  let q (i : s.Index) := (w i : ℂ) • vectorExpectation (ψ i)
  let evalLocal := Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ U).restrictScalars ℝ)
  let evalGlobal := Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ T).restrictScalars ℝ)
  have hψ (i : s.Index) : ‖ψ i‖ = 1 := s.orthonormal_state.norm_eq_one i
  have hP : Summable p := by
    refine Summable.of_norm_bounded s.weight_sum.summable (fun i ↦ ?_)
    rw [show ‖p i‖ = ‖(w i : ℂ)‖ * ‖cartesianCutWaveExpectation b hQ hSub B (ψ i)‖ from norm_smul _ _,
      Complex.norm_real, Real.norm_of_nonneg (s.weight_nonneg i)]
    refine mul_le_of_le_one_right (s.weight_nonneg i) ((norm_cartesianCutWaveExpectation_le b hQ hSub A B _).trans_eq ?_)
    rw [hψ, one_pow]
  have hQsum : Summable q := by
    refine Summable.of_norm_bounded s.weight_sum.summable (fun i ↦ ?_)
    rw [show ‖q i‖ = ‖(w i : ℂ)‖ * ‖vectorExpectation (ψ i)‖ from norm_smul _ _,
      Complex.norm_real, Real.norm_of_nonneg (s.weight_nonneg i)]
    exact mul_le_of_le_one_right (s.weight_nonneg i) ((norm_vectorExpectation_le _).trans_eq (by rw [hψ, one_pow]))
  have hLEq (i : s.Index) : evalLocal (p i) = w i * (cartesianCutWaveExpectation b hQ hSub B (ψ i) U).re := by
    change ((w i : ℂ) * cartesianCutWaveExpectation b hQ hSub B (ψ i) U).re = _
    exact Complex.re_ofReal_mul _ _
  have hREq (i : s.Index) : evalGlobal (q i) = w i * (⟪ψ i, T (ψ i)⟫_ℂ).re := by
    change ((w i : ℂ) * vectorExpectation (ψ i) T).re = _
    rw [vectorExpectation_apply, Complex.re_ofReal_mul]
  change evalLocal (∑' i, p i) ≤ ∑' i, w i * (⟪ψ i, T (ψ i)⟫_ℂ).re
  rw [evalLocal.map_tsum hP]
  simp_rw [← hREq]
  apply (evalLocal.summable hP).tsum_le_tsum _ (evalGlobal.summable hQsum)
  intro i
  rw [hLEq, hREq]
  exact mul_le_mul_of_nonneg_left (hWave (ψ i)) (s.weight_nonneg i)

section AnnularCanonical

variable {l : ℝ} (hl : 0 < l) (hL : 1 + 6 * l ≤ b.side.val)

local notation "R" => annularScatteringCutCube l
local notation "hR" => measurableSet_annularScatteringCutCube l
local notation "hFit" => annularScatteringCutCube_subset_fundamental b.side hL
local notation "P" => localTorusPositionLift b.side ⁻¹' annularScatteringPartnerCube l
set_option quotPrecheck false in
local notation "hP" => (measurePreserving_localTorusPositionLift b.side).measurable (measurableSet_localHalfOpenCube _ _)

variable {I' J' : Finset (Fin b.particles) → Type*} [∀ S, Countable (I' S)]
  (E : ∀ S, HilbertBasis (I' S) ℂ (Lp ℂ 2 (cutInsideMeasure b S (annularScatteringCutCube l))))
  (G : ∀ S, HilbertBasis (J' S) ℂ (Lp ℂ 2 (cutOutsideMeasure b S (annularScatteringCutCube l))))

include E in
/-- Every local particle-number cutoff of the actual bounded canonical
state is dominated by the shell observable in the normalized energy bound. -/
theorem canonicalBoundedCartesianCut_annularTruncation_le (w : BoundedRepulsion) (T : Temperature) (N : ℕ)
    (hChart : ∀ x ∈ R, ∀ y ∈ R, positionDisplacementNorm (x - y) < b.side.val / 2) :
    (canonicalCartesianCutExpectation b (Q := R) hR hFit G (.bounded w) T
      (annularScatteringCartesianTruncation hl N)).re ≤
      (canonicalBoundedSectorTrial b w T).sharpScatteringObservableMean
        (annularScatteringWindowOperator b hl (torusShellUnitCube b.side) (measurableSet_torusShellUnitCube b.side)) := by
  let s := canonicalBoundedSectorTrial b w T
  have h := s.cartesianCutSpectralExpectation_le_observable_of_wave hR hFit E G
    (annularScatteringWindowOperator b hl P hP) (annularScatteringCartesianTruncation hl N)
    (fun g ↦ cartesianCutWaveExpectation_annularTruncation_le hl hL G E g N hChart)
  rw [s.annularScattering_shiftedUnitCube_eq (canonicalBoundedSectorTrial_waveCovariance b w T) hl hL] at h
  change (cartesianCutSpectralExpectation b (Q := R) hR hFit G (gibbsEnergyWeight (boundedEigenenergy b w) T)
    (fun i ↦ (boundedEigenbasis b w i).val) (annularScatteringCartesianTruncation hl N)).re ≤ _
  simpa only [s, canonicalBoundedSectorTrial, canonicalBoundedForm_wave] using h

include E in
/-- The same cutoff domination for the physical hard-sphere Gibbs state. -/
theorem canonicalHardSphereCartesianCut_annularTruncation_le (a : SideLength) (T : Temperature) (N : ℕ)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hChart : ∀ x ∈ R, ∀ y ∈ R, positionDisplacementNorm (x - y) < b.side.val / 2) :
    (canonicalCartesianCutExpectation b (Q := R) hR hFit G (.hardSphere a) T
      (annularScatteringCartesianTruncation hl N)).re ≤
      (canonicalHardSphereSectorTrial b a T hZ).sharpScatteringObservableMean
        (annularScatteringWindowOperator b hl (torusShellUnitCube b.side) (measurableSet_torusShellUnitCube b.side)) := by
  let s := canonicalHardSphereSectorTrial b a T hZ
  have h := s.cartesianCutSpectralExpectation_le_observable_of_wave hR hFit E G
    (annularScatteringWindowOperator b hl P hP) (annularScatteringCartesianTruncation hl N)
    (fun g ↦ cartesianCutWaveExpectation_annularTruncation_le hl hL G E g N hChart)
  rw [s.annularScattering_shiftedUnitCube_eq (canonicalHardSphereSectorTrial_waveCovariance b a T hZ) hl hL] at h
  have hWave (i : HardSphereEigenIndex b a) : (formEmbedding b (.hardSphere a) (hardSphereEigenform b a i)).val =
      (hardSphereEigenvector b a i).val := congrArg (fun t : HardSphereL2 b a.val ↦ t.val.val)
        (hardSphereFormEmbedding_hardSphereEigenform b a i)
  change (cartesianCutSpectralExpectation b (Q := R) hR hFit G (gibbsEnergyWeight (hardSphereEigenenergy b a) T)
    (fun i ↦ (hardSphereEigenvector b a i).val) (annularScatteringCartesianTruncation hl N)).re ≤ _
  simpa only [s, canonicalHardSphereSectorTrial, hWave] using h

end AnnularCanonical

end
end BoseEinstein
