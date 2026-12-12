import BoseEinstein.ColdNativeBoundedCutState
import BoseEinstein.ColdNativeColumnIntegral

/-! # The bounded canonical cut as a physical spectral column density -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

open private map_canonicalLoopMeasure_closing_eq_cut from BoseEinstein.CanonicalSubperiodActualShortageReduction
open private countable_boundedEigenIndex from BoseEinstein.CanonicalTerminalBoundedPosition

noncomputable section

variable (b : Box) (v : BoundedRepulsion) (T : Temperature)

local notation "I" => BoundedEigenIndex b v
local notation "L" => ConfigurationL2 b
local notation "H" => lp (fun _ : I ↦ ℂ) 2
local notation "P" => boltzmannWeight (boundedEigenenergy b v) T
local notation "Z" => interactionPartitionFunction b (Interaction.bounded v) T

/-- The reference half-heat columns carry the square roots of the
bounded-sector Gibbs weights. -/
def coldBoundedReferenceWave (i : I) : L :=
  (Real.sqrt (P i) : ℂ) • (boundedEigenbasis b v i).val

theorem norm_sq_coldBoundedReferenceWave (i : I) :
    ‖coldBoundedReferenceWave b v T i‖ ^ 2 = P i := by
  have hU : ‖(boundedEigenbasis b v i).val‖ = 1 := (boundedEigenbasis b v).orthonormal.norm_eq_one i
  rw [coldBoundedReferenceWave, norm_smul, hU, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (boltzmannWeight_pos _ _ _).le]

theorem summable_coldBoundedReferenceWave : Summable (fun i ↦ ‖coldBoundedReferenceWave b v T i‖ ^ 2) := by
  simpa only [norm_sq_coldBoundedReferenceWave] using (boundedBoltzmannTrace b v T).1

set_option maxHeartbeats 1600000 in
/-- The canonical position law at the physical cut is the normalized
squared norm of the Gibbs column in coefficient space. -/
theorem canonicalCutLaw_eq_coldBoundedReferenceColumn (hZ : 0 < Z) (φ : Configuration b → H)
    (hCoord : ∀ᵐ x ∂(volume : Measure (Configuration b)), ∀ i,
      φ x i = conj (coldBoundedReferenceWave b v T i x)) :
    canonicalCutLaw b (.bounded v) T = (volume : Measure (Configuration b)).withDensity
      (fun x ↦ ENNReal.ofReal (‖φ x‖ ^ 2 / Z)) := by
  let _ : Countable I := countable_boundedEigenIndex b v
  let B := boundedEigenbasis b v
  let D (i : I) (X : Configuration b) := ENNReal.ofReal (P i / Z * ‖(B i).val X‖ ^ 2)
  have hMeas (i : I) : Measurable (D i) :=
    (((Lp.stronglyMeasurable (B i).val).measurable.norm.pow_const 2).const_mul _).ennreal_ofReal
  have hWave : ∀ᵐ x ∂(volume : Measure (Configuration b)), ∀ i,
      coldBoundedReferenceWave b v T i x = (Real.sqrt (P i) : ℂ) * (B i).val x := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (Real.sqrt (P i) : ℂ) (B i).val] with x hx
    exact hx
  have hD : ∀ᵐ x ∂(volume : Measure (Configuration b)), (∑' i, D i x) = ENNReal.ofReal (‖φ x‖ ^ 2 / Z) := by
    filter_upwards [hCoord, hWave] with x hx hW
    have hPt (i : I) : ‖φ x i‖ ^ 2 = P i * ‖(B i).val x‖ ^ 2 := by
      rw [hx, hW, Complex.norm_conj, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (boltzmannWeight_pos _ _ _).le]
    have hSum : HasSum (fun i ↦ ‖φ x i‖ ^ 2) (‖φ x‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (φ x)
    have hTerm (i : I) : D i x = ENNReal.ofReal (‖φ x i‖ ^ 2) / ENNReal.ofReal Z := by
      rw [← ENNReal.ofReal_div_of_pos hZ, hPt]
      exact congrArg ENNReal.ofReal (by ring)
    rw [ENNReal.ofReal_div_of_pos hZ]
    simp_rw [hTerm, div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hSum.summable, hSum.tsum_eq]
  rw [← withDensity_congr_ae hD]
  have hCut : canonicalCutLaw b (.bounded v) T = canonicalHalfPositionMeasure b (.bounded v) T := by
    rw [← map_canonicalLoopMeasure_closing_eq_cut b (.bounded v) T]
    exact map_canonicalLoopMeasure_phaseZeroConfiguration b (.bounded v) T
  rw [hCut, canonicalHalfPositionMeasure_bounded_eq_spectralSpatialMeasure, spectralSpatialMeasure]
  apply Measure.ext
  intro A hA
  rw [Measure.sum_apply _ hA, withDensity_apply _ hA]
  change (∑' i, (volume.withDensity (D i)) A) = ∫⁻ x in A, ∑' i, D i x
  simp_rw [withDensity_apply _ hA]
  exact (lintegral_tsum (fun i ↦ (hMeas i).aemeasurable)).symm

end
end BoseEinstein
