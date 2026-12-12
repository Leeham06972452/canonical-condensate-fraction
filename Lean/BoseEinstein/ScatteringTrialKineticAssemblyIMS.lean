import BoseEinstein.ScatteringTrialKineticAssembly
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Kinetic double commutator of the Jastrow multiplier

For the real kinetic form, the product rule cancels the terms that
differentiate either one or both copies of the reference wave.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {ι d E H : Type*} [Fintype ι] [LinearOrder ι] [Fintype d]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem sum_sq_apply_dual (e : OrthonormalBasis d ℝ E) (D : E →L[ℝ] ℝ) :
    (∑ a, D (e a) ^ 2) = ‖D‖ ^ 2 := by
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective D
  rw [(InnerProductSpace.toDual ℝ E).norm_map]
  simp_rw [InnerProductSpace.toDual_apply_apply]
  exact e.sum_sq_inner_left y

omit [CompleteSpace E] in
/-- Product rule cancellation in one derivative direction. -/
theorem scatteringTrial_derivative_mul_sub_pairing (G : E → ℝ) (ψ : E → H) (x u : E)
    (hG : DifferentiableAt ℝ G x) (hψ : DifferentiableAt ℝ ψ x) :
    ‖fderiv ℝ (fun y ↦ G y • ψ y) x u‖ ^ 2 -
        ⟪fderiv ℝ ψ x u, fderiv ℝ (fun y ↦ (G y * G y) • ψ y) x u⟫ =
      (fderiv ℝ G x u) ^ 2 * ‖ψ x‖ ^ 2 := by
  change ‖fderiv ℝ (G • ψ) x u‖ ^ 2 -
      ⟪fderiv ℝ ψ x u, fderiv ℝ ((G * G) • ψ) x u⟫ = _
  rw [(hG.hasFDerivAt.smul hψ.hasFDerivAt).fderiv,
    ((hG.hasFDerivAt.mul hG.hasFDerivAt).smul hψ.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Pi.mul_apply, smul_eq_mul, norm_add_sq_real,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- The pointwise real kinetic form in an orthonormal coordinate frame. -/
def scatteringTrialKineticPairing (e : OrthonormalBasis d ℝ E)
    (ψ φ : (ι → E) → H) (X : ι → E) : ℝ :=
  ∑ i, ∑ a, ⟪fderiv ℝ (fun y ↦ ψ (Function.update X i y)) (X i) (e a),
    fderiv ℝ (fun y ↦ φ (Function.update X i y)) (X i) (e a)⟫

/-- A power of the real Jastrow multiplier applied to a wave. -/
def scatteringTrialMultiply (f : E → ℝ) (k : ℕ) (ψ : (ι → E) → H) (X : ι → E) : H :=
  scatteringTrialFactor f X ^ k • ψ X

/-- The pointwise kinetic double commutator is the wave density times
the sum of squared Jastrow gradients. -/
theorem scatteringTrial_kineticPairing_sub
    (e : OrthonormalBasis d ℝ E) {f : E → ℝ} (hEven : ∀ x, f (-x) = f x)
    (ψ : (ι → E) → H) (X : ι → E)
    (hDiff : ∀ i j, j ≠ i → DifferentiableAt ℝ f (X i - X j))
    (hψ : ∀ i, DifferentiableAt ℝ (fun y ↦ ψ (Function.update X i y)) (X i)) :
    scatteringTrialKineticPairing e (scatteringTrialMultiply f 1 ψ) (scatteringTrialMultiply f 1 ψ) X -
      scatteringTrialKineticPairing e ψ (scatteringTrialMultiply f 2 ψ) X =
      (∑ i, scatteringTrialParticleGradient f X i ^ 2) * ‖ψ X‖ ^ 2 := by
  unfold scatteringTrialKineticPairing
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  have h (a : d) := scatteringTrial_derivative_mul_sub_pairing
    (fun y ↦ scatteringTrialFactor f (Function.update X i y))
    (fun y ↦ ψ (Function.update X i y)) (X i) (e a)
    (hasFDerivAt_scatteringTrialFactor_update hEven X i (hDiff i)).differentiableAt (hψ i)
  simp only [Function.update_eq_self] at h
  have hOne (y : E) : scatteringTrialMultiply f 1 ψ (Function.update X i y) =
      scatteringTrialFactor f (Function.update X i y) • ψ (Function.update X i y) := by
    rw [scatteringTrialMultiply, pow_one]
  have hTwo (y : E) : scatteringTrialMultiply f 2 ψ (Function.update X i y) =
      (scatteringTrialFactor f (Function.update X i y) *
        scatteringTrialFactor f (Function.update X i y)) • ψ (Function.update X i y) := by
    rw [scatteringTrialMultiply, pow_two]
  simp_rw [hOne, hTwo, real_inner_self_eq_norm_sq, h]
  rw [← Finset.sum_mul, sum_sq_apply_dual]
  rfl

/-- Kinetic and potential density of the tilted wave. -/
def scatteringTrialTiltedEnergyDensity (e : OrthonormalBasis d ℝ E) (f v : E → ℝ)
    (c : ℝ) (ψ : (ι → E) → H) (X : ι → E) : ℝ :=
  c * scatteringTrialKineticPairing e (scatteringTrialMultiply f 1 ψ)
      (scatteringTrialMultiply f 1 ψ) X +
    (∑ p ∈ scatteringTrialPairs ι, v (X p.1 - X p.2)) * ‖scatteringTrialMultiply f 1 ψ X‖ ^ 2

/-- The kinetic reference pairing with the squared multiplier. -/
def scatteringTrialReferenceKineticDensity (e : OrthonormalBasis d ℝ E) (f : E → ℝ)
    (c : ℝ) (ψ : (ι → E) → H) (X : ι → E) : ℝ :=
  c * scatteringTrialKineticPairing e ψ (scatteringTrialMultiply f 2 ψ) X

/-- The exact integrated cost after subtracting the kinetic reference
pairing. Integrating over a law on both wave indices and configurations
also gives the identity for a mixture. -/
theorem scatteringTrial_integral_energy_sub_kinetic
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : Ω → ℕ} (X : (ω : Ω) → Fin (N ω) → E)
    (e : OrthonormalBasis d ℝ E) {f v : E → ℝ} (c : ℝ) (hEven : ∀ x, f (-x) = f x)
    (ψ : (ω : Ω) → (Fin (N ω) → E) → H)
    (hDiff : ∀ᵐ ω ∂μ, ∀ i j, j ≠ i → DifferentiableAt ℝ f (X ω i - X ω j))
    (hψ : ∀ᵐ ω ∂μ, ∀ i, DifferentiableAt ℝ (fun y ↦ ψ ω (Function.update (X ω) i y)) (X ω i))
    (hEnergy : Integrable (fun ω ↦ scatteringTrialTiltedEnergyDensity e f v c (ψ ω) (X ω)) μ)
    (hKinetic : Integrable (fun ω ↦ scatteringTrialReferenceKineticDensity e f c (ψ ω) (X ω)) μ) :
    (∫ ω, scatteringTrialTiltedEnergyDensity e f v c (ψ ω) (X ω) ∂μ) -
      (∫ ω, scatteringTrialReferenceKineticDensity e f c (ψ ω) (X ω) ∂μ) =
      ∫ ω, scatteringTrialKineticPotentialCost f v c (X ω) * ‖ψ ω (X ω)‖ ^ 2 ∂μ := by
  rw [← integral_sub hEnergy hKinetic]
  apply integral_congr_ae
  filter_upwards [hDiff, hψ] with ω hω hψω
  have hCancel := scatteringTrial_kineticPairing_sub e hEven (ψ ω) (X ω) hω hψω
  unfold scatteringTrialTiltedEnergyDensity scatteringTrialReferenceKineticDensity
    scatteringTrialKineticPotentialCost
  rw [show ‖scatteringTrialMultiply f 1 (ψ ω) (X ω)‖ ^ 2 =
      scatteringTrialFactor f (X ω) ^ 2 * ‖ψ ω (X ω)‖ ^ 2 by
    simp only [scatteringTrialMultiply, pow_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
  linear_combination c * hCancel

/-- The wave-density measure converts the integrated double commutator
to the deleted pair and triple expectations. The sampling law can include
both a spectral index and the coordinates of its particle sector. -/
theorem scatteringTrial_normalized_energy_sub_kinetic_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : Ω → ℕ} (X : (ω : Ω) → Fin (N ω) → E)
    (e : OrthonormalBasis d ℝ E) (ψ : (ω : Ω) → (Fin (N ω) → E) → H)
    {f v : E → ℝ} {c Z P T : ℝ} (hc : 0 ≤ c) (hZ : 0 < Z)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hEven : ∀ x, f (-x) = f x)
    (hv : ∀ x, 0 ≤ v x) (hVEven : ∀ x, v (-x) = v x)
    (hDiff : ∀ᵐ ω ∂μ, ∀ i j, j ≠ i → DifferentiableAt ℝ f (X ω i - X ω j))
    (hψ : ∀ᵐ ω ∂μ, ∀ i, DifferentiableAt ℝ (fun y ↦ ψ ω (Function.update (X ω) i y)) (X ω i))
    (hEnergy : Integrable (fun ω ↦ scatteringTrialTiltedEnergyDensity e f v c (ψ ω) (X ω)) μ)
    (hKinetic : Integrable (fun ω ↦ scatteringTrialReferenceKineticDensity e f c (ψ ω) (X ω)) μ)
    (hDensity : AEMeasurable (fun ω ↦ ENNReal.ofReal (‖ψ ω (X ω)‖ ^ 2)) μ)
    {ν : Measure Ω}
    (hν : ν = μ.withDensity (fun ω ↦ ENNReal.ofReal (‖ψ ω (X ω)‖ ^ 2)))
    (hMeas : AEStronglyMeasurable (fun ω ↦ scatteringTrialKineticPotentialCost f v c (X ω)) ν)
    (hPairInt : Integrable (fun ω ↦ scatteringTrialPairCost f v c (X ω)) ν)
    (hTripleInt : Integrable (fun ω ↦ scatteringTrialTripleCost f (X ω)) ν)
    (hPair : (∫ ω, scatteringTrialPairCost f v c (X ω) ∂ν) ≤ Z * P)
    (hTriple : (∫ ω, scatteringTrialTripleCost f (X ω) ∂ν) ≤ Z * T) :
    ((∫ ω, scatteringTrialTiltedEnergyDensity e f v c (ψ ω) (X ω) ∂μ) -
      (∫ ω, scatteringTrialReferenceKineticDensity e f c (ψ ω) (X ω) ∂μ)) / Z ≤ P + c * T := by
  have hDiff' : ∀ᵐ ω ∂ν, ∀ i j, j ≠ i → DifferentiableAt ℝ f (X ω i - X ω j) := by
    rw [hν]
    exact (withDensity_absolutelyContinuous μ _).ae_le hDiff
  have hIntegral : (∫ ω, scatteringTrialKineticPotentialCost f v c (X ω) ∂ν) =
      ∫ ω, scatteringTrialKineticPotentialCost f v c (X ω) * ‖ψ ω (X ω)‖ ^ 2 ∂μ := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hDensity
      (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  rw [scatteringTrial_integral_energy_sub_kinetic μ X e c hEven ψ hDiff hψ hEnergy hKinetic, ← hIntegral]
  exact (scatteringTrial_integrable_and_normalizedCost_le ν X hc hZ hf hEven hv hVEven hDiff'
    hMeas hPairInt hTripleInt hPair hTriple).2

end
end BoseEinstein
