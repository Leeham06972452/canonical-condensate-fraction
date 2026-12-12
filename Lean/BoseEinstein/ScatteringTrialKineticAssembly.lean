import BoseEinstein.ScatteringTrialJastrow
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrated kinetic and interaction costs of a scattering trial

The deleted pair and triple weights of the pointwise bound are integrated
against the configuration law. The particle count can vary with the sample.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped BigOperators ENNReal

noncomputable section

variable {ι E : Type*} [Fintype ι] [LinearOrder ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The gradient norm of the scattering multiplier in particle `i`. -/
def scatteringTrialParticleGradient (f : E → ℝ) (X : ι → E) (i : ι) : ℝ :=
  ‖fderiv ℝ (fun x ↦ scatteringTrialFactor f (Function.update X i x)) (X i)‖

/-- The scattering energy density for one ordered pair. -/
def scatteringTrialPairKernel (f v : E → ℝ) (c : ℝ) (x : E) : ℝ :=
  c * ‖fderiv ℝ f x‖ ^ 2 + v x / 2 * f x ^ 2

/-- The marked pair sum with the Jastrow weight on the unmarked particles. -/
def scatteringTrialPairCost (f v : E → ℝ) (c : ℝ) (X : ι → E) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, scatteringTrialPairKernel f v c (X i - X j) *
    scatteringTrialDeletedFactor f X {i, j} ^ 2

theorem scatteringTrialPairCost_nonneg {f v : E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ x, 0 ≤ v x) (X : ι → E) :
    0 ≤ scatteringTrialPairCost f v c X :=
  Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg hc (sq_nonneg _))
      (mul_nonneg (div_nonneg (hv (X i - X j)) (by norm_num)) (sq_nonneg _)))
    (sq_nonneg _)))

/-- The marked triple sum with the Jastrow weight on the unmarked particles. -/
def scatteringTrialTripleCost (f : E → ℝ) (X : ι → E) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
    ‖fderiv ℝ f (X i - X j)‖ * ‖fderiv ℝ f (X i - X k)‖ *
      scatteringTrialDeletedFactor f X {i, j, k} ^ 2

theorem scatteringTrialTripleCost_nonneg (f : E → ℝ) (X : ι → E) :
    0 ≤ scatteringTrialTripleCost f X :=
  Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg
    (fun _ _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg _))))

/-- The excess kinetic term and the interaction term in the trial numerator. -/
def scatteringTrialKineticPotentialCost (f v : E → ℝ) (c : ℝ) (X : ι → E) : ℝ :=
  c * (∑ i, scatteringTrialParticleGradient f X i ^ 2) +
    (∑ p ∈ scatteringTrialPairs ι, v (X p.1 - X p.2)) * scatteringTrialFactor f X ^ 2

theorem scatteringTrialKineticPotentialCost_nonneg {f v : E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ x, 0 ≤ v x) (X : ι → E) :
    0 ≤ scatteringTrialKineticPotentialCost f v c X := by
  exact add_nonneg
    (mul_nonneg hc (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)))
    (mul_nonneg (Finset.sum_nonneg (fun _ _ ↦ hv _)) (sq_nonneg _))

private theorem integrable_and_integral_le_of_nonneg_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ} {B : ℝ}
    (hMeas : AEStronglyMeasurable F μ) (hF : ∀ ω, 0 ≤ F ω) (hB : 0 ≤ B)
    (h : (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ B := by
  have hF' : 0 ≤ᵐ[μ] F := Eventually.of_forall hF
  have hInt : Integrable F μ :=
    ⟨hMeas, (hasFiniteIntegral_iff_ofReal hF').mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, (ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hInt hF']

/-- Finite nonnegative marked expectation bounds give the integrable
real-valued majorants used by the kinetic form. -/
theorem scatteringTrial_markedIntegrals_of_lintegral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : Ω → ℕ} (X : (ω : Ω) → Fin (N ω) → E)
    {f v : E → ℝ} {c Z P T : ℝ} (hc : 0 ≤ c) (hv : ∀ x, 0 ≤ v x)
    (hZ : 0 ≤ Z) (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hPairMeas : AEStronglyMeasurable (fun ω ↦ scatteringTrialPairCost f v c (X ω)) μ)
    (hTripleMeas : AEStronglyMeasurable (fun ω ↦ scatteringTrialTripleCost f (X ω)) μ)
    (hPair : (∫⁻ ω, ENNReal.ofReal (scatteringTrialPairCost f v c (X ω)) ∂μ) ≤ ENNReal.ofReal (Z * P))
    (hTriple : (∫⁻ ω, ENNReal.ofReal (scatteringTrialTripleCost f (X ω)) ∂μ) ≤ ENNReal.ofReal (Z * T)) :
    (Integrable (fun ω ↦ scatteringTrialPairCost f v c (X ω)) μ ∧
      (∫ ω, scatteringTrialPairCost f v c (X ω) ∂μ) ≤ Z * P) ∧
    (Integrable (fun ω ↦ scatteringTrialTripleCost f (X ω)) μ ∧
      (∫ ω, scatteringTrialTripleCost f (X ω) ∂μ) ≤ Z * T) :=
  ⟨integrable_and_integral_le_of_nonneg_lintegral hPairMeas
      (fun ω ↦ scatteringTrialPairCost_nonneg hc hv (X ω)) (mul_nonneg hZ hP) hPair,
    integrable_and_integral_le_of_nonneg_lintegral hTripleMeas
      (fun ω ↦ scatteringTrialTripleCost_nonneg f (X ω)) (mul_nonneg hZ hT) hTriple⟩

/-- The combined cost averaged under the reference law is integrable as
soon as the two marked majorants are integrable. Dividing by the trial
mass then cancels the factors supplied by the two correlation estimates. -/
theorem scatteringTrial_integrable_and_normalizedCost_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : Ω → ℕ} (X : (ω : Ω) → Fin (N ω) → E)
    {f v : E → ℝ} {c Z P T : ℝ} (hc : 0 ≤ c) (hZ : 0 < Z)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hEven : ∀ x, f (-x) = f x)
    (hv : ∀ x, 0 ≤ v x) (hVEven : ∀ x, v (-x) = v x)
    (hDiff : ∀ᵐ ω ∂μ, ∀ i j, j ≠ i → DifferentiableAt ℝ f (X ω i - X ω j))
    (hMeas : AEStronglyMeasurable (fun ω ↦ scatteringTrialKineticPotentialCost f v c (X ω)) μ)
    (hPairInt : Integrable (fun ω ↦ scatteringTrialPairCost f v c (X ω)) μ)
    (hTripleInt : Integrable (fun ω ↦ scatteringTrialTripleCost f (X ω)) μ)
    (hPair : (∫ ω, scatteringTrialPairCost f v c (X ω) ∂μ) ≤ Z * P)
    (hTriple : (∫ ω, scatteringTrialTripleCost f (X ω) ∂μ) ≤ Z * T) :
    Integrable (fun ω ↦ scatteringTrialKineticPotentialCost f v c (X ω)) μ ∧
    (∫ ω, scatteringTrialKineticPotentialCost f v c (X ω) ∂μ) / Z ≤ P + c * T := by
  have hAE : ∀ᵐ ω ∂μ, scatteringTrialKineticPotentialCost f v c (X ω) ≤
      scatteringTrialPairCost f v c (X ω) + c * scatteringTrialTripleCost f (X ω) :=
    hDiff.mono (fun ω hω ↦ scatteringTrialEnergy_le hc hf hEven hv hVEven (X ω) hω)
  have hMajorant := hPairInt.add (hTripleInt.const_mul c)
  have hInt : Integrable (fun ω ↦ scatteringTrialKineticPotentialCost f v c (X ω)) μ :=
    hMajorant.mono' hMeas (hAE.mono (fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (scatteringTrialKineticPotentialCost_nonneg hc hv (X ω))]
      exact hω))
  refine ⟨hInt, (div_le_iff₀ hZ).2 ?_⟩
  calc
    _ ≤ ∫ ω, (scatteringTrialPairCost f v c (X ω) + c * scatteringTrialTripleCost f (X ω)) ∂μ :=
      integral_mono_ae hInt hMajorant hAE
    _ = (∫ ω, scatteringTrialPairCost f v c (X ω) ∂μ) +
        c * (∫ ω, scatteringTrialTripleCost f (X ω) ∂μ) := by
      rw [integral_add hPairInt (hTripleInt.const_mul c), integral_const_mul]
    _ ≤ Z * P + c * (Z * T) := add_le_add hPair (mul_le_mul_of_nonneg_left hTriple hc)
    _ = (P + c * T) * Z := by ring

end
end BoseEinstein
