import BoseEinstein.TerminalCoherentCountAverage
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Concentration of the terminal particle count

The first two factorial moments of the mixed Poisson count yield the shot
noise term and the integrated intensity covariance. The spatial average
estimate then gives convergence in both quadratic and absolute mean.
-/

namespace BoseEinstein

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The squared error of a normalized count from its first two factorial
moments. The first term is the Poisson contribution. -/
theorem integral_terminalCount_centered_sq (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ) {V d D : ℝ} (hV : 0 < V)
    (hN : Integrable N P) (hF : Integrable (fun z ↦ N z * (N z - 1)) P)
    (hMean : (∫ z, N z ∂P) = d * V)
    (hPair : (∫ z, N z * (N z - 1) ∂P) = (d * V) ^ 2 + D) :
    Integrable (fun z ↦ (N z / V - d) ^ 2) P ∧
      (∫ z, (N z / V - d) ^ 2 ∂P) = d / V + D / V ^ 2 := by
  have h₁ := hF.div_const (V ^ 2)
  have h₂ := hN.const_mul (1 / V ^ 2 - 2 * d / V)
  have h₃ : Integrable (fun _ : Ω ↦ d ^ 2) P := integrable_const _
  have hExpand (z : Ω) : (N z / V - d) ^ 2 =
      (N z * (N z - 1)) / V ^ 2 + (1 / V ^ 2 - 2 * d / V) * N z + d ^ 2 := by
    field_simp
    ring
  simp_rw [hExpand]
  have hAdd := integral_add (h₁.add h₂) h₃
  simp only [Pi.add_apply] at hAdd
  refine ⟨(h₁.add h₂).add h₃, ?_⟩
  rw [hAdd, integral_add h₁ h₂, integral_div, integral_const_mul,
    hMean, hPair, integral_const, probReal_univ, one_smul]
  field_simp
  ring

/-- The count per unit volume tends to the stationary intensity in quadratic
and absolute mean, uniformly over windows whose volumes tend to infinity. -/
theorem tendsto_terminalCount_of_factorialMoments {ι : Type*} {l : Filter ι}
    (μ : Measure E) [IsAddLeftInvariant μ] [IsNegInvariant μ] [IsLocallyFiniteMeasure μ]
    (s : ι → Set E) (hsf : ∀ i, μ (s i) ≠ ∞)
    (hVolume : Tendsto (fun i ↦ μ.real (s i)) l atTop)
    (P : ι → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] (N : ι → Ω → ℝ)
    {d C : ℝ} {c : E → ℝ} (hc : Measurable c) (hC : 0 ≤ C)
    (hBound : ∀ z, ‖c z‖ ≤ C) (hDecay : Tendsto c (cocompact E) (𝓝 0))
    (hN : ∀ i, Integrable (N i) (P i))
    (hF : ∀ i, Integrable (fun z ↦ N i z * (N i z - 1)) (P i))
    (hMean : ∀ i, (∫ z, N i z ∂P i) = d * μ.real (s i))
    (hPair : ∀ i, (∫ z, N i z * (N i z - 1) ∂P i) =
      (d * μ.real (s i)) ^ 2 + ∫ x in s i, ∫ y in s i, c (x - y) ∂μ ∂μ) :
    Tendsto (fun i ↦ ∫ z, (N i z / μ.real (s i) - d) ^ 2 ∂P i) l (𝓝 0) ∧
      Tendsto (fun i ↦ ∫ z, |N i z / μ.real (s i) - d| ∂P i) l (𝓝 0) := by
  have hV := hVolume.eventually_gt_atTop 0
  have hAt (i : ι) (hi : 0 < μ.real (s i)) :=
    integral_terminalCount_centered_sq (P i) (N i) hi (hN i) (hF i) (hMean i) (hPair i)
  have hNoise : Tendsto (fun i ↦ d / μ.real (s i)) l (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := d)).mul (tendsto_inv_atTop_zero.comp hVolume)
  have hSQ : Tendsto (fun i ↦ ∫ z, (N i z / μ.real (s i) - d) ^ 2 ∂P i) l (𝓝 0) := by
    have hSum := hNoise.add
      (tendsto_normalized_integral_sub_covariance μ s hsf hVolume hc hC hBound hDecay)
    rw [add_zero] at hSum
    exact hSum.congr' (hV.mono fun i hi ↦ (hAt i hi).2.symm)
  refine ⟨hSQ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [hV, Metric.tendsto_nhds.mp hSQ (ε ^ 2) (sq_pos_of_pos hε)] with i hi hSi
  let f (z : Ω) := N i z / μ.real (s i) - d
  have hInt : Integrable (fun z ↦ |f z|) (P i) := by
    simpa only [f, Real.norm_eq_abs, Pi.sub_apply] using (((hN i).div_const _).sub (integrable_const d)).norm
  have hInt₂ : Integrable (fun z ↦ f z ^ 2) (P i) := (hAt i hi).1
  have hBound (z : Ω) : (2 * ε) * |f z| ≤ ε ^ 2 + f z ^ 2 := by
    nlinarith only [sq_nonneg (|f z| - ε), sq_abs (f z)]
  have h := integral_mono (hInt.const_mul (2 * ε)) ((integrable_const (ε ^ 2)).add hInt₂) hBound
  have hConst : (∫ _ : Ω, ε ^ 2 ∂P i) = ε ^ 2 := by simp
  simp only [Pi.add_apply, integral_add (integrable_const (ε ^ 2)) hInt₂, integral_const_mul,
    hConst] at h
  have hSi' : (∫ z, f z ^ 2 ∂P i) < ε ^ 2 :=
    (le_abs_self _).trans_lt (by simpa only [f, Real.dist_eq, sub_zero] using hSi)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun z ↦ abs_nonneg (f z)))]
  change (∫ z, |f z| ∂P i) < ε
  have hFin : (2 * ε) * (∫ z, |f z| ∂P i) < (2 * ε) * ε := by linarith
  exact (mul_lt_mul_iff_right₀ (mul_pos two_pos hε)).mp hFin

end
end BoseEinstein
