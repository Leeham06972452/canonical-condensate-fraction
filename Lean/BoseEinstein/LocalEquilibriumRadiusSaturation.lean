import BoseEinstein.HusimiWeylRadial
import BoseEinstein.LocalStateIdentificationMeasure
import BoseEinstein.SharpLocalScatteringEquality
import BoseEinstein.SharpLocalScatteringLimit
import Mathlib.Probability.Independence.Basic

/-!
# The condensate radius at local equilibrium

The measured total field supplies the second moment. Saturation of the sharp
quartic bound fixes the condensate radius, and circular symmetry identifies its
law as a scaled Haar probability. The identification includes radius zero and
vanishing thermal variance.
-/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal

noncomputable section

/-- The law of a uniform phase multiplied by a real radius. -/
def condensatePhaseLaw (r : ℝ) : Measure ℂ :=
  husimiPhaseHaar.map (fun u : Circle ↦ (u : ℂ) * (r : ℂ))

private theorem measurable_scalePhase (r : ℝ) :
    Measurable (fun u : Circle ↦ (u : ℂ) * (r : ℂ)) :=
  Circle.measurable_coe.mul_const _

instance (r : ℝ) : IsProbabilityMeasure (condensatePhaseLaw r) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scalePhase r).aemeasurable).2 inferInstance

@[simp] theorem condensatePhaseLaw_zero : condensatePhaseLaw 0 = Measure.dirac 0 := by
  simp [condensatePhaseLaw, Measure.map_const]

/-- At zero thermal variance the complex Gaussian is concentrated at zero. -/
@[simp] theorem circularGaussian_zero : circularGaussian 0 = Measure.dirac 0 := by
  rw [circularGaussian, zero_div, gaussianReal_zero_var, Measure.dirac_prod_dirac,
    Measure.map_dirac' Complex.equivRealProdCLM.symm.continuous.measurable]
  exact congrArg Measure.dirac Complex.equivRealProdCLM.symm.map_zero

/-- A circular probability law with a prescribed squared radius is the image
of uniform phase under multiplication by the square root of that radius. -/
theorem measure_eq_condensatePhaseLaw_of_norm_sq {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (hRot : ∀ u : Circle, μ.map ((u : ℂ) * ·) = μ) {m : ℝ}
    (hRadius : ∀ᵐ z ∂μ, ‖z‖ ^ 2 = m) : μ = condensatePhaseLaw (Real.sqrt m) := by
  have hNorm : ∀ᵐ z ∂μ, ‖z‖ = Real.sqrt m := by
    filter_upwards [hRadius] with z hz
    rw [← hz, Real.sqrt_sq (norm_nonneg _)]
  have hZero : (fun z : ℂ ↦ |‖z‖ - Real.sqrt m|) =ᵐ[μ] 0 := by
    filter_upwards [hNorm] with z hz
    simp [hz]
  apply measure_eq_of_husimi_characteristic
  intro a
  have hDist := norm_integral_husimiFieldPhase_sub_circle_le hRot a (Real.sqrt m)
    ((integrable_zero ℂ ℝ μ).congr hZero.symm)
  have hZeroInt : (∫ z, |‖z‖ - Real.sqrt m| ∂μ) = 0 :=
    (integral_congr_ae hZero).trans (integral_zero' ℂ ℝ)
  rw [hZeroInt, mul_zero] at hDist
  have hEq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hDist (norm_nonneg _)))
  have hTest : Measurable (husimiFieldPhase a) := by
    unfold husimiFieldPhase
    fun_prop
  have hPhase (z : ℂ) : Complex.exp (2 * ((⟪z, a⟫_ℂ).im : ℂ) * Complex.I) = husimiFieldPhase a z := by
    rw [RCLike.inner_apply']
    unfold husimiFieldPhase
    congr 1
    push_cast
    ring
  simp_rw [hPhase]
  rw [condensatePhaseLaw, integral_map (measurable_scalePhase _).aemeasurable hTest.aestronglyMeasurable]
  exact hEq

private theorem condensate_secondMoment_of_total {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (b : ℝ≥0) {d : ℝ}
    (hInt : Integrable (fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2) (μ.prod (circularGaussian b)))
    (hMean : (∫ p : ℂ × ℂ, ‖p.1 + p.2‖ ^ 2 ∂μ.prod (circularGaussian b)) = d) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ ∧ (∫ z, ‖z‖ ^ 2 ∂μ) = d - (b : ℝ) := by
  have hMom (z : ℂ) := integral_circularGaussian_shift_sq b z
  have hShift : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2 + (b : ℝ)) μ := by
    simpa only [hMom] using hInt.integral_prod_left
  have hSq : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) μ := by
    refine (hShift.sub (integrable_const (b : ℝ))).congr (Eventually.of_forall fun z ↦ ?_)
    change ‖z‖ ^ 2 + (b : ℝ) - (b : ℝ) = ‖z‖ ^ 2
    exact add_sub_cancel_right _ _
  rw [integral_prod _ hInt] at hMean
  simp_rw [hMom] at hMean
  rw [integral_add hSq (integrable_const _), integral_const, probReal_univ, one_smul] at hMean
  exact ⟨hSq, eq_sub_of_add_eq hMean⟩

/-- For a measured coherent field value split into an independent condensate
and Gaussian noise, an upper bound on its quartic moment is at least the local
scattering polynomial. Equality fixes the radius almost surely and identifies
the joint law of the condensate and thermal value. -/
theorem localEquilibrium_energy_le_and_phaseLaw_of_field_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z ξ : Ω → ℂ} (b : ℝ≥0) {d E : ℝ}
    (hZ : Measurable Z) (hξ : Measurable ξ) (hInd : IndepFun Z ξ μ)
    (hThermal : μ.map ξ = circularGaussian b)
    (hRot : ∀ u : Circle, (μ.map Z).map ((u : ℂ) * ·) = μ.map Z)
    (hInt : Integrable (fun ω ↦ ‖Z ω + ξ ω‖ ^ 2) μ)
    (hMean : (∫ ω, ‖Z ω + ξ ω‖ ^ 2 ∂μ) = d)
    (hE : 0 ≤ E) (hEnergy : (∫⁻ ω, ENNReal.ofReal (‖Z ω + ξ ω‖ ^ 4) ∂μ) ≤ ENNReal.ofReal E) :
    localScatteringPolynomial (b : ℝ) d ≤ E ∧
    (E = localScatteringPolynomial (b : ℝ) d →
      (∀ᵐ ω ∂μ, ‖Z ω‖ ^ 2 = d - (b : ℝ)) ∧
      μ.map (fun ω ↦ (Z ω, ξ ω)) = (condensatePhaseLaw (Real.sqrt (d - (b : ℝ)))).prod
        (circularGaussian b)) := by
  let ν := μ.map Z
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hPair : μ.map (fun ω ↦ (Z ω, ξ ω)) = ν.prod (circularGaussian b) := by
    rw [hInd.map_prod_eq_prod_map_map hZ.aemeasurable hξ.aemeasurable, hThermal]
  have hMeas : Measurable (fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2) := by fun_prop
  have hInt' : Integrable (fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2) (ν.prod (circularGaussian b)) := by
    rw [← hPair, integrable_map_measure hMeas.aestronglyMeasurable (hZ.prodMk hξ).aemeasurable]
    exact hInt
  have hMean' : (∫ p : ℂ × ℂ, ‖p.1 + p.2‖ ^ 2 ∂ν.prod (circularGaussian b)) = d := by
    rwa [← hPair, integral_map (hZ.prodMk hξ).aemeasurable hMeas.aestronglyMeasurable]
  have hEnergy' : (∫⁻ p : ℂ × ℂ, ENNReal.ofReal (‖p.1 + p.2‖ ^ 4) ∂ν.prod (circularGaussian b)) ≤
      ENNReal.ofReal E := by
    rw [← hPair, lintegral_map (by fun_prop) (hZ.prodMk hξ)]
    exact hEnergy
  obtain ⟨h₂, hDensity⟩ := condensate_secondMoment_of_total b hInt' hMean'
  obtain ⟨hLower, hSat⟩ := localGaussianScatteringPolynomial_le_and_modulus_of_energy_bound ν id b
    measurable_id h₂ hDensity hE hEnergy'
  refine ⟨hLower, fun hEq ↦ ?_⟩
  have hRadius : ∀ᵐ z ∂ν, ‖z‖ ^ 2 = d - (b : ℝ) := hSat hEq
  have hRadius' : ∀ᵐ ω ∂μ, ‖Z ω‖ ^ 2 = d - (b : ℝ) :=
    (ae_map_iff hZ.aemeasurable
      (measurableSet_eq_fun (continuous_norm.measurable.pow_const 2) measurable_const)).mp hRadius
  exact ⟨hRadius', hPair.trans (congrArg (fun η ↦ η.prod (circularGaussian b))
    (measure_eq_condensatePhaseLaw_of_norm_sq hRot hRadius))⟩

/-- A finite cap on the shrinking-shell isolated-partner expectation yields
the sharp quartic coefficient. A cap attaining the coefficient fixes the
condensate radius and the joint law at the origin of the limiting field. -/
theorem localEquilibrium_energy_le_and_phaseLaw_of_coherentIsolation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {φ : Ω → Position → ℂ} {Z ξ : Ω → ℂ} (b : ℝ≥0) {d E : ℝ}
    {ν : ℕ → Measure Position} [∀ n, IsProbabilityMeasure (ν n)] {r : ℕ → ℝ}
    (hr : Tendsto r atTop (nhds 0))
    (hSupp : ∀ n, ∀ᵐ x ∂ν n, x ∈ Metric.closedBall (0 : Position) (r n))
    (hCont : ∀ᵐ ω ∂μ, Continuous (φ ω))
    (hMeas : Measurable (fun p : Ω × Position ↦ φ p.1 p.2))
    (hValue : ∀ᵐ ω ∂μ, φ ω 0 = Z ω + ξ ω)
    (hZ : Measurable Z) (hξ : Measurable ξ) (hInd : IndepFun Z ξ μ)
    (hThermal : μ.map ξ = circularGaussian b)
    (hRot : ∀ u : Circle, (μ.map Z).map ((u : ℂ) * ·) = μ.map Z)
    (hInt : Integrable (fun ω ↦ ‖φ ω 0‖ ^ 2) μ)
    (hMean : (∫ ω, ‖φ ω 0‖ ^ 2 ∂μ) = d) (hE : 0 ≤ E)
    (hCap : liminf (fun n ↦ ∫⁻ ω, coherentIsolationWeight (ν n) (r n) (φ ω) ∂μ) atTop ≤
      ENNReal.ofReal E) :
    localScatteringPolynomial (b : ℝ) d ≤ E ∧
    (E = localScatteringPolynomial (b : ℝ) d →
      (∀ᵐ ω ∂μ, ‖Z ω‖ ^ 2 = d - (b : ℝ)) ∧
      μ.map (fun ω ↦ (Z ω, ξ ω)) = (condensatePhaseLaw (Real.sqrt (d - (b : ℝ)))).prod
        (circularGaussian b)) := by
  have hSquare : (fun ω ↦ ‖φ ω 0‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖Z ω + ξ ω‖ ^ 2 :=
    hValue.mono fun _ h ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h
  have hFourth : (fun ω ↦ ENNReal.ofReal (‖φ ω 0‖ ^ 4)) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (‖Z ω + ξ ω‖ ^ 4) :=
    hValue.mono fun _ h ↦ congrArg (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 4)) h
  refine localEquilibrium_energy_le_and_phaseLaw_of_field_moments μ b hZ hξ hInd hThermal hRot
    (hInt.congr hSquare) ((integral_congr_ae hSquare).symm.trans hMean) hE ?_
  rw [← lintegral_congr_ae hFourth]
  exact (lintegral_quartic_le_liminf_coherentIsolationWeight μ φ hr hSupp hCont
    (fun n ↦ (measurable_coherentIsolationWeight (ν n) (r n) hMeas).aemeasurable)).trans hCap

end
end BoseEinstein
