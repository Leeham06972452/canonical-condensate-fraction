import BoseEinstein.FiniteModeHusimiPOVM
import BoseEinstein.RelativeEntropyFiniteReadout

/-!
# Quantum-to-classical entropy for a finite coherent number subspace
-/

namespace BoseEinstein

open Filter MeasureTheory InformationTheory
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

noncomputable section

variable {A J I K : Type*} [Fintype A] [Fintype J] [Fintype I] [Fintype K]

/-- The coherent outcome density of a finite spectral state in a finite
subspace of the physical number coordinates. -/
def finiteHusimiSpectralDensity (n : A → J → ℕ) (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ A))
    (r : I → ℝ) (z : J → ℂ) : ℝ :=
  ∑ i, r i * ‖finiteHusimiAmplitude n (e i) z‖ ^ 2

private theorem measurable_finiteHusimiSpectralDensity (n : A → J → ℕ)
    (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ A)) (r : I → ℝ) :
    Measurable (finiteHusimiSpectralDensity n e r) :=
  (continuous_finsetSum _ (fun i _ ↦ ((continuous_finiteHusimiAmplitude n (e i)).norm.pow 2).const_mul _)).measurable

private theorem finiteHusimiSpectralDensity_nonneg (n : A → J → ℕ)
    (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ A)) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) (z : J → ℂ) :
    0 ≤ finiteHusimiSpectralDensity n e r z := Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hr i) (sq_nonneg _))

/-- The actual continuous Glauber outcome measure on that subspace. -/
def finiteHusimiSpectralMeasure (n : A → J → ℕ) (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ A))
    (r : I → ℝ) : Measure (J → ℂ) := volume.withDensity (fun z ↦ ENNReal.ofReal (finiteHusimiSpectralDensity n e r z))

private theorem integrable_finiteHusimiAmplitude_norm_sq (n : A → J → ℕ) (hn : Function.Injective n) (u : A → ℂ) :
    Integrable (fun z ↦ ‖finiteHusimiAmplitude n u z‖ ^ 2) := by
  refine (lintegral_ofReal_ne_top_iff_integrable ((continuous_finiteHusimiAmplitude n u).norm.pow 2).measurable.aestronglyMeasurable
    (Eventually.of_forall (fun _ ↦ sq_nonneg _))).1 ?_
  change (∫⁻ z, ENNReal.ofReal (‖finiteHusimiAmplitude n u z‖ ^ 2)) ≠ ⊤
  rw [lintegral_finiteHusimiAmplitude_norm_sq n hn]
  exact ENNReal.ofReal_ne_top

/-- The physical finite spectral state gives the coherent probabilities
obtained by integrating its diagonal, for every measurable set. -/
theorem finiteHusimiSpectralMeasure_real (n : A → J → ℕ) (hn : Function.Injective n)
    (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ A)) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i)
    {Q : Set (J → ℂ)} (hQ : MeasurableSet Q) :
    (finiteHusimiSpectralMeasure n e r).real Q =
      ∑ i, r i * ∫ z in Q, ‖finiteHusimiAmplitude n (e i) z‖ ^ 2 := by
  have hInt (i : I) : Integrable (fun z ↦ ‖finiteHusimiAmplitude n (e i) z‖ ^ 2) (volume.restrict Q) :=
    (integrable_finiteHusimiAmplitude_norm_sq n hn (e i)).integrableOn
  have hI : Integrable (finiteHusimiSpectralDensity n e r) (volume.restrict Q) :=
    integrable_finsetSum _ (fun i _ ↦ (hInt i).const_mul (r i))
  rw [measureReal_def, finiteHusimiSpectralMeasure, withDensity_apply _ hQ]
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall (finiteHusimiSpectralDensity_nonneg n e hr)),
    ENNReal.toReal_ofReal (integral_nonneg (finiteHusimiSpectralDensity_nonneg n e hr))]
  unfold finiteHusimiSpectralDensity
  rw [integral_finsetSum _ (fun i _ ↦ (hInt i).const_mul (r i))]
  exact Finset.sum_congr rfl (fun i _ ↦ integral_const_mul _ _)

theorem isProbabilityMeasure_finiteHusimiSpectralMeasure (n : A → J → ℕ) (hn : Function.Injective n)
    (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ A)) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) (hR : ∑ i, r i = 1) :
    IsProbabilityMeasure (finiteHusimiSpectralMeasure n e r) := by
  constructor
  rw [finiteHusimiSpectralMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [finiteHusimiSpectralDensity, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hr i) (sq_nonneg _)),
    ENNReal.ofReal_mul (hr _)]
  rw [lintegral_finsetSum _ (f := fun i z ↦ ENNReal.ofReal (r i) *
    ENNReal.ofReal (‖finiteHusimiAmplitude n (e i) z‖ ^ 2)) (fun i _ ↦ measurable_const.mul
    ((continuous_finiteHusimiAmplitude n (e i)).norm.pow 2).measurable.ennreal_ofReal)]
  have hi (i : I) : (∫⁻ z, ENNReal.ofReal (r i) * ENNReal.ofReal (‖finiteHusimiAmplitude n (e i) z‖ ^ 2)) =
      ENNReal.ofReal (r i) := by
    rw [lintegral_const_mul'' (ENNReal.ofReal (r i))
      (f := fun z ↦ ENNReal.ofReal (‖finiteHusimiAmplitude n (e i) z‖ ^ 2))
      ((continuous_finiteHusimiAmplitude n (e i)).norm.pow 2).measurable.ennreal_ofReal.aemeasurable,
      lintegral_finiteHusimiAmplitude_norm_sq n hn]
    have hNorm : (∑ a, ‖e i a‖ ^ 2) = 1 := by
      rw [← PiLp.norm_sq_eq_of_L2, e.orthonormal.norm_eq_one, one_pow]
    rw [hNorm, ENNReal.ofReal_one, mul_one]
  simp_rw [hi]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hr i), hR, ENNReal.ofReal_one]

private theorem finiteHusimiAmplitude_basis_sum (n : A → J → ℕ) (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ A))
    (z : J → ℂ) : (∑ i, ‖finiteHusimiAmplitude n (e i) z‖ ^ 2) =
      ‖WithLp.toLp 2 (fun a ↦ finiteHusimiCoefficient (n a) z)‖ ^ 2 := by
  let ψ : EuclideanSpace ℂ A := WithLp.toLp 2 (fun a ↦ finiteHusimiCoefficient (n a) z)
  rw [← e.sum_sq_norm_inner_left ψ]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  congr 2
  simp only [finiteHusimiAmplitude, PiLp.inner_apply, RCLike.inner_apply']
  rfl

private theorem finiteHusimiSpectralDensity_domination (n : A → J → ℕ)
    (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ A)) (f : OrthonormalBasis K ℂ (EuclideanSpace ℂ A))
    {r : I → ℝ} {s : K → ℝ} (hr : ∀ i, 0 ≤ r i) (hR : ∑ i, r i = 1) (hs : ∀ k, 0 < s k)
    (z : J → ℂ) : finiteHusimiSpectralDensity n e r z ≤ (∑ k, (s k)⁻¹) * finiteHusimiSpectralDensity n f s z := by
  let c := ∑ k, (s k)⁻¹
  calc
    _ ≤ ∑ i, ‖finiteHusimiAmplitude n (e i) z‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_of_le_one_left (sq_nonneg _)
        ((Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i)).trans_eq hR)
    _ = ∑ k, ‖finiteHusimiAmplitude n (f k) z‖ ^ 2 := by
      rw [finiteHusimiAmplitude_basis_sum, finiteHusimiAmplitude_basis_sum]
    _ ≤ c * finiteHusimiSpectralDensity n f s z := by
      unfold finiteHusimiSpectralDensity
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ ↦ ?_)
      rw [← mul_assoc]
      have h₀ : (s k)⁻¹ ≤ c := Finset.single_le_sum
        (fun j _ ↦ inv_nonneg.mpr (hs j).le) (Finset.mem_univ k)
      have h₁ : 1 ≤ c * s k := (inv_mul_cancel₀ (hs k).ne').symm.le.trans
        (mul_le_mul_of_nonneg_right h₀ (hs k).le)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (sq_nonneg (‖finiteHusimiAmplitude n (f k) z‖))

/-- Quantum-to-classical monotonicity for the actual continuous coherent
outcome on a finite number subspace with a strictly positive reference. -/
theorem finiteHusimiSpectralMeasure_klDiv_le (n : A → J → ℕ) (hn : Function.Injective n)
    (e : OrthonormalBasis I ℂ (EuclideanSpace ℂ A)) (f : OrthonormalBasis K ℂ (EuclideanSpace ℂ A))
    (r : I → ℝ) (s : K → ℝ) (hr : ∀ i, 0 ≤ r i) (hR : ∑ i, r i = 1)
    (hs : ∀ k, 0 < s k) (hS : ∑ k, s k = 1) :
    klDiv (finiteHusimiSpectralMeasure n e r) (finiteHusimiSpectralMeasure n f s) ≤ ENNReal.ofReal
      (∑ ik : I × K, r ik.1 * Complex.normSq ⟪f ik.2, e ik.1⟫_ℂ *
        (Real.log (r ik.1) - Real.log (s ik.2))) := by
  let p := finiteHusimiSpectralDensity n e r
  let q := finiteHusimiSpectralDensity n f s
  let μ := finiteHusimiSpectralMeasure n e r
  let ν := finiteHusimiSpectralMeasure n f s
  let ρ (z : J → ℂ) := p z / q z
  let : IsProbabilityMeasure μ := isProbabilityMeasure_finiteHusimiSpectralMeasure n hn e hr hR
  let : IsProbabilityMeasure ν := isProbabilityMeasure_finiteHusimiSpectralMeasure n hn f (fun k ↦ (hs k).le) hS
  have hp := finiteHusimiSpectralDensity_nonneg n e hr
  have hq := finiteHusimiSpectralDensity_nonneg n f (fun k ↦ (hs k).le)
  have hmP := measurable_finiteHusimiSpectralDensity n e r
  have hmQ := measurable_finiteHusimiSpectralDensity n f s
  have hmρ : Measurable ρ := hmP.div hmQ
  have hρ₀ (z) : 0 ≤ ρ z := div_nonneg (hp z) (hq z)
  have hdom (z) := finiteHusimiSpectralDensity_domination n e f hr hR hs z
  have hc : 0 ≤ ∑ k, (s k)⁻¹ := Finset.sum_nonneg (fun k _ ↦ inv_nonneg.mpr (hs k).le)
  have hρK (z) : ρ z ≤ ∑ k, (s k)⁻¹ := by
    by_cases hz : q z = 0
    · change p z / q z ≤ _
      rwa [hz, div_zero]
    · exact (div_le_iff₀ (lt_of_le_of_ne (hq z) (fun h ↦ hz h.symm))).2 (hdom z)
  have hEq : μ = ν.withDensity (fun z ↦ ENNReal.ofReal (ρ z)) := by
    change volume.withDensity (fun z ↦ ENNReal.ofReal (p z)) =
      (volume.withDensity (fun z ↦ ENNReal.ofReal (q z))).withDensity (fun z ↦ ENNReal.ofReal (ρ z))
    rw [← withDensity_mul _ hmQ.ennreal_ofReal hmρ.ennreal_ofReal]
    congr 1
    funext z
    change ENNReal.ofReal (p z) = ENNReal.ofReal (q z) * ENNReal.ofReal (ρ z)
    rw [← ENNReal.ofReal_mul (hq z)]
    congr 1
    change p z = q z * ρ z
    by_cases hz : q z = 0
    · have hd : p z ≤ (∑ k, (s k)⁻¹) * q z := hdom z
      rw [hz, mul_zero] at hd
      rw [hz, zero_mul]
      exact le_antisymm hd (hp z)
    · change p z = q z * (p z / q z)
      field_simp [hz]
  refine klDiv_le_of_finite_readouts_of_bounded_density μ ν hmρ hρ₀ hρK hEq (fun a b D hD ↦ ?_)
  have hP (x : (Finset.Icc a b : Finset ℤ)) := finiteHusimiSpectralMeasure_real n hn e hr (hD (measurableSet_singleton x))
  have hQ (x : (Finset.Icc a b : Finset ℤ)) := finiteHusimiSpectralMeasure_real n hn f (fun k ↦ (hs k).le)
    (hD (measurableSet_singleton x))
  change (∑ x, (finiteHusimiSpectralMeasure n e r).real (D ⁻¹' {x}) *
    (Real.log ((finiteHusimiSpectralMeasure n e r).real (D ⁻¹' {x})) -
      Real.log ((finiteHusimiSpectralMeasure n f s).real (D ⁻¹' {x})))) ≤ _
  simp_rw [hP, hQ]
  exact finiteHusimi_partition_relativeEntropy_le n hn hD e f r s hr hs

end
end BoseEinstein
