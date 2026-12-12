import BoseEinstein.IdealAnnulus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The radial scattering energy on one ray

An absolutely continuous scattering solution and flux yield the
one-dimensional boundary energy identity. The residual energy is
nonnegative for a repulsive potential. The formulation admits a
bounded measurable radial potential and a hard-core inner boundary.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- The quadratic energy density on a ray, including its radial weights. -/
def scatteringRayEnergyDensity (p q w : ℝ → ℝ) (x : ℝ) : ℝ :=
  p x * deriv w x ^ 2 + q x * w x ^ 2

/-- Radial energy on a single ray over its active interval. -/
def scatteringRayEnergy (p q : ℝ → ℝ) (a R : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ r in a..R, scatteringRayEnergyDensity p q w r

/-- The normalized scattering solution is orthogonal in the ray
energy to variations vanishing at the outer boundary. At the inner
boundary either the flux vanishes or both functions vanish. -/
theorem scatteringRayEnergy_eq_boundary_add_remainder {p q f J w : ℝ → ℝ} {a R : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a R) (hJ : AbsolutelyContinuousOnInterval J a R)
    (hw : AbsolutelyContinuousOnInterval w a R)
    (hFlux : ∀ᵐ r : ℝ, r ∈ uIoc a R → J r = p r * deriv f r)
    (hODE : ∀ᵐ r : ℝ, r ∈ uIoc a R → deriv J r = q r * f r)
    (hBoundary : f R = 1) (hInnerF : J a * f a = 0) (hInnerW : J a * w a = 0)
    (hEnergy : IntervalIntegrable (scatteringRayEnergyDensity p q w) volume a R) :
    scatteringRayEnergy p q a R w = J R * w R ^ 2 +
      scatteringRayEnergy p q a R (fun r ↦ w r - w R * f r) := by
  let k := w R
  let z (r : ℝ) := w r - k * f r
  let V (r : ℝ) := 2 * w r - k * f r
  let F (r : ℝ) := J r * V r
  have hv : AbsolutelyContinuousOnInterval V a R := (hw.const_mul 2).fun_sub (hf.const_mul k)
  have hF : AbsolutelyContinuousOnInterval F a R := hJ.fun_mul hv
  have hIdentity : ∀ᵐ r : ℝ, r ∈ uIoc a R →
      scatteringRayEnergyDensity p q w r = scatteringRayEnergyDensity p q z r + k * deriv F r := by
    filter_upwards [hw.ae_differentiableAt, hf.ae_differentiableAt, hJ.ae_differentiableAt, hFlux, hODE]
      with r hw' hf' hJ' hFlux' hODE' hr
    have hr' : r ∈ uIcc a R := uIoc_subset_uIcc hr
    have hwD := (hw' hr').hasDerivAt
    have hfD := (hf' hr').hasDerivAt
    have hJD := (hJ' hr').hasDerivAt
    have hzD : deriv z r = deriv w r - k * deriv f r := (hwD.sub (hfD.const_mul k)).deriv
    have hVD : HasDerivAt V (2 * deriv w r - k * deriv f r) r :=
      (hwD.const_mul 2).sub (hfD.const_mul k)
    have hFD : deriv F r = deriv J r * V r + J r * (2 * deriv w r - k * deriv f r) :=
      (hJD.mul hVD).deriv
    rw [scatteringRayEnergyDensity, scatteringRayEnergyDensity, hzD, hFD, hFlux' hr, hODE' hr]
    dsimp only [z, V]
    ring
  have hInt := hF.intervalIntegrable_deriv.const_mul k
  have hIntZ : IntervalIntegrable (scatteringRayEnergyDensity p q z) volume a R := by
    apply (hEnergy.sub hInt).congr_ae
    change ∀ᵐ r ∂volume.restrict (uIoc a R),
      scatteringRayEnergyDensity p q w r - k * deriv F r = scatteringRayEnergyDensity p q z r
    rw [ae_restrict_iff' measurableSet_uIoc]
    exact hIdentity.mono fun r hr hmem ↦ by linarith only [hr hmem]
  have hFR : F R = J R * w R := by
    dsimp only [F, V, k]
    rw [hBoundary, mul_one]
    ring
  have hFa : F a = 0 := by
    calc
      F a = 2 * (J a * w a) - k * (J a * f a) := by dsimp only [F, V]; ring
      _ = 0 := by rw [hInnerF, hInnerW, mul_zero, mul_zero, sub_self]
  change (∫ r in a..R, scatteringRayEnergyDensity p q w r) = J R * w R ^ 2 +
    (∫ r in a..R, scatteringRayEnergyDensity p q z r)
  rw [intervalIntegral.integral_congr_ae hIdentity, intervalIntegral.integral_add hIntZ hInt,
    intervalIntegral.integral_const_mul, hF.integral_deriv_eq_sub, hFR, hFa, sub_zero]
  dsimp only [k]
  ring

/-- The minimum energy for a prescribed outer value equals the outward
flux times the square of that value. -/
theorem scatteringRayEnergy_ge_boundary {p q f J w : ℝ → ℝ} {a R : ℝ} (haR : a ≤ R)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hf : AbsolutelyContinuousOnInterval f a R) (hJ : AbsolutelyContinuousOnInterval J a R)
    (hw : AbsolutelyContinuousOnInterval w a R)
    (hFlux : ∀ᵐ r : ℝ, r ∈ uIoc a R → J r = p r * deriv f r)
    (hODE : ∀ᵐ r : ℝ, r ∈ uIoc a R → deriv J r = q r * f r)
    (hBoundary : f R = 1) (hInnerF : J a * f a = 0) (hInnerW : J a * w a = 0)
    (hEnergy : IntervalIntegrable (scatteringRayEnergyDensity p q w) volume a R) :
    J R * w R ^ 2 ≤ scatteringRayEnergy p q a R w := by
  rw [scatteringRayEnergy_eq_boundary_add_remainder hf hJ hw hFlux hODE hBoundary hInnerF hInnerW hEnergy]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_ae haR (Eventually.of_forall fun r ↦
    add_nonneg (mul_nonneg (hp r) (sq_nonneg _)) (mul_nonneg (hq r) (sq_nonneg _))))

/-- The energy of a normalized ray scattering solution is its outward flux. -/
theorem scatteringRayEnergy_eq_boundary {p q f J : ℝ → ℝ} {a R : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a R) (hJ : AbsolutelyContinuousOnInterval J a R)
    (hFlux : ∀ᵐ r : ℝ, r ∈ uIoc a R → J r = p r * deriv f r)
    (hODE : ∀ᵐ r : ℝ, r ∈ uIoc a R → deriv J r = q r * f r)
    (hBoundary : f R = 1) (hInner : J a * f a = 0)
    (hEnergy : IntervalIntegrable (scatteringRayEnergyDensity p q f) volume a R) :
    scatteringRayEnergy p q a R f = J R := by
  rw [scatteringRayEnergy_eq_boundary_add_remainder hf hJ hf hFlux hODE hBoundary hInner hInner hEnergy]
  simp [hBoundary, scatteringRayEnergy, scatteringRayEnergyDensity]

/-- The physical radial ray energy in the rescaled kinetic units. -/
def radialScatteringRayEnergy (V : ℝ → ℝ) (a R : ℝ) (w : ℝ → ℝ) : ℝ :=
  scatteringRayEnergy (fun r ↦ rescaledKineticCoefficient * r ^ 2) (fun r ↦ V r * r ^ 2 / 2) a R w

/-- For a bounded repulsion extending to the origin, the ray energy
has the scattering-length lower bound with the spherical factor. -/
theorem radialScatteringRayEnergy_ge_scatteringLength {V f J w : ℝ → ℝ} {a R : ℝ}
    (hR : 0 ≤ R) (hV : ∀ r, 0 ≤ V r)
    (hf : AbsolutelyContinuousOnInterval f 0 R) (hJ : AbsolutelyContinuousOnInterval J 0 R)
    (hw : AbsolutelyContinuousOnInterval w 0 R)
    (hFlux : ∀ᵐ r : ℝ, r ∈ uIoc 0 R → J r = rescaledKineticCoefficient * r ^ 2 * deriv f r)
    (hODE : ∀ᵐ r : ℝ, r ∈ uIoc 0 R → deriv J r = (V r * r ^ 2 / 2) * f r)
    (hBoundary : f R = 1) (hOrigin : J 0 = 0)
    (hEnd : J R = rescaledKineticCoefficient * (a / (1 - a / R)))
    (hEnergy : IntervalIntegrable (scatteringRayEnergyDensity
      (fun r ↦ rescaledKineticCoefficient * r ^ 2) (fun r ↦ V r * r ^ 2 / 2) w) volume 0 R) :
    rescaledKineticCoefficient * (a / (1 - a / R)) * w R ^ 2 ≤ radialScatteringRayEnergy V 0 R w := by
  rw [← hEnd]
  exact scatteringRayEnergy_ge_boundary hR
    (fun r ↦ mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg r))
    (fun r ↦ div_nonneg (mul_nonneg (hV r) (sq_nonneg r)) (by norm_num))
    hf hJ hw hFlux hODE hBoundary (by rw [hOrigin, zero_mul]) (by rw [hOrigin, zero_mul]) hEnergy

end
end BoseEinstein
