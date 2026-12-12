import BoseEinstein.ScatteringAnnulusAverage
import BoseEinstein.ScatteringRadialRatio

/-!
# Normalized scattering profiles for bounded repulsions

The reduced radial equation gives a regular scattering profile with
the correct origin flux, boundary normalization and exterior
scattering coefficient.
-/

namespace BoseEinstein

open Filter MeasureTheory Set

noncomputable section

/-- The coefficient in the reduced radial equation in the rescaled units. -/
def scatteringReducedCoefficient (V : ℝ → ℝ) (r : ℝ) : ℝ :=
  V r / (2 * rescaledKineticCoefficient)

/-- Scattering length of a bounded radial repulsion of range `R₀`
in the rescaled units. -/
def boundedRadialScatteringLength (V : ℝ → ℝ) (R₀ : ℝ) : ℝ :=
  scatteringLengthOfReducedSolution (scatteringReducedCoefficient V) R₀

private theorem scatteringReducedCoefficient_mem_Icc {V : ℝ → ℝ} {C : ℝ}
    (hV : ∀ r, V r ∈ Icc (0 : ℝ) C) (r : ℝ) :
    scatteringReducedCoefficient V r ∈ Icc (0 : ℝ) (C / (2 * rescaledKineticCoefficient)) :=
  ⟨div_nonneg (hV r).1 (mul_nonneg (by norm_num) rescaledKineticCoefficient_pos.le),
    div_le_div_of_nonneg_right (hV r).2 (mul_nonneg (by norm_num) rescaledKineticCoefficient_pos.le)⟩

theorem boundedRadialScatteringLength_nonneg_lt {V : ℝ → ℝ} {C R₀ : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C) (hR₀ : 0 < R₀) :
    0 ≤ boundedRadialScatteringLength V R₀ ∧ boundedRadialScatteringLength V R₀ < R₀ :=
  scatteringLengthOfReducedSolution_nonneg_lt
    (hMeas.div_const (2 * rescaledKineticCoefficient)) (scatteringReducedCoefficient_mem_Icc hV) hR₀

/-- The regular solution normalized to equal one at the cutoff radius. -/
def boundedScatteringRadialInterior (V : ℝ → ℝ) (R r : ℝ) : ℝ :=
  (R / scatteringReducedSolution (scatteringReducedCoefficient V) R) *
    scatteringRadialRatio (scatteringReducedCoefficient V) r

/-- The actual normalized radial solution and its flux satisfy the
hypotheses of the ball scattering identity. -/
theorem boundedScatteringRadialInterior_flux {V : ℝ → ℝ} {C R₀ R : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hSupp : ∀ r, R₀ < r → V r = 0) (hR : R₀ ≤ R) :
    let f := boundedScatteringRadialInterior V R
    ∃ J : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 R ∧ AbsolutelyContinuousOnInterval J 0 R ∧
      (∀ᵐ r, r ∈ uIoc 0 R → J r = rescaledKineticCoefficient * r ^ 2 * deriv f r) ∧
      (∀ᵐ r, r ∈ uIoc 0 R → deriv J r = (V r * r ^ 2 / 2) * f r) ∧
      f R = 1 ∧ J 0 = 0 ∧
      J R = rescaledKineticCoefficient * (boundedRadialScatteringLength V R₀ /
        (1 - boundedRadialScatteringLength V R₀ / R)) := by
  let c := rescaledKineticCoefficient
  let q := scatteringReducedCoefficient V
  let g := scatteringReducedSolution q
  let I := scatteringReducedPrimitive q
  let a := boundedRadialScatteringLength V R₀
  let D := R / g R
  let f (t : ℝ) := D * scatteringRadialRatio q t
  let J (t : ℝ) := (c * D) * (t * (1 + I t) - g t)
  have hq : Measurable q := hMeas.div_const (2 * c)
  have hB := scatteringReducedCoefficient_mem_Icc hV
  have hqSupp (t : ℝ) (ht : R₀ < t) : q t = 0 := by
    simp only [q, scatteringReducedCoefficient, hSupp t ht, zero_div]
  have hPos : 0 < R := hR₀.trans_le hR
  have hgR : 0 < g R := hPos.trans_le (scatteringReducedSolution_bounds hq hB hPos.le).1
  have hg₀ : g 0 = 0 := by
    dsimp only [g]
    rw [scatteringReducedSolution_eq_integral hq hB le_rfl, intervalIntegral.integral_same, add_zero]
  have ha : a < R := (boundedRadialScatteringLength_nonneg_lt hMeas hV hR₀).2.trans_le hR
  have hDen : 0 < 1 - a / R := sub_pos.2 ((div_lt_one hPos).2 ha)
  have hACf : AbsolutelyContinuousOnInterval f 0 R :=
    (absolutelyContinuous_scatteringRadialRatio hq hB hPos.le).const_mul D
  have hACI : AbsolutelyContinuousOnInterval I 0 R := absolutelyContinuous_scatteringReducedPrimitive hq hB hPos.le
  have hACg : AbsolutelyContinuousOnInterval g 0 R := absolutelyContinuous_scatteringReducedSolution hq hB hPos.le
  have hIdC : ContDiff ℝ 1 (fun t : ℝ ↦ t) := contDiff_id
  have hACId : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) 0 R :=
    hIdC.contDiffOn.absolutelyContinuousOnInterval
  have hOneC : ContDiff ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hACOne : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : ℝ)) 0 R :=
    hOneC.contDiffOn.absolutelyContinuousOnInterval
  have hACJ : AbsolutelyContinuousOnInterval J 0 R :=
    ((hACId.mul (hACOne.add hACI)).sub hACg).const_mul (c * D)
  refine ⟨J, hACf, hACJ, ?_, ?_, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hPos.le] at ht
    have hDeriv := (hasDerivAt_scatteringRadialRatio hq hB ht.1).const_mul D
    change HasDerivAt f (D * ((t * (1 + I t) - g t) / t ^ 2)) t at hDeriv
    change J t = c * t ^ 2 * deriv f t
    rw [hDeriv.deriv]
    dsimp only [J, c]
    field_simp [ht.1.ne']
  · have hPI := intervalIntegrable_scatteringReducedPotential hq hB le_rfl hPos.le
    filter_upwards [hPI.ae_hasDerivAt_integral] with t ht ht'
    have hDI : HasDerivAt I (q t * g t) t := ht (uIoc_subset_uIcc ht') 0 left_mem_uIcc
    rw [uIoc_of_le hPos.le] at ht'
    have hProd : HasDerivAt (fun s : ℝ ↦ s * (1 + I s)) ((1 + I t) + t * (q t * g t)) t := by
      have h := (hasDerivAt_id t).mul (hDI.const_add 1)
      change HasDerivAt (fun s : ℝ ↦ s * (1 + I s)) (1 * (1 + I t) + t * (q t * g t)) t at h
      simpa only [one_mul] using h
    have hDJ : HasDerivAt J ((c * D) * (t * (q t * g t))) t :=
      ((hProd.sub (hasDerivAt_scatteringReducedSolution hq hB ht'.1)).const_mul
        (c * D)).congr_deriv (by ring)
    rw [hDJ.deriv]
    change (c * D) * (t * (q t * g t)) = (V t * t ^ 2 / 2) * f t
    simp only [q, scatteringReducedCoefficient, f, scatteringRadialRatio, ite_eq_left ht'.1]
    change (c * D) * (t * ((V t / (2 * c)) * g t)) =
      (V t * t ^ 2 / 2) * (D * (g t / t))
    have hc : c ≠ 0 := rescaledKineticCoefficient_pos.ne'
    field_simp [hc, ht'.1.ne']
  · change f R = 1
    simp only [f, D, scatteringRadialRatio, ite_eq_left hPos]
    change (R / g R) * (g R / R) = 1
    field_simp [hPos.ne', hgR.ne']
  · simp only [J, hg₀, zero_mul, sub_zero, mul_zero]
  · have hSlope : 0 < 1 + I R₀ := by
      linarith [scatteringReducedPrimitive_nonneg hq hB hR₀.le]
    have hExt : g R = (1 + I R₀) * (R - a) :=
      scatteringReducedSolution_eq_exterior hq hB hR₀.le hqSupp hR
    have hIExt : I R = I R₀ := scatteringReducedPrimitive_eq_of_outside hq hB hR₀.le hqSupp hR
    change c * (R / g R) * (R * (1 + I R) - g R) = c * (a / (1 - a / R))
    rw [hExt, hIExt]
    field_simp [hPos.ne', hSlope.ne', (sub_pos.2 ha).ne', hDen.ne']
    ring

/-- The normalized profile hypotheses in the ball inequality hold for
every bounded measurable nonnegative radial potential of finite range. -/
theorem hasNormalizedScatteringProfile_of_bounded {V : ℝ → ℝ} {C R₀ R : ℝ}
    (hMeas : Measurable V) (hV : ∀ r, V r ∈ Icc (0 : ℝ) C)
    (hR₀ : 0 < R₀) (hSupp : ∀ r, R₀ < r → V r = 0) (hR : R₀ ≤ R) :
    HasNormalizedScatteringProfile V (boundedRadialScatteringLength V R₀) R :=
  ⟨boundedScatteringRadialInterior V R, boundedScatteringRadialInterior_flux hMeas hV hR₀ hSupp hR⟩

end
end BoseEinstein
