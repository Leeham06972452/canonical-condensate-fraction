import BoseEinstein.IdealAnnulusPhysicalCellTrace

/-!
# Square root of the bounded pair form

Multiplication by the square root of the pair energy is bounded on the
configuration Hilbert space. Its squared norm is the potential term
of the physical quadratic form.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal

noncomputable section

private theorem memLp_sqrtPairEnergy (b : Box) (v : Interaction) :
    MemLp (fun X ↦ (Real.sqrt (v.pairEnergy b X) : ℂ)) ∞ (volume : Measure (Configuration b)) := by
  obtain ⟨C, _, hC⟩ := v.pairEnergy_bounded b
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (v.measurable_pairEnergy b))).aestronglyMeasurable
    (Real.sqrt C) (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hC X)

private def sqrtPairEnergyLinf (b : Box) (v : Interaction) :
    Lp ℂ ∞ (volume : Measure (Configuration b)) :=
  (memLp_sqrtPairEnergy b v).toLp _

/-- The square root multiplication operator for the pair term. -/
def sqrtPairEnergyOperator (b : Box) (v : Interaction) : ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (sqrtPairEnergyLinf b v)

theorem sqrtPairEnergyOperator_ae_eq (b : Box) (v : Interaction) (f : ConfigurationL2 b) :
    sqrtPairEnergyOperator b v f =ᵐ[volume] fun X ↦ (Real.sqrt (v.pairEnergy b X) : ℂ) * f X := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (sqrtPairEnergyLinf b v) f
  refine h.trans ?_
  filter_upwards [(memLp_sqrtPairEnergy b v).coeFn_toLp] with X hX
  change (sqrtPairEnergyLinf b v) X = _ at hX
  change (sqrtPairEnergyLinf b v) X * f X = _
  rw [hX]

theorem norm_sqrtPairEnergyOperator_sq (b : Box) (v : Interaction) (f : ConfigurationL2 b) :
    ‖sqrtPairEnergyOperator b v f‖ ^ 2 = ∫ X, v.pairEnergy b X * ‖f X‖ ^ 2 := by
  let g := sqrtPairEnergyOperator b v f
  have h := norm_toLp_complex_sq (Lp.memLp g)
  rw [Lp.toLp_coeFn] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [sqrtPairEnergyOperator_ae_eq b v f] with X hX
  change g X = _ at hX
  rw [hX, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (v.pairEnergy_nonneg b X)]

end
end BoseEinstein
