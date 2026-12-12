import BoseEinstein.Affinity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# From overlap moments to total mass error

The exponential moment of the number of coincident assignments
controls the smaller exponential moments in the likelihood estimate.
-/

namespace BoseEinstein

open MeasureTheory Filter Set

noncomputable section

/-- A smaller exponential parameter costs at most its fraction of the
larger exponential moment above one. -/
theorem exp_mul_sub_one_le_scaled {z κ : ℝ} (hκ : 0 < κ) (hz₀ : 0 ≤ z) (hzκ : z ≤ κ) (I : ℝ) :
    Real.exp (z * I) - 1 ≤ (z / κ) * (Real.exp (κ * I) - 1) := by
  let θ := z / κ
  have hθ₀ : 0 ≤ θ := div_nonneg hz₀ hκ.le
  have hθ₁ : θ ≤ 1 := (div_le_one hκ).mpr hzκ
  have hC := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (κ * I))
    (sub_nonneg.mpr hθ₁) hθ₀ (sub_add_cancel (1 : ℝ) θ)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hC
  have hMul : θ * (κ * I) = z * I := by
    dsimp only [θ]
    field_simp
  rw [hMul] at hC
  calc
    _ ≤ (1 - θ + θ * Real.exp (κ * I)) - 1 := sub_le_sub_right hC _
    _ = _ := by dsimp only [θ]; ring

/-- The expectation bound holds for a nonnegative overlap count on any
measure space with finite overlap moment. -/
theorem integral_exp_overlap_sub_one_le_scaled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {I : Ω → ℝ} (hI : AEStronglyMeasurable I μ) (hI₀ : 0 ≤ᵐ[μ] I) {z κ : ℝ}
    (hκ : 0 < κ) (hz₀ : 0 ≤ z) (hzκ : z ≤ κ)
    (hMoment : Integrable (fun ω ↦ Real.exp (κ * I ω) - 1) μ) :
    (∫ ω, Real.exp (z * I ω) - 1 ∂μ) ≤ (z / κ) * ∫ ω, Real.exp (κ * I ω) - 1 ∂μ := by
  have hMeas : AEStronglyMeasurable (fun ω ↦ Real.exp (z * I ω) - 1) μ :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hI.const_mul _)).sub aestronglyMeasurable_const
  have hZ₀ : ∀ᵐ ω ∂μ, 0 ≤ Real.exp (z * I ω) - 1 := by
    filter_upwards [hI₀] with ω hω
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hz₀ hω))
  have hPoint (ω : Ω) : Real.exp (z * I ω) - 1 ≤ (z / κ) * (Real.exp (κ * I ω) - 1) :=
    exp_mul_sub_one_le_scaled hκ hz₀ hzκ (I ω)
  have hIκ : Integrable (fun ω ↦ (z / κ) * (Real.exp (κ * I ω) - 1)) μ := hMoment.const_mul _
  have hInt : Integrable (fun ω ↦ Real.exp (z * I ω) - 1) μ := by
    refine hIκ.mono' hMeas ?_
    filter_upwards [hZ₀] with ω hω
    rw [Real.norm_of_nonneg hω]
    exact hPoint ω
  calc
    _ ≤ ∫ ω, (z / κ) * (Real.exp (κ * I ω) - 1) ∂μ :=
      integral_mono hInt hIκ hPoint
    _ = _ := integral_const_mul _ _

/-- The second-moment likelihood estimate gives a total mass error
bounded by the square root of the scaled overlap moment. -/
theorem integral_abs_error_le_of_overlapMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {I r : Ω → ℝ}
    (hI : AEStronglyMeasurable I μ) (hI₀ : 0 ≤ᵐ[μ] I) (hr : MemLp r 2 μ)
    {z κ : ℝ} (hκ : 0 < κ) (hz₀ : 0 ≤ z) (hzκ : z ≤ κ)
    (hMoment : Integrable (fun ω ↦ Real.exp (κ * I ω) - 1) μ)
    (hSq : (∫ ω, r ω ^ 2 ∂μ) ≤ ∫ ω, Real.exp (z * I ω) - 1 ∂μ) :
    (∫ ω, |r ω| ∂μ) ≤ Real.sqrt ((z / κ) * ∫ ω, Real.exp (κ * I ω) - 1 ∂μ) :=
  (integral_abs_le_sqrt_secondMoment hr).trans (Real.sqrt_le_sqrt
    (hSq.trans (integral_exp_overlap_sub_one_le_scaled hI hI₀ hκ hz₀ hzκ hMoment)))

end
end BoseEinstein
