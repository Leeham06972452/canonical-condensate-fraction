import BoseEinstein.LocalGaussianConcentrationLipschitz
import BoseEinstein.LocalStateIdentificationConditional

/-!
# Gaussian replacement of the conditional upper modes

The affine Gaussian moment estimate and the entropy bound combine into an
expectation estimate for a bounded complex observable of the measured modes.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory InformationTheory
open scoped NNReal ProbabilityTheory

/-- Replace the upper-mode conditional law by an independent linear image
of a standard real Gaussian. The variance factor is controlled by the
operator norm bound `s` on its defining map. -/
theorem norm_integral_sub_le_replace_conditional_gaussian
    {X E G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel X G) [IsMarkovKernel κ] (A : E →L[ℝ] G)
    {f : X × G → ℂ} (hf : Measurable f) {M s : ℝ} (hBound : ∀ z, ‖f z‖ ≤ M)
    (hs : 0 < s) (hA : ‖A‖ ≤ s) {L : ℝ≥0} (hL : 0 < L)
    (hReLip : ∀ x, LipschitzWith L (fun y ↦ (f (x, y)).re))
    (hImLip : ∀ x, LipschitzWith L (fun y ↦ (f (x, y)).im))
    (hKL : klDiv (μ ⊗ₘ κ) (ν.prod ((stdGaussian E).map A)) ≠ ⊤) :
    ‖(∫ z, f z ∂(μ ⊗ₘ κ)) - (∫ z, f z ∂(μ.prod ((stdGaussian E).map A)))‖ ≤
      4 * Real.sqrt (Real.pi ^ 2 * ((L : ℝ) * s) ^ 2 / 8 *
        (klDiv (μ ⊗ₘ κ) (ν.prod ((stdGaussian E).map A))).toReal) := by
  let q := (stdGaussian E).map A
  let : IsProbabilityMeasure q := ⟨by
    rw [show q = (stdGaussian E).map A from rfl,
      Measure.map_apply A.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let C : ℝ := Real.pi ^ 2 * ((L : ℝ) * s) ^ 2 / 8
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hMn {F : G → ℝ} (hLip : LipschitzWith L F) (t : ℝ) :
      (∫ x, Real.exp (t * (F x - ∫ y, F y ∂q)) ∂q) ≤ Real.exp (C * t ^ 2) := by
    calc
      _ ≤ Real.exp (Real.pi ^ 2 * t ^ 2 * ((L : ℝ) * ‖A‖) ^ 2 / 8) :=
        integral_exp_centered_lipschitz_map_stdGaussian_le A hLip t
      _ ≤ Real.exp (Real.pi ^ 2 * t ^ 2 * ((L : ℝ) * s) ^ 2 / 8) := by
        apply Real.exp_le_exp.mpr
        gcongr
      _ = _ := by
        congr 1
        dsimp [C]
        ring
  exact norm_integral_sub_le_replace_conditional μ ν κ q hf hBound hC hKL
    (fun x t ↦ hMn (hReLip x) t) (fun x t ↦ hMn (hImLip x) t)

end BoseEinstein
