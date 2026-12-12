import BoseEinstein.FreeOpenCycleMeasure
import BoseEinstein.ScatteringTrialOrderedLists
import BoseEinstein.ScatteringTrialConstantModePosition

/-!
# Physical nonnegative loop and open-chain weights
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

noncomputable section

set_option maxHeartbeats 900000

/-- The mass-gap factor of one physical thermal step. -/
def scatteringThermalStepMass (β m : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(β * m)))

/-- The real-space kernel associated to one massive thermal step. -/
def scatteringSpatialThermalKernel (L : SideLength) (β m : ℝ) (x y : Torus L) : ℝ≥0∞ :=
  scatteringThermalStepMass β m * freeTorusHeatKernel L (rescaledKineticCoefficient * β) x y

theorem measurable_scatteringSpatialThermalKernel (L : SideLength) (β m : ℝ) :
    Measurable (fun p : Torus L × Torus L ↦ scatteringSpatialThermalKernel L β m p.1 p.2) :=
  measurable_const.mul (measurable_freeTorusHeatKernel L _)

private def spatialLoopProduct {Ω : Type*} (B : Ω × Ω → ℝ≥0∞) (n : ℕ) (x : Fin (n + 1) → Ω) : ℝ≥0∞ :=
  ∏ i, B (x i, x (finRotate (n + 1) i))

private theorem measurable_spatialLoopProduct {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω × Ω → ℝ≥0∞} (hB : Measurable B) (n : ℕ) : Measurable (spatialLoopProduct B n) :=
  Finset.measurable_fun_prod _ (fun i _ ↦ hB.comp
    ((measurable_pi_apply i).prodMk (measurable_pi_apply (finRotate (n + 1) i))))

private def spatialOpenProduct {Ω : Type*} (B : Ω × Ω → ℝ≥0∞) (n : ℕ) (x : Fin (n + 1) → Ω) : ℝ≥0∞ :=
  openChainWeight B (x 0) (fun i : Fin n ↦ x i.succ)

private theorem measurable_spatialOpenProduct {Ω : Type*} [MeasurableSpace Ω]
    {B : Ω × Ω → ℝ≥0∞} (hB : Measurable B) (n : ℕ) : Measurable (spatialOpenProduct B n) := by
  have h : Measurable (fun X : Fin (n + 1) → Ω ↦ (X 0, fun i : Fin n ↦ X i.succ)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr (fun i : Fin n ↦ measurable_pi_apply i.succ))
  exact (measurable_openChainWeight hB n).comp h

/-- Cyclic intensity of a positive-length ordered physical list. -/
def scatteringSpatialLoopDensity (L : SideLength) (β m : ℝ) (n : ℕ)
    (x : Fin (n + 1) → Torus L) : ℝ≥0∞ :=
  (n + 1 : ℝ≥0∞)⁻¹ * spatialLoopProduct (fun p ↦ scatteringSpatialThermalKernel L β m p.1 p.2) n x

/-- Intensity of an open chain of positive length with the displaced
constant-mode endpoints. -/
def scatteringSpatialOpenDensity (L : SideLength) (β m D : ℝ) (n : ℕ)
    (x : Fin (n + 1) → Torus L) : ℝ≥0∞ :=
  ENNReal.ofReal D * (1 - scatteringThermalStepMass β m) ^ 2 *
    spatialOpenProduct (fun p ↦ scatteringSpatialThermalKernel L β m p.1 p.2) n x

theorem measurable_scatteringSpatialLoopDensity (L : SideLength) (β m : ℝ) (n : ℕ) :
    Measurable (scatteringSpatialLoopDensity L β m n) :=
  measurable_const.mul (measurable_spatialLoopProduct (measurable_scatteringSpatialThermalKernel L β m) n)

theorem measurable_scatteringSpatialOpenDensity (L : SideLength) (β m D : ℝ) (n : ℕ) :
    Measurable (scatteringSpatialOpenDensity L β m D n) :=
  measurable_const.mul (measurable_spatialOpenProduct (measurable_scatteringSpatialThermalKernel L β m) n)

/-- The sum of the physical loop and open-chain intensity measures. -/
def scatteringSpatialListIntensity (L : SideLength) (β m D : ℝ) :
    Measure (ScatteringTrialOrderedList (Torus L)) :=
  Measure.sum (fun n ↦ Measure.map (Sigma.mk (n + 1))
    ((Measure.pi fun _ : Fin (n + 1) ↦ volume).withDensity
      (fun x ↦ scatteringSpatialLoopDensity L β m n x + scatteringSpatialOpenDensity L β m D n x)))

end
end BoseEinstein

