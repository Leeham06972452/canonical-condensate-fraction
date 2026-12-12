import BoseEinstein.ScatteringTrialKernelCutoffConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The physical thermal kernel agrees with its summable Fourier series
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate Topology
open private norm_planeWave from BoseEinstein.OpenCycleMagnitude

noncomputable section

/-- Fourier summand of a physical massive thermal kernel row. -/
def scatteringThermalKernelMode (L : SideLength) (β m : ℝ) (x y : Torus L) (k : Mode) : ℂ :=
  (massiveIdealModeWeight L β m k : ℂ) * conj (planeWave L k x) * planeWave L k y

theorem norm_scatteringThermalKernelMode (L : SideLength) (β m : ℝ) (x y : Torus L) (k : Mode) :
    ‖scatteringThermalKernelMode L β m x y k‖ = massiveIdealModeWeight L β m k * (L.val ^ 3)⁻¹ := by
  have hq : 0 ≤ massiveIdealModeWeight L β m k := Real.exp_nonneg _
  rw [scatteringThermalKernelMode, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq,
    Complex.norm_conj, norm_planeWave, norm_planeWave, mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt (pow_nonneg L.property.le 3)]

theorem summable_scatteringThermalKernelMode (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ)
    (x y : Torus L) : Summable (scatteringThermalKernelMode L β m x y) := by
  apply Summable.of_norm_bounded ((summable_massiveIdealModeWeight L hβ m).mul_right (L.val ^ 3)⁻¹)
  exact fun k ↦ (norm_scatteringThermalKernelMode L β m x y k).le

/-- On each fixed row the absolutely convergent Fourier series
represents the physical, nonnegative wrapped heat kernel. -/
theorem ae_tsum_scatteringThermalKernelMode_eq (L : SideLength) {β : ℝ} (hβ : 0 < β) (m : ℝ)
    (x : Torus L) :
    (fun y ↦ ∑' k, scatteringThermalKernelMode L β m x y k) =ᵐ[volume]
      (fun y ↦ ((scatteringSpatialThermalKernel L β m x y).toReal : ℂ)) := by
  let A := scatteringCoherentModeExhaustion
  let z (k : Mode) := (massiveIdealModeWeight L β m k : ℂ) * conj (planeWave L k x)
  let f (n : ℕ) := scatteringFiniteTorusOrbital L (A n) z
  let u := scatteringSpatialKernelOrbital L hβ m x
  have hf : Tendsto f atTop (𝓝 u) :=
    (tendsto_scatteringFiniteKernelOrbital L hβ m x).comp tendsto_scatteringCoherentModeExhaustion
  obtain ⟨ns, hns, hLim⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hFine : ∀ᵐ y ∂(volume : Measure (Torus L)), ∀ n,
      f n y = ∑ k ∈ A n, scatteringThermalKernelMode L β m x y k := by
    apply ae_all_iff.mpr
    intro n
    refine (scatteringFiniteTorusOrbital_ae L (A n) z).mono (fun y hy ↦ ?_)
    exact hy.trans (Finset.sum_attach (A n) (scatteringThermalKernelMode L β m x y))
  filter_upwards [hLim, hFine, scatteringSpatialKernelOrbital_ae L hβ m x] with y hy hy' hu
  have hs : Tendsto (fun n ↦ ∑ k ∈ A (ns n), scatteringThermalKernelMode L β m x y k)
      atTop (𝓝 (∑' k, scatteringThermalKernelMode L β m x y k)) :=
    (summable_scatteringThermalKernelMode L hβ m x y).hasSum.comp
      (tendsto_scatteringCoherentModeExhaustion.comp hns.tendsto_atTop)
  have ht : Tendsto (fun n ↦ ∑ k ∈ A (ns n), scatteringThermalKernelMode L β m x y k) atTop
      (𝓝 ((scatteringSpatialThermalKernel L β m x y).toReal : ℂ)) := by
    rw [← hu]
    exact hy.congr (fun n ↦ hy' (ns n))
  exact tendsto_nhds_unique hs ht

end
end BoseEinstein

