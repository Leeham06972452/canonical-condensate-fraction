import BoseEinstein.WarmTransportBathKernel
import BoseEinstein.ZeroModeSpatialKernel

/-! Summing each tagged bath kernel before estimating the endpoint integral. -/

namespace BoseEinstein

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 550000 in
/-- Sum over the bath root and its closing permutation using the exact
sector factorial and interaction partition. -/
theorem sum_openBath_integrated_mark_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T)
    {g : Torus b.side → Torus b.side → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    let t := T.val⁻¹ / 2
    let Z := ENNReal.ofReal (interactionPartitionFunction b v T)
    let ν := (volume : Measure (Torus b.side))
    let D := (b.particles : ℝ≥0∞) / ν univ
    (∑ j : Fin b.particles, ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ x, ∫⁻ y,
      openRootDensity b v t j σ y x * g x y) ≤
      (b.particles.factorial : ℝ≥0∞) * Z * D * ∫⁻ x, ∫⁻ y, g x y := by
  intro t Z ν D
  let P := Equiv.Perm (Fin b.particles)
  let Nf := (b.particles.factorial : ℝ≥0∞)
  let X := Torus b.side × Torus b.side
  let μ : Measure X := ν.prod ν
  let F (j : Fin b.particles) (σ : P) (z : X) := openRootDensity b v t j σ z.2 z.1 * g z.1 z.2
  have hF (j : Fin b.particles) (σ : P) : Measurable (F j σ) :=
    ((measurable_openRootDensity b v t j σ).comp measurable_swap).mul hg
  have hEq (j : Fin b.particles) (σ : P) : (∫⁻ x, ∫⁻ y, F j σ (x, y)) = ∫⁻ z, F j σ z ∂μ :=
    (lintegral_prod _ (hF j σ).aemeasurable).symm
  have hPoint (z : X) : (∑ j : Fin b.particles, ∑ σ : P, F j σ z) ≤ Nf * Z * D * g z.1 z.2 := by
    let J := ∑ j : Fin b.particles, ∑ σ : P, openRootDensity b v t j σ z.2 z.1
    have hKernel : canonicalOpenCycleKernel b v T z.2 z.1 = (Z⁻¹ * Nf⁻¹) * J := rfl
    have hNorm : Nf * Z * (Z⁻¹ * Nf⁻¹) = 1 := by
      rw [show Nf * Z * (Z⁻¹ * Nf⁻¹) = (Nf * Nf⁻¹) * (Z * Z⁻¹) by ac_rfl,
        ENNReal.mul_inv_cancel (by dsimp [Nf]; positivity) (ENNReal.natCast_ne_top _),
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top, one_mul]
    have hBound : J ≤ Nf * Z * D := by
      have h : Nf * Z * canonicalOpenCycleKernel b v T z.2 z.1 ≤ Nf * Z * D :=
        mul_le_mul' le_rfl (canonicalOpenCycleKernel_le_density b v T hZ z.2 z.1)
      rwa [hKernel, ← mul_assoc, hNorm, one_mul] at h
    simpa only [F, ← Finset.sum_mul] using mul_le_mul' hBound (le_rfl : g z.1 z.2 ≤ g z.1 z.2)
  change (∑ j : Fin b.particles, ∑ σ : P, ∫⁻ x, ∫⁻ y, F j σ (x, y)) ≤ Nf * Z * D * ∫⁻ x, ∫⁻ y, g x y
  simp_rw [hEq]
  have hSum (j : Fin b.particles) : (∑ σ : P, ∫⁻ z, F j σ z ∂μ) =
      ∫⁻ z, ∑ σ : P, F j σ z ∂μ := (lintegral_finsetSum _ (fun σ _ ↦ hF j σ)).symm
  simp_rw [hSum]
  have hProd : (∫⁻ x : Torus b.side, ∫⁻ y : Torus b.side, g x y) = ∫⁻ z, Function.uncurry g z ∂μ :=
    (lintegral_prod _ hg.aemeasurable).symm
  rw [← lintegral_finsetSum (μ := μ) _ (f := fun j z ↦ ∑ σ : P, F j σ z)
    (fun j _ ↦ Finset.measurable_fun_sum _ (fun σ _ ↦ hF j σ)), hProd, ← lintegral_const_mul _ hg]
  exact lintegral_mono hPoint

end
end BoseEinstein
