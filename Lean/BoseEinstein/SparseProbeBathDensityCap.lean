import BoseEinstein.SparseProbeWarmBathBudget

/-! Heat convolution converts a common-translate almost-everywhere
density cap into the pointwise cap used by the bath budget. -/

namespace BoseEinstein

open MeasureTheory Set OAI.HardSphere
open scoped ENNReal

open private measurePreserving_torus_add_right from BoseEinstein.UniformRootContact

noncomputable section

set_option maxHeartbeats 350000 in
/-- Convolution with normalized free heat preserves a joint density
bound over any common translation of a finite list of centers. -/
theorem sparseProbe_sum_smoothedDensity_le {I : Type*} [Fintype I] (L : SideLength)
    {t : ℝ} (ht : 0 < t) (center : I → Torus L) {D : Torus L → ℝ≥0∞} (hD : Measurable D)
    (B : ℝ≥0∞) (hCap : ∀ᵐ z ∂(volume : Measure (Torus L)), ∑ i, D (z + center i) ≤ B)
    (z : Torus L) :
    (∑ i, ∫⁻ y, freeTorusHeatKernel L t (z + center i) y * D y) ≤ B := by
  let g (y : Torus L) : ℝ≥0∞ := freeTorusHeatKernel L t z y
  have hin (x : Torus L) : Measurable (fun y : Torus L ↦ (x, y)) := measurable_prodMk_left
  have hg : Measurable g := by
    have h := (measurable_freeTorusHeatKernel L t).comp (hin z)
    simpa only [g, Function.comp_def] using h
  have hShift (i : I) : (∫⁻ y, freeTorusHeatKernel L t (z + center i) y * D y) =
      ∫⁻ y, g y * D (y + center i) := by
    let F (y : Torus L) := freeTorusHeatKernel L t (z + center i) y * D y
    have hG : Measurable F := by
      have h := ((measurable_freeTorusHeatKernel L t).comp (hin (z + center i))).mul hD
      change Measurable ((fun y : Torus L ↦ freeTorusHeatKernel L t (z + center i) y) * D)
      simpa only [Function.comp_def] using h
    change (∫⁻ y, F y) = _
    rw [← (measurePreserving_torus_add_right L (center i)).lintegral_comp hG]
    apply lintegral_congr
    intro y
    have hHeat : freeTorusHeatKernel L t (z + center i) (y + center i) = freeTorusHeatKernel L t z y := by
      unfold freeTorusHeatKernel
      apply Finset.prod_congr rfl
      intro j _
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
    exact congrArg (fun a ↦ a * D (y + center i)) hHeat
  let F (i : I) (y : Torus L) := g y * D (y + center i)
  have hF (i : I) : Measurable (F i) := hg.mul (hD.comp (measurable_id.add_const (center i)))
  calc
    _ = ∑ i, ∫⁻ y, F i y := Finset.sum_congr rfl fun i _ ↦ hShift i
    _ = ∫⁻ y, ∑ i, F i y := (lintegral_finsetSum _ (fun i _ ↦ hF i)).symm
    _ = ∫⁻ y, g y * ∑ i, D (y + center i) := lintegral_congr fun y ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∫⁻ y, g y * B := lintegral_mono_ae <| hCap.mono fun _ hy ↦ mul_le_mul' le_rfl hy
    _ = _ := by
      simp_rw [mul_comm _ B]
      rw [lintegral_const_mul B hg, lintegral_freeTorusHeatKernel_right L ht z, mul_one]

/-- The actual smoothed two-sector bath envelope has the pointwise cap
for every common shift, provided the two unsmoothed sector densities
have the corresponding almost-everywhere caps. -/
theorem sparseProbe_sum_smoothedBathDensity_le {I : Type*} [Fintype I] (b : Box)
    (v : Interaction) (T : Temperature) (w : Torus b.side → ℝ)
    {buffer : ℝ} (hBuffer : 0 < buffer) (q qPrev : ℝ≥0∞)
    (center : I → Torus b.side)
    (hNow : Measurable (canonicalStaticFieldCutOneBodyDensity b v T w (-1)))
    (hPrev : Measurable (canonicalStaticFieldCutOneBodyDensity (b.withParticles (b.particles - 1)) v T w (-1)))
    (A B : ℝ≥0∞)
    (hA : ∀ᵐ z ∂(volume : Measure (Torus b.side)),
      ∑ i, q * canonicalStaticFieldCutOneBodyDensity b v T w (-1) (z + center i) ≤ A)
    (hB : ∀ᵐ z ∂(volume : Measure (Torus b.side)),
      ∑ i, qPrev * canonicalStaticFieldCutOneBodyDensity (b.withParticles (b.particles - 1)) v T w (-1)
        (z + center i) ≤ B) (z : Torus b.side) :
    (∑ i, sparseProbeSmoothedBathDensity b v T w buffer q qPrev (z + center i)) ≤
      (Fintype.card I : ℝ≥0∞) + (A + B) := by
  let D (y : Torus b.side) := q * canonicalStaticFieldCutOneBodyDensity b v T w (-1) y +
    qPrev * canonicalStaticFieldCutOneBodyDensity (b.withParticles (b.particles - 1)) v T w (-1) y
  have hD : Measurable D := (hNow.const_mul q).add (hPrev.const_mul qPrev)
  have hCap : ∀ᵐ z ∂(volume : Measure (Torus b.side)), ∑ i, D (z + center i) ≤ A + B := by
    filter_upwards [hA, hB] with z hA hB
    unfold D
    rw [Finset.sum_add_distrib]
    exact add_le_add hA hB
  change (∑ i, (1 + ∫⁻ y, freeTorusHeatKernel b.side buffer (z + center i) y * D y)) ≤ _
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact add_le_add le_rfl (sparseProbe_sum_smoothedDensity_le b.side hBuffer center hD (A + B) hCap z)

end
end BoseEinstein
