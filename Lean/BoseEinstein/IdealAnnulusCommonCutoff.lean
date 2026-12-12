import BoseEinstein.IdealAnnulusBesselTrace

/-!
# A common pointwise cutoff preserves the Bessel bound

A real multiplier between zero and one gives a Bessel family after
multiplication of an orthonormal family. Pointwise equality is interpreted
almost everywhere in the configuration Hilbert space.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

theorem sum_inner_sq_le_of_commonCutoff {Ω X : Type*} [Fintype Ω] [MeasurableSpace X]
    {μ : Measure X} (raw f : Ω → Lp ℂ 2 μ) (hRaw : Orthonormal ℂ raw)
    {c : X → ℝ} (hc : Measurable c) (h₀ : ∀ x, 0 ≤ c x) (h₁ : ∀ x, c x ≤ 1)
    (hf : ∀ a, f a =ᵐ[μ] fun x ↦ (c x : ℂ) * raw a x)
    (x : Lp ℂ 2 μ) : (∑ a, ‖⟪f a, x⟫_ℂ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
  let y (z : X) : ℂ := (c z : ℂ) * x z
  have hy (z : X) : ‖y z‖ ≤ ‖x z‖ := by
    rw [show y z = (c z : ℂ) * x z from rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h₀ z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h₁ z)
  have hMem : MemLp y 2 μ :=
    (Lp.memLp x).of_le ((Complex.continuous_ofReal.measurable.comp hc).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable x)) (Eventually.of_forall hy)
  let yLp := hMem.toLp y
  have hnorm : ‖yLp‖ ≤ ‖x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hMem.coeFn_toLp] with z hz
    rw [show yLp z = y z from hz]
    exact hy z
  have hInner (a : Ω) : ⟪f a, x⟫_ℂ = ⟪raw a, yLp⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf a, hMem.coeFn_toLp] with z hz hyz
    rw [show f a z = (c z : ℂ) * raw a z from hz, show yLp z = (c z : ℂ) * x z from hyz]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  simp_rw [hInner]
  exact (hRaw.sum_inner_products_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)

end
end BoseEinstein
