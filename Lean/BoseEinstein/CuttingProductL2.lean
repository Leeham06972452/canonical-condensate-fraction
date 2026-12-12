import BoseEinstein.CuttingProductMeasurement

/-!
# Product test vectors in the configuration Hilbert space
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite ν]

private theorem memLp_cutProductL2 (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    MemLp (fun p : X × Y ↦ u p.1 * v p.2) 2 (μ.prod ν) := by
  have hU := (Lp.stronglyMeasurable u).measurable.comp (measurable_fst : Measurable (Prod.fst : X × Y → X))
  have hV := (Lp.stronglyMeasurable v).measurable.comp (measurable_snd : Measurable (Prod.snd : X × Y → Y))
  apply (memLp_two_iff_integrable_sq_norm (hU.mul hV).aestronglyMeasurable).mpr
  have h₀ := (Lp.memLp u).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have h₁ := (Lp.memLp v).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  change Integrable (fun p : X × Y ↦ ‖u p.1 * v p.2‖ ^ 2) (μ.prod ν)
  simpa only [norm_mul, mul_pow] using h₀.mul_prod h₁

/-- The tensor product of two square-integrable scalar waves on a
product configuration space. -/
def cutProductL2 (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (memLp_cutProductL2 u v).toLp (fun p : X × Y ↦ u p.1 * v p.2)

theorem cutProductL2_ae (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    cutProductL2 u v =ᵐ[μ.prod ν] fun p ↦ u p.1 * v p.2 :=
  (memLp_cutProductL2 u v).coeFn_toLp

variable [SFinite μ]

theorem inner_cutProductL2 (u u' : Lp ℂ 2 μ) (v v' : Lp ℂ 2 ν) :
    ⟪cutProductL2 u v, cutProductL2 u' v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ := by
  let g (x : X) := u' x * conj (u x)
  let h (y : Y) := v' y * conj (v y)
  calc
    _ = ∫ p : X × Y, g p.1 * h p.2 ∂μ.prod ν := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [cutProductL2_ae u v, cutProductL2_ae u' v'] with p hp hp'
      rw [RCLike.inner_apply, hp, hp']
      simp only [g, h, map_mul]
      ring
    _ = (∫ x, g x ∂μ) * (∫ y, h y ∂ν) := integral_prod_mul g h
    _ = _ := by simp only [L2.inner_def, g, h, RCLike.inner_apply]

theorem orthonormal_cutProductL2 {I J : Type*} {u : I → Lp ℂ 2 μ} {v : J → Lp ℂ 2 ν}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun p : I × J ↦ cutProductL2 (u p.1) (v p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, j⟩ ⟨i', j'⟩
  simp only [inner_cutProductL2, orthonormal_iff_ite.mp hu, orthonormal_iff_ite.mp hv]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- The iterated product coefficient equals the Hilbert-space inner
product. The representation holds for arbitrary square-integrable waves. -/
theorem cutProductCoefficient_eq_inner {f : X × Y → ℂ} (hf : MemLp f 2 (μ.prod ν))
    (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    cutProductCoefficient μ ν f u v = ⟪cutProductL2 u v, hf.toLp f⟫_ℂ := by
  let g (p : X × Y) := conj (u p.1 * v p.2) * f p
  have hG : (fun p : X × Y ↦ ⟪cutProductL2 u v p, hf.toLp f p⟫_ℂ) =ᵐ[μ.prod ν] g := by
    filter_upwards [cutProductL2_ae u v, hf.coeFn_toLp] with p hp hf'
    rw [RCLike.inner_apply, hp, hf']
    simp only [g]
    ring
  have hI : Integrable g (μ.prod ν) := (L2.integrable_inner (𝕜 := ℂ) (cutProductL2 u v) (hf.toLp f)).congr hG
  symm
  calc
    _ = ∫ p, g p ∂μ.prod ν := by rw [L2.inner_def]; exact integral_congr_ae hG
    _ = ∫ y, ∫ x, g (x, y) ∂μ ∂ν := integral_prod_symm g hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      change (∫ x, conj (u x * v y) * f (x, y) ∂μ) =
        conj (v y) * ∫ x, conj (u x) * f (x, y) ∂μ
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [map_mul]
      ring

end
end BoseEinstein
