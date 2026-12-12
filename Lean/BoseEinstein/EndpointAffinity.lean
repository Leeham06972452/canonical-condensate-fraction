import BoseEinstein.Affinity

/-!
# Endpoint averaging and deletion affinity

An upper bound on a closed endpoint density by a fixed multiple of
its spatial average gives a lower bound on the averaged square-root
kernel. This is the endpoint averaging used in Section 11.
-/

namespace BoseEinstein

open MeasureTheory Filter

noncomputable section

/-- Reverse Jensen for the square root when a density is bounded by a
fixed multiple of its mean. -/
theorem sqrt_mean_div_le_mean_sqrt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (hf₀ : 0 ≤ᵐ[μ] f) {D : ℝ} (hD : 0 < D)
    (hBound : ∀ᵐ x ∂μ, f x ≤ D * (∫ y, f y ∂μ)) :
    Real.sqrt ((∫ x, f x ∂μ) / D) ≤ ∫ x, Real.sqrt (f x) ∂μ := by
  let m := ∫ x, f x ∂μ
  have hm : 0 ≤ m := integral_nonneg_of_ae hf₀
  by_cases hm₀ : m = 0
  · change Real.sqrt (m / D) ≤ _
    rw [hm₀, zero_div, Real.sqrt_zero]
    exact integral_nonneg (fun _ ↦ Real.sqrt_nonneg _)
  have hDm : 0 < D * m := mul_pos hD (lt_of_le_of_ne hm (Ne.symm hm₀))
  let C := Real.sqrt (D * m)
  have hC : 0 < C := Real.sqrt_pos.2 hDm
  have hSqrt : Integrable (fun x ↦ Real.sqrt (f x)) μ := by
    apply (integrable_const C).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    filter_upwards [hBound] with x hx
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using Real.sqrt_le_sqrt hx
  have hMul : ∀ᵐ x ∂μ, f x ≤ C * Real.sqrt (f x) := by
    filter_upwards [hf₀, hBound] with x h₀ hx
    have hL := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg (f x))
    simpa only [Pi.zero_apply, ← pow_two, Real.sq_sqrt h₀] using hL
  have hI := integral_mono_ae hf (hSqrt.const_mul C) hMul
  rw [integral_const_mul] at hI
  have hEq : Real.sqrt (m / D) * C = m := by
    dsimp only [C]
    rw [← Real.sqrt_mul (div_nonneg hm hD.le)]
    rw [show m / D * (D * m) = m ^ 2 by field_simp, Real.sqrt_sq hm]
  exact (le_div_iff₀ hC).2 hEq.le |>.trans ((div_le_iff₀ hC).2 (by simpa only [mul_comm] using hI))

/-- Pairing two independently averaged endpoint weights costs only the
common bound on their density relative to their spatial mean. -/
theorem mean_sqrt_mul_ge_affinity_term {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : Y → ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y) {D : ℝ} (hD : 0 < D)
    (hfB : ∀ᵐ x ∂μ, f x ≤ D * (∫ y, f y ∂μ))
    (hgB : ∀ᵐ y ∂ν, g y ≤ D * (∫ x, g x ∂ν)) :
    Real.sqrt ((∫ x, f x ∂μ) * (∫ y, g y ∂ν)) / D ≤
      ∫ p, Real.sqrt (f p.1 * g p.2) ∂μ.prod ν := by
  let F := ∫ x, f x ∂μ
  let G := ∫ y, g y ∂ν
  have hF : 0 ≤ F := integral_nonneg hf₀
  have hG : 0 ≤ G := integral_nonneg hg₀
  have hL := sqrt_mean_div_le_mean_sqrt hf (Eventually.of_forall hf₀) hD hfB
  have hR := sqrt_mean_div_le_mean_sqrt hg (Eventually.of_forall hg₀) hD hgB
  have hEq : Real.sqrt (F * G) / D = Real.sqrt (F / D) * Real.sqrt (G / D) := by
    rw [← Real.sqrt_mul (div_nonneg hF hD.le), div_mul_div_comm,
      Real.sqrt_div (mul_nonneg hF hG), ← pow_two, Real.sqrt_sq hD.le]
  calc
    _ = Real.sqrt (F / D) * Real.sqrt (G / D) := hEq
    _ ≤ (∫ x, Real.sqrt (f x) ∂μ) * (∫ y, Real.sqrt (g y) ∂ν) :=
      mul_le_mul hL hR (Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
    _ = _ := by
      rw [← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards with p
      exact (Real.sqrt_mul (hf₀ p.1) _).symm

/-- An integrated square-root lower bound on an open kernel bounds
its endpoint average by the affinity of the two averaged closed densities. -/
theorem affinity_div_le_averaged_openKernel {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (common : Measure Ω) [SFinite common] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω → X → ℝ) (g : Ω → Y → ℝ) (K : X × Y → ℝ) {D : ℝ} (hD : 0 < D)
    (hf : ∀ ω, Integrable (f ω) μ) (hg : ∀ ω, Integrable (g ω) ν)
    (hf₀ : ∀ ω x, 0 ≤ f ω x) (hg₀ : ∀ ω y, 0 ≤ g ω y)
    (hfB : ∀ ω, ∀ᵐ x ∂μ, f ω x ≤ D * (∫ y, f ω y ∂μ))
    (hgB : ∀ ω, ∀ᵐ y ∂ν, g ω y ≤ D * (∫ x, g ω x ∂ν))
    (hProduct : Integrable (fun p : Ω × (X × Y) ↦ Real.sqrt (f p.1 p.2.1 * g p.1 p.2.2))
      (common.prod (μ.prod ν)))
    (hAffinity : Integrable (fun ω ↦ Real.sqrt ((∫ x, f ω x ∂μ) * (∫ y, g ω y ∂ν))) common)
    (hK : Integrable K (μ.prod ν))
    (hLower : ∀ᵐ p ∂μ.prod ν, (∫ ω, Real.sqrt (f ω p.1 * g ω p.2) ∂common) ≤ K p) :
    densityAffinity common (fun ω ↦ ∫ x, f ω x ∂μ) (fun ω ↦ ∫ y, g ω y ∂ν) / D ≤
      ∫ p, K p ∂μ.prod ν := by
  let H (p : Ω × (X × Y)) := Real.sqrt (f p.1 p.2.1 * g p.1 p.2.2)
  calc
    _ = ∫ ω, Real.sqrt ((∫ x, f ω x ∂μ) * (∫ y, g ω y ∂ν)) / D ∂common := by
      rw [densityAffinity, integral_div]
    _ ≤ ∫ ω, ∫ p, H (ω, p) ∂μ.prod ν ∂common := by
      apply integral_mono (hAffinity.div_const _) hProduct.integral_prod_left
      intro ω
      exact mean_sqrt_mul_ge_affinity_term (hf ω) (hg ω) (hf₀ ω) (hg₀ ω) hD (hfB ω) (hgB ω)
    _ = ∫ p, ∫ ω, H (ω, p) ∂common ∂μ.prod ν := (integral_prod H hProduct).symm.trans (integral_prod_symm H hProduct)
    _ ≤ _ := integral_mono_ae hProduct.integral_prod_right hK hLower

end
end BoseEinstein
