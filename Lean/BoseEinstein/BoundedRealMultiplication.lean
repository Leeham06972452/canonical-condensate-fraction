import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Real multiplication on a configuration Hilbert space

An essentially bounded real function acts by a self-adjoint
multiplication operator on complex L². Products and the pointwise
bounds agree with the multiplication of measurable representatives.
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Multiplication by an essentially bounded real function on complex L². -/
def boundedRealMultiplication (c : X → ℝ)
    (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 (hc.toLp (fun x ↦ (c x : ℂ)))

theorem boundedRealMultiplication_ae (c : X → ℝ) (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ) (f : Lp ℂ 2 μ) :
    boundedRealMultiplication c hc f =ᵐ[μ] (fun x ↦ (c x : ℂ) * f x) := by
  let g := hc.toLp (fun x ↦ (c x : ℂ))
  have h : boundedRealMultiplication c hc f =ᵐ[μ] (fun x ↦ g x * f x) :=
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) g f
  refine h.trans ?_
  filter_upwards [hc.coeFn_toLp] with x hx
  change g x = (c x : ℂ) at hx
  rw [hx]

theorem isSelfAdjoint_boundedRealMultiplication (c : X → ℝ) (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ) :
    IsSelfAdjoint (boundedRealMultiplication c hc) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪boundedRealMultiplication c hc f, g⟫_ℂ = ⟪f, boundedRealMultiplication c hc g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedRealMultiplication_ae c hc f, boundedRealMultiplication_ae c hc g] with x hf hg
  simp only [RCLike.inner_apply, hf, hg, map_mul, Complex.conj_ofReal]
  ring

theorem norm_sq_boundedRealMultiplication_eq_integral (c : X → ℝ) (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ)
    (f : Lp ℂ 2 μ) :
    ‖boundedRealMultiplication c hc f‖ ^ 2 = ∫ x, c x ^ 2 * ‖f x‖ ^ 2 ∂μ := by
  let g := boundedRealMultiplication c hc f
  have hI := L2.integrable_inner (𝕜 := ℂ) g g
  calc
    _ = (⟪g, g⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
    _ = ∫ x, (⟪g x, g x⟫_ℂ).re ∂μ := by
      rw [L2.inner_def]
      exact (integral_re hI).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [boundedRealMultiplication_ae c hc f] with x hx
      change g x = (c x : ℂ) * f x at hx
      have hNorm : (⟪g x, g x⟫_ℂ).re = ‖g x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (g x)
      rw [hNorm, hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_boundedRealMultiplication_le (c : X → ℝ) (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ᵐ x ∂μ, |c x| ≤ M) :
    ‖boundedRealMultiplication c hc‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [boundedRealMultiplication_ae c hc f, hB] with x hx hBound
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hBound (norm_nonneg _)

theorem boundedRealMultiplication_comp_apply_ae (c d : X → ℝ)
    (hc : MemLp (fun x ↦ (c x : ℂ)) ∞ μ) (hd : MemLp (fun x ↦ (d x : ℂ)) ∞ μ) (f : Lp ℂ 2 μ) :
    boundedRealMultiplication c hc (boundedRealMultiplication d hd f) =ᵐ[μ]
      (fun x ↦ ((c x * d x : ℝ) : ℂ) * f x) := by
  filter_upwards [boundedRealMultiplication_ae c hc (boundedRealMultiplication d hd f),
    boundedRealMultiplication_ae d hd f] with x hx hy
  rw [hx, hy, Complex.ofReal_mul, mul_assoc]

end
end BoseEinstein
