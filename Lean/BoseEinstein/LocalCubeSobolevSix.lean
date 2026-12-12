import BoseEinstein.LocalCubeSobolevFirst
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The L⁶ Sobolev estimate on a cube
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Cauchy–Schwarz for the integral of a product of nonnegative square-integrable functions. -/
theorem integral_mul_le_sqrt_mul_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₂ : Integrable (fun x ↦ f x ^ 2) μ) (hg₂ : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h₂ : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hfLp : MemLp f (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hf).2 hf₂
  have hgLp : MemLp g (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hg).2 hg₂
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg h₂ (Eventually.of_forall hf₀) (Eventually.of_forall hg₀)
    hfLp hgLp
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

private theorem norm_fderiv_norm_four_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {w : (Fin 3 → ℝ) → F} (hw : ContDiff ℝ 1 w) (x : Fin 3 → ℝ) :
    ‖fderiv ℝ (fun y ↦ (‖w y‖ ^ 2) ^ 2) x‖ ≤ 4 * ‖w x‖ ^ 3 * ‖fderiv ℝ w x‖ := by
  have h := ((hw.differentiable one_ne_zero x).hasFDerivAt.norm_sq).pow 2
  have hF : fderiv ℝ (fun y ↦ (‖w y‖ ^ 2) ^ 2) x =
      (2 * ‖w x‖ ^ 2) • ((2 : ℝ) • (innerSL ℝ (w x)).comp (fderiv ℝ w x)) := by
    rw [h.fderiv]
    simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    exact congrArg ((2 * ‖w x‖ ^ 2 : ℝ) • ·)
      (by exact (Nat.cast_smul_eq_nsmul ℝ 2 ((innerSL ℝ (w x)).comp (fderiv ℝ w x))).symm)
  rw [hF, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * ‖w x‖ ^ (2 : ℕ)),
    Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ (2 * ‖w x‖ ^ 2) * (2 * (‖innerSL ℝ (w x)‖ * ‖fderiv ℝ w x‖)) := by
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := by rw [innerSL_apply_norm]; ring

private theorem rpow_sixth_le_of_sobolev_bound {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A ≤ (Real.sqrt A * B) ^ (3 / 2 : ℝ)) : A ^ (1 / 6 : ℝ) ≤ B := by
  rcases hA.eq_or_lt with hA | hA
  · rw [← hA, Real.zero_rpow (by norm_num : (1 / 6 : ℝ) ≠ 0)]
    exact hB
  have hSq : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have hTwoThirds : A ^ (2 / 3 : ℝ) ≤ Real.sqrt A * B := by
    have h' := Real.rpow_le_rpow hA.le h (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul (mul_nonneg hSq.le hB), show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
      Real.rpow_one] at h'
  apply (le_of_mul_le_mul_right ?_ hSq)
  rw [show A ^ (1 / 6 : ℝ) * Real.sqrt A = A ^ (2 / 3 : ℝ) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA, show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num],
    mul_comm B]
  exact hTwoThirds

set_option maxHeartbeats 1500000 in
/-- On a three-dimensional cube, the L⁶ norm is bounded by the
L² derivative norm and the inverse side length times the L² norm. -/
theorem integral_cube_sobolev_six {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (o : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) (w : (Fin 3 → ℝ) → F) (hw : ContDiff ℝ 1 w) :
    let Q : Set (Fin 3 → ℝ) := Set.univ.pi (fun i ↦ Icc (o i) (o i + l))
    (∫ x in Q, ‖w x‖ ^ 6) ^ (1 / 6 : ℝ) ≤
      Real.sqrt (∫ x in Q, ‖w x‖ ^ 2) / l + 4 * Real.sqrt (∫ x in Q, ‖fderiv ℝ w x‖ ^ 2) := by
  let Q : Set (Fin 3 → ℝ) := Set.univ.pi (fun i ↦ Icc (o i) (o i + l))
  let μ := (volume : Measure (Fin 3 → ℝ)).restrict Q
  let W (x : Fin 3 → ℝ) := ‖w x‖
  let D (x : Fin 3 → ℝ) := ‖fderiv ℝ w x‖
  let v (x : Fin 3 → ℝ) := (W x ^ 2) ^ 2
  let G (x : Fin 3 → ℝ) := ‖v x‖ / l + ‖fderiv ℝ v x‖
  let A := ∫ x, W x ^ 6 ∂μ
  let B := Real.sqrt (∫ x, W x ^ 2 ∂μ) / l + 4 * Real.sqrt (∫ x, D x ^ 2 ∂μ)
  have hQ : IsCompact Q := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hInt {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.continuousOn.integrableOn_compact hQ
  have hW : Continuous W := hw.continuous.norm
  have hW₀ (x : Fin 3 → ℝ) : 0 ≤ W x := norm_nonneg _
  have hD : Continuous D := (hw.continuous_fderiv (by norm_num)).norm
  have hD₀ (x : Fin 3 → ℝ) : 0 ≤ D x := norm_nonneg _
  have hv : ContDiff ℝ 1 v := (ContDiff.norm_sq ℝ hw).pow 2
  have hG : Continuous G := (hv.continuous.norm.div_const l).add (hv.continuous_fderiv (by norm_num)).norm
  have hG₀ (x : Fin 3 → ℝ) : 0 ≤ G x :=
    add_nonneg (div_nonneg (norm_nonneg _) hl.le) (norm_nonneg _)
  have hNorm (x : Fin 3 → ℝ) : ‖v x‖ = W x ^ 4 := by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ v x)]
    change (W x ^ 2) ^ 2 = W x ^ 4
    ring
  have hDer (x : Fin 3 → ℝ) : ‖fderiv ℝ v x‖ ≤ 4 * W x ^ 3 * D x := norm_fderiv_norm_four_le hw x
  have hA₀ : 0 ≤ A := integral_nonneg (fun _ ↦ by positivity)
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hSob := lintegral_cube_sobolev_one o hl v hv
  change (∫⁻ x, ENNReal.ofReal ‖v x‖ ^ (3 / 2 : ℝ) ∂μ) ≤
    (∫⁻ x, ENNReal.ofReal (G x) ∂μ) ^ (3 / 2 : ℝ) at hSob
  have hSix (x : Fin 3 → ℝ) : (ENNReal.ofReal ‖v x‖) ^ (3 / 2 : ℝ) = ENNReal.ofReal (W x ^ 6) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (x := ‖v x‖) (p := 3 / 2) (norm_nonneg _) (by norm_num), hNorm]
    congr 1
    calc
      _ = W x ^ ((4 : ℝ) * (3 / 2)) := by
        rw [Real.rpow_mul (hW₀ x), show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      _ = _ := by rw [show (4 : ℝ) * (3 / 2) = (6 : ℕ) by norm_num, Real.rpow_natCast]
  simp_rw [hSix] at hSob
  have hInt₆ : Integrable (fun x ↦ W x ^ 6) μ := hInt (hW.pow 6)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt₆ (Eventually.of_forall (fun _ ↦ by positivity)),
    ← ofReal_integral_eq_lintegral_ofReal (hInt hG) (Eventually.of_forall hG₀),
    ENNReal.ofReal_rpow_of_nonneg (x := ∫ x, G x ∂μ) (p := 3 / 2) (integral_nonneg hG₀) (by norm_num)] at hSob
  have hSobReal : A ≤ (∫ x, G x ∂μ) ^ (3 / 2 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (integral_nonneg hG₀) _)).1 hSob
  have hCauchy (f : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) :
      (∫ x, W x ^ 3 * f x ∂μ) ≤ Real.sqrt A * Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
    have hCube₂ : Integrable (fun x ↦ (W x ^ 3) ^ 2) μ := hInt ((hW.pow 3).pow 2)
    have hEq₆ (x : Fin 3 → ℝ) : (W x ^ 3) ^ 2 = W x ^ 6 := by ring
    simpa only [hEq₆] using integral_mul_le_sqrt_mul_sqrt (fun x ↦ pow_nonneg (hW₀ x) 3) hf₀
      (hW.pow 3).aestronglyMeasurable hf.aestronglyMeasurable hCube₂ (hInt (hf.pow 2))
  have hBound : (∫ x, G x ∂μ) ≤ Real.sqrt A * B := by
    have h₁ : Integrable (fun x ↦ W x ^ 3 * W x / l) μ := (hInt ((hW.pow 3).mul hW)).div_const l
    have h₂ : Integrable (fun x ↦ 4 * (W x ^ 3 * D x)) μ := (hInt ((hW.pow 3).mul hD)).const_mul 4
    have hTerms := integral_mono_ae (hInt hG) (h₁.add h₂)
      (Eventually.of_forall (fun x ↦ show G x ≤ W x ^ 3 * W x / l + 4 * (W x ^ 3 * D x) from by
        dsimp only [G]
        rw [hNorm, show W x ^ 3 * W x = W x ^ 4 by ring]
        simpa only [mul_assoc] using add_le_add le_rfl (hDer x)))
    change (∫ x, G x ∂μ) ≤ ∫ x, W x ^ 3 * W x / l + 4 * (W x ^ 3 * D x) ∂μ at hTerms
    rw [integral_add h₁ h₂, integral_div, integral_const_mul] at hTerms
    refine hTerms.trans ?_
    calc
      _ ≤ (Real.sqrt A * Real.sqrt (∫ x, W x ^ 2 ∂μ)) / l +
          4 * (Real.sqrt A * Real.sqrt (∫ x, D x ^ 2 ∂μ)) :=
        add_le_add (div_le_div_of_nonneg_right (hCauchy W hW hW₀) hl.le)
          (mul_le_mul_of_nonneg_left (hCauchy D hD hD₀) (by norm_num))
      _ = _ := by dsimp only [B]; ring
  exact rpow_sixth_le_of_sobolev_bound hA₀ hB₀
    (hSobReal.trans (Real.rpow_le_rpow (integral_nonneg hG₀) hBound (by norm_num)))

end
end BoseEinstein
