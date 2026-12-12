import BoseEinstein.CuttingFormEmbedding

/-!
# Density operators of square-summable trial waves

A weighted wave family defines a bounded synthesis operator. Composing
with its adjoint in the two orders gives the density operator on waves and
the Gram operator on coefficients.
-/

namespace BoseEinstein

open scoped ENNReal InnerProductSpace

noncomputable section

variable {ι U H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace U] [CompleteSpace H] in
theorem scatteringTrial_summable_map_normSq (u : ι → U)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) (T : U →L[ℂ] H) :
    Summable (fun i ↦ ‖T (u i)‖ ^ 2) := by
  refine (hu.mul_left (‖T‖ ^ 2)).of_nonneg_of_le (fun i ↦ sq_nonneg _) (fun i ↦ ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

private theorem scatteringTrial_hasSum_lp_norm_sq (x : lp (fun _ : ι ↦ ℂ) 2) :
    HasSum (fun i ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private def scatteringTrialAnalysis (u : ι → U) (hu : Summable fun i ↦ ‖u i‖ ^ 2) :
    U →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 := by
  let hBound (x : U) (i : ι) : ‖⟪u i, x⟫_ℂ‖ ^ 2 ≤ ‖u i‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (u i) x) 2
  have hMem (x : U) : Memℓp (fun i ↦ ⟪u i, x⟫_ℂ) 2 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (hu.mul_right (‖x‖ ^ 2)).of_nonneg_of_le (fun i ↦ sq_nonneg _) (hBound x)
  let L : U →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun i ↦ ⟪u i, x⟫_ℂ, hMem x⟩
      map_add' := fun x y ↦ lp.ext (funext fun i ↦ inner_add_right (u i) x y)
      map_smul' := fun c x ↦ lp.ext (funext fun i ↦ inner_smul_right (u i) x c) }
  refine L.mkContinuous (Real.sqrt (∑' i, ‖u i‖ ^ 2)) (fun x ↦ ?_)
  have h := (scatteringTrial_hasSum_lp_norm_sq (L x)).summable.tsum_le_tsum
    (hBound x) (hu.mul_right (‖x‖ ^ 2))
  change (∑' i, ‖L x i‖ ^ 2) ≤ _ at h
  rw [(scatteringTrial_hasSum_lp_norm_sq (L x)).tsum_eq, tsum_mul_right] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun i ↦ sq_nonneg _)]
  exact h

/-- Synthesis of a weighted square-summable family. The weights are
already included in the vectors, so its columns are precisely `u i`. -/
def scatteringTrialSynthesis (u : ι → U) (hu : Summable fun i ↦ ‖u i‖ ^ 2) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] U :=
  (scatteringTrialAnalysis u hu).adjoint

@[simp] theorem scatteringTrialSynthesis_adjoint_apply (u : ι → U)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) (x : U) (i : ι) :
    (scatteringTrialSynthesis u hu).adjoint x i = ⟪u i, x⟫_ℂ := by
  rw [scatteringTrialSynthesis, ContinuousLinearMap.adjoint_adjoint]
  rfl

@[simp] theorem scatteringTrialSynthesis_single [DecidableEq ι] (u : ι → U)
    (hu : Summable fun i ↦ ‖u i‖ ^ 2) (i : ι) :
    scatteringTrialSynthesis u hu (lp.single 2 i 1) = u i := by
  apply ext_inner_right ℂ
  intro x
  rw [← (scatteringTrialSynthesis u hu).adjoint_inner_right, lp.inner_single_left,
    scatteringTrialSynthesis_adjoint_apply]
  simp [RCLike.inner_apply]

/-- The wave-space density before dividing by the trace. -/
def scatteringTrialDensity (A : U →L[ℂ] H) : H →L[ℂ] H := A.comp A.adjoint

/-- The coefficient-space Gram operator has the two factors in reverse order. -/
def scatteringTrialGram (A : U →L[ℂ] H) : U →L[ℂ] U := A.adjoint.comp A

theorem scatteringTrialDensity_positive (A : U →L[ℂ] H) :
    (scatteringTrialDensity A).IsPositive := by
  simpa only [scatteringTrialDensity, ContinuousLinearMap.adjoint_adjoint] using
    A.adjoint.isPositive_adjoint_comp_self

theorem scatteringTrialGram_positive (A : U →L[ℂ] H) :
    (scatteringTrialGram A).IsPositive :=
  A.isPositive_adjoint_comp_self

@[simp] theorem scatteringTrialSynthesis_comp_adjoint_apply (J : U →L[ℂ] H)
    (u : ι → U) (hu : Summable fun i ↦ ‖u i‖ ^ 2) (x : H) (i : ι) :
    (J.comp (scatteringTrialSynthesis u hu)).adjoint x i = ⟪J (u i), x⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    scatteringTrialSynthesis_adjoint_apply, J.adjoint_inner_right]

/-- A bounded multiplier on the weighted wave columns factors out of their
synthesis even when the filtered columns are represented in a form domain. -/
theorem scatteringTrialSynthesis_eq_filter (J : U →L[ℂ] H) (M : H →L[ℂ] H)
    (u : ι → U) (x : ι → H) (hu : Summable fun i ↦ ‖u i‖ ^ 2)
    (hx : Summable fun i ↦ ‖x i‖ ^ 2) (hCol : ∀ i, J (u i) = M (x i)) :
    J.comp (scatteringTrialSynthesis u hu) = M.comp (scatteringTrialSynthesis x hx) := by
  have h : (J.comp (scatteringTrialSynthesis u hu)).adjoint =
      (M.comp (scatteringTrialSynthesis x hx)).adjoint := by
    ext z i
    rw [scatteringTrialSynthesis_comp_adjoint_apply, scatteringTrialSynthesis_comp_adjoint_apply, hCol]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint h

/-- The filtered density equals the reference density sandwiched by the
bounded multiplier and its adjoint. A real multiplier is self-adjoint. -/
theorem scatteringTrialDensity_eq_filter (J : U →L[ℂ] H) (M : H →L[ℂ] H)
    (u : ι → U) (x : ι → H) (hu : Summable fun i ↦ ‖u i‖ ^ 2)
    (hx : Summable fun i ↦ ‖x i‖ ^ 2) (hCol : ∀ i, J (u i) = M (x i)) :
    scatteringTrialDensity (J.comp (scatteringTrialSynthesis u hu)) =
      M.comp ((scatteringTrialDensity (scatteringTrialSynthesis x hx)).comp M.adjoint) := by
  rw [scatteringTrialSynthesis_eq_filter J M u x hu hx hCol]
  ext z : 1
  simp only [scatteringTrialDensity, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]

theorem scatteringTrialGram_inner_le_of_contraction (M : H →L[ℂ] H) (hM : ‖M‖ ≤ 1)
    (C : U →L[ℂ] H) (x : U) :
    (⟪x, scatteringTrialGram (M.comp C) x⟫_ℂ).re ≤
      (⟪x, scatteringTrialGram C x⟫_ℂ).re := by
  simp only [scatteringTrialGram, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  change ((‖M (C x)‖ : ℂ) ^ 2).re ≤ ((‖C x‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]
  exact pow_le_pow_left₀ (norm_nonneg _) ((M.le_opNorm (C x)).trans
    (mul_le_of_le_one_left (norm_nonneg _) hM)) 2

end
end BoseEinstein
