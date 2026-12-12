import BoseEinstein.IdealAnnulusCollisionCutoff
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Applying the close-pair cutoff to a smooth cell wave

The product converges to the original wave in both the squared position
norm and the squared directional derivative norm on a fixed cube.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem abs_le_on_closedBall {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (S : ℝ) {f : E → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall (0 : E) S, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) S).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦
    (by simpa only [Real.norm_eq_abs] using hC x hx : |f x| ≤ C).trans (le_max_left _ _)⟩

/-- Multiplying a continuous cell wave by the collision cutoff changes
its squared norm by an error of order the cubed radius. -/
theorem separationCutoff_mul_integral_sq_error_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℝ) {F : (ι → Fin 3 → ℝ) → ℝ} (hF : Continuous F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r > (0 : ℝ),
      (∫ x in Metric.closedBall (0 : ι → Fin 3 → ℝ) S, (separationCutoff r x * F x - F x) ^ 2) ≤ C * r ^ 3 := by
  let K := Metric.closedBall (0 : ι → Fin 3 → ℝ) S
  let μ := (volume : Measure (ι → Fin 3 → ℝ)).restrict K
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨A, hA, hA'⟩ := abs_le_on_closedBall S hF
  obtain ⟨B, hB, hB'⟩ := separationCutoff_lintegral_sub_one_sq_le (ι := ι) S
  refine ⟨A ^ 2 * B, mul_nonneg (sq_nonneg _) hB, fun r hr ↦ ?_⟩
  let E (x : ι → Fin 3 → ℝ) := (separationCutoff r x * F x - F x) ^ 2
  let H (x : ι → Fin 3 → ℝ) := (separationCutoff r x - 1) ^ 2
  have hχ := (separationCutoff_contDiff (ι := ι) r).continuous
  have hE : Continuous E := ((hχ.mul hF).sub hF).pow 2
  have hH : Continuous H := (hχ.sub continuous_const).pow 2
  have hInt : Integrable E μ := hE.continuousOn.integrableOn_compact hK
  have hle : (∫⁻ x, ENNReal.ofReal (E x) ∂μ) ≤ ENNReal.ofReal (A ^ 2 * B * r ^ 3) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (H x) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (ι → Fin 3 → ℝ))) hK.measurableSet] with x hx
        rw [← ENNReal.ofReal_mul (sq_nonneg A)]
        apply ENNReal.ofReal_le_ofReal
        have h := pow_le_pow_left₀ (abs_nonneg _) (hA' x hx) 2
        dsimp only [E, H]
        rw [sq_abs] at h
        calc
          _ = F x ^ 2 * (separationCutoff r x - 1) ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ ≤ ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (B * r ^ 3) := by
        rw [lintegral_const_mul _ (hH.measurable.ennreal_ofReal)]
        gcongr
        exact hB' r hr
      _ = _ := by rw [← ENNReal.ofReal_mul (sq_nonneg A), mul_assoc]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

private theorem separationCutoff_smoothWave_directionalDerivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) {F : (ι → Fin 3 → ℝ) → ℝ} (hF : ContDiff ℝ smoothOrder F) (x e : ι → Fin 3 → ℝ) :
    fderiv ℝ (fun x ↦ separationCutoff r x * F x) x e - fderiv ℝ F x e =
      (separationCutoff r x - 1) * fderiv ℝ F x e + F x * fderiv ℝ (separationCutoff r) x e := by
  have hχ := ((separationCutoff_contDiff (ι := ι) r).differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := x)
  have hf := (hF.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)
  change fderiv ℝ (separationCutoff r * F) x e - fderiv ℝ F x e = _
  rw [(hχ.mul hf).fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- The squared directional derivative error of multiplying by the
collision cutoff vanishes as the exclusion radius shrinks. -/
theorem tendsto_separationCutoff_mul_fderiv_sq_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℝ) {F : (ι → Fin 3 → ℝ) → ℝ} (hF : ContDiff ℝ smoothOrder F) (e : ι → Fin 3 → ℝ) :
    Tendsto (fun r : ℝ ↦ ∫ x in Metric.closedBall (0 : ι → Fin 3 → ℝ) S,
      (fderiv ℝ (fun x ↦ separationCutoff r x * F x) x e - fderiv ℝ F x e) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let K := Metric.closedBall (0 : ι → Fin 3 → ℝ) S
  let μ := (volume : Measure (ι → Fin 3 → ℝ)).restrict K
  have hK : IsCompact K := isCompact_closedBall _ _
  have hDF : Continuous (fun x ↦ fderiv ℝ F x e) := (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨A, hA, hA'⟩ := abs_le_on_closedBall S hDF
  obtain ⟨B, hB, hB'⟩ := abs_le_on_closedBall S hF.continuous
  obtain ⟨C, hC, hC'⟩ := separationCutoff_lintegral_sub_one_sq_le (ι := ι) S
  obtain ⟨D, hD, hD'⟩ := separationCutoff_lintegral_fderiv_sq_le (ι := ι) S
  let U (r : ℝ) := (2 * A ^ 2 * C) * r ^ 3 + (2 * B ^ 2 * ‖e‖ ^ 2 * D) * r
  have hU : Tendsto U (𝓝[>] 0) (𝓝 0) := by
    have hId : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := tendsto_id'.2 nhdsWithin_le_nhds
    simpa only [U, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, add_zero] using
      ((tendsto_const_nhds (x := 2 * A ^ 2 * C)).mul (hId.pow 3)).add
        ((tendsto_const_nhds (x := 2 * B ^ 2 * ‖e‖ ^ 2 * D)).mul hId)
  apply squeeze_zero' (Eventually.of_forall fun r ↦ integral_nonneg fun _ ↦ sq_nonneg _) _ hU
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with r hr
  have hr₀ : 0 < r := hr
  let E (x : ι → Fin 3 → ℝ) := (fderiv ℝ (fun x ↦ separationCutoff r x * F x) x e - fderiv ℝ F x e) ^ 2
  let X (x : ι → Fin 3 → ℝ) := (separationCutoff r x - 1) ^ 2
  let Y (x : ι → Fin 3 → ℝ) := ‖fderiv ℝ (separationCutoff r) x‖ ^ 2
  let a := 2 * A ^ 2
  let b := 2 * B ^ 2 * ‖e‖ ^ 2
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (sq_nonneg _)
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  have hχ := separationCutoff_contDiff (ι := ι) r
  have hX : Measurable X := ((hχ.continuous.sub continuous_const).pow 2).measurable
  have hY : Measurable Y := (((hχ.continuous_fderiv (by simp)).norm).pow 2).measurable
  have hE : Continuous E :=
    (((hχ.mul hF).continuous_fderiv (by simp)).clm_apply continuous_const |>.sub hDF).pow 2
  have hInt : Integrable E μ := hE.continuousOn.integrableOn_compact hK
  have hXY (x : ι → Fin 3 → ℝ) :
      ENNReal.ofReal (a * X x + b * Y x) =
        ENNReal.ofReal a * ENNReal.ofReal (X x) + ENNReal.ofReal b * ENNReal.ofReal (Y x) := by
    rw [ENNReal.ofReal_add (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _)),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  have hle : (∫⁻ x, ENNReal.ofReal (E x) ∂μ) ≤ ENNReal.ofReal (U r) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (a * X x + b * Y x) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (ι → Fin 3 → ℝ))) hK.measurableSet] with x hx
        apply ENNReal.ofReal_le_ofReal
        dsimp only [E]
        rw [separationCutoff_smoothWave_directionalDerivative r hF x e]
        let P := separationCutoff r x - 1
        let Q := fderiv ℝ (separationCutoff r) x e
        have h₁ : (fderiv ℝ F x e) ^ 2 ≤ A ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA' x hx) 2
        have h₂ : (F x) ^ 2 ≤ B ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB' x hx) 2
        have h₃ : Q ^ 2 ≤ Y x * ‖e‖ ^ 2 := by
          simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
            pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ (separationCutoff r) x).le_opNorm e) 2
        change (P * fderiv ℝ F x e + F x * Q) ^ 2 ≤ a * P ^ 2 + b * Y x
        calc
          _ ≤ 2 * (P * fderiv ℝ F x e) ^ 2 + 2 * (F x * Q) ^ 2 := by
            nlinarith only [sq_nonneg (P * fderiv ℝ F x e - F x * Q)]
          _ ≤ _ := by
            rw [mul_pow, mul_pow]
            have hA := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg P))
            have hB := mul_le_mul h₂ h₃ (sq_nonneg Q) (sq_nonneg B)
            dsimp only [a, b]
            nlinarith only [hA, hB]
      _ = ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (X x) ∂μ) +
          ENNReal.ofReal b * (∫⁻ x, ENNReal.ofReal (Y x) ∂μ) := by
        simp_rw [hXY]
        let FX (x : ι → Fin 3 → ℝ) := ENNReal.ofReal a * ENNReal.ofReal (X x)
        let FY (x : ι → Fin 3 → ℝ) := ENNReal.ofReal b * ENNReal.ofReal (Y x)
        change (∫⁻ x, FX x + FY x ∂μ) = _
        have hMX : Measurable FX := measurable_const.mul hX.ennreal_ofReal
        rw [lintegral_add_left hMX FY]
        dsimp only [FX, FY]
        rw [
          lintegral_const_mul _ hX.ennreal_ofReal, lintegral_const_mul _ hY.ennreal_ofReal]
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal (C * r ^ 3) + ENNReal.ofReal b * ENNReal.ofReal (D * r) := by
        gcongr
        · exact hC' r hr
        · exact hD' r hr
      _ = _ := by
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add
          (mul_nonneg ha (mul_nonneg hC (pow_nonneg hr.le _))) (mul_nonneg hb (mul_nonneg hD hr.le))]
        congr 1
        dsimp only [U, a, b]
        ring
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ U r by dsimp only [U]; positivity)).1 hle

end
end BoseEinstein
