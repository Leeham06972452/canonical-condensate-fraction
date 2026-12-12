import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ring and string integrals for segment kernels

The positive integer powers of a nonnegative kernel are formed by composing
successive segment weights. Uniformly small row and column integrals give
geometric decay of the localized bounds. The summed string kernel and the
sum of ring diagonal integrals then have finite geometric majorants.
-/

namespace BoseEinstein.MarkedSegment

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Integration at the cut vertex joining consecutive segments. -/
def kernelComp (μ : Measure X) (A B : X × X → ℝ≥0∞) (p : X × X) : ℝ≥0∞ :=
  ∫⁻ z, A (p.1, z) * B (z, p.2) ∂μ

theorem measurable_kernelComp (μ : Measure X) [SFinite μ]
    {A B : X × X → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B) :
    Measurable (kernelComp μ A B) := by
  unfold kernelComp
  have h₁ : Measurable (fun q : (X × X) × X ↦ A (q.1.1, q.2)) :=
    hA.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h₂ : Measurable (fun q : (X × X) × X ↦ B (q.2, q.1.2)) :=
    hB.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact (h₁.mul h₂).lintegral_prod_right'

/-- `kernelPower μ U j` integrates the interior vertices of a string
of `j + 1` segments, with both endpoints left free. -/
def kernelPower (μ : Measure X) (U : X × X → ℝ≥0∞) :
    ℕ → X × X → ℝ≥0∞
  | 0 => U
  | j + 1 => kernelComp μ U (kernelPower μ U j)

theorem measurable_kernelPower (μ : Measure X) [SFinite μ]
    {U : X × X → ℝ≥0∞} (hU : Measurable U) (j : ℕ) :
    Measurable (kernelPower μ U j) := by
  induction j with
  | zero => exact hU
  | succ j ih => exact measurable_kernelComp μ hU ih

variable (μ : Measure X) [SFinite μ]
variable {U : X × X → ℝ≥0∞} {f : X → ℝ≥0∞} {q : ℝ≥0∞}

/-- The row of a string of `j + 1` segments is controlled by the
localization at its starting point and `j` uniform one-step costs. -/
theorem row_kernelPower_le (hU : Measurable U)
    (hrow : ∀ x, (∫⁻ y, U (x, y) ∂μ) ≤ f x) (hf : ∀ x, f x ≤ q)
    (j : ℕ) (x : X) :
    (∫⁻ y, kernelPower μ U j (x, y) ∂μ) ≤ q ^ j * f x := by
  induction j generalizing x with
  | zero => simpa [kernelPower] using hrow x
  | succ j ih =>
    let V := kernelPower μ U j
    have hV : Measurable V := measurable_kernelPower μ hU j
    have hM : Measurable (fun p : X × X ↦ U (x, p.2) * V (p.2, p.1)) :=
      (hU.comp (measurable_const.prodMk measurable_snd)).mul
        (hV.comp (measurable_snd.prodMk measurable_fst))
    change (∫⁻ y, ∫⁻ z, U (x, z) * V (z, y) ∂μ ∂μ) ≤ q ^ (j + 1) * f x
    calc
      _ = ∫⁻ z, ∫⁻ y, U (x, z) * V (z, y) ∂μ ∂μ :=
        lintegral_lintegral_swap hM.aemeasurable
      _ = ∫⁻ z, U (x, z) * (∫⁻ y, V (z, y) ∂μ) ∂μ := by
        apply lintegral_congr
        intro z
        exact lintegral_const_mul _ (hV.comp (measurable_const.prodMk measurable_id))
      _ ≤ ∫⁻ z, q ^ (j + 1) * U (x, z) ∂μ := by
        apply lintegral_mono
        intro z
        calc
          _ ≤ U (x, z) * (q ^ j * f z) := mul_le_mul' le_rfl (ih z)
          _ ≤ U (x, z) * (q ^ j * q) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (hf z))
          _ = _ := by rw [pow_succ, mul_comm (U (x, z))]
      _ ≤ _ := by
        have hF : Measurable (fun z ↦ U (x, z)) :=
          hU.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ hF]
        exact mul_le_mul' le_rfl (hrow x)

/-- The corresponding column bound localizes the terminal cut point. -/
theorem column_kernelPower_le (hU : Measurable U)
    (hcol : ∀ y, (∫⁻ x, U (x, y) ∂μ) ≤ f y) (hf : ∀ y, f y ≤ q)
    (j : ℕ) (y : X) :
    (∫⁻ x, kernelPower μ U j (x, y) ∂μ) ≤ q ^ j * f y := by
  induction j generalizing y with
  | zero => simpa [kernelPower] using hcol y
  | succ j ih =>
    let V := kernelPower μ U j
    have hV : Measurable V := measurable_kernelPower μ hU j
    have hM : Measurable (fun p : X × X ↦ U p * V (p.2, y)) :=
      hU.mul (hV.comp (measurable_snd.prodMk measurable_const))
    change (∫⁻ x, ∫⁻ z, U (x, z) * V (z, y) ∂μ ∂μ) ≤ q ^ (j + 1) * f y
    calc
      _ = ∫⁻ z, ∫⁻ x, U (x, z) * V (z, y) ∂μ ∂μ :=
        lintegral_lintegral_swap hM.aemeasurable
      _ = ∫⁻ z, V (z, y) * (∫⁻ x, U (x, z) ∂μ) ∂μ := by
        apply lintegral_congr
        intro z
        calc
          _ = ∫⁻ x, V (z, y) * U (x, z) ∂μ := lintegral_congr fun _ ↦ mul_comm _ _
          _ = _ := lintegral_const_mul _ (hU.comp (measurable_id.prodMk measurable_const))
      _ ≤ ∫⁻ z, q * V (z, y) ∂μ := lintegral_mono fun z ↦ by
        exact (mul_le_mul' le_rfl ((hcol z).trans (hf z))).trans_eq (mul_comm _ _)
      _ ≤ _ := by
        have hF : Measurable (fun z ↦ V (z, y)) :=
          hV.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_const_mul _ hF]
        calc
          _ ≤ q * (q ^ j * f y) := mul_le_mul' le_rfl (ih y)
          _ = _ := by rw [pow_succ', mul_assoc]

/-- Sum over all nonempty strings at fixed endpoints. -/
def stringKernel (μ : Measure X) (U : X × X → ℝ≥0∞) (p : X × X) : ℝ≥0∞ :=
  ∑' j, kernelPower μ U j p

/-- The summed string row has the original localization times the geometric
sum. Taking `q ≤ 1/2` yields the factor two used for the time-cut estimate. -/
theorem row_stringKernel_le (hU : Measurable U)
    (hrow : ∀ x, (∫⁻ y, U (x, y) ∂μ) ≤ f x) (hf : ∀ x, f x ≤ q) (x : X) :
    (∫⁻ y, stringKernel μ U (x, y) ∂μ) ≤ (1 - q)⁻¹ * f x := by
  have hm (j : ℕ) : Measurable (fun y ↦ kernelPower μ U j (x, y)) :=
    (measurable_kernelPower μ hU j).comp (measurable_const.prodMk measurable_id)
  unfold stringKernel
  rw [lintegral_tsum (fun j ↦ (hm j).aemeasurable)]
  calc
    _ ≤ ∑' j, q ^ j * f x := ENNReal.tsum_le_tsum fun j ↦ row_kernelPower_le μ hU hrow hf j x
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

/-- The same summed string bound holds at the terminal endpoint. -/
theorem column_stringKernel_le (hU : Measurable U)
    (hcol : ∀ y, (∫⁻ x, U (x, y) ∂μ) ≤ f y) (hf : ∀ y, f y ≤ q) (y : X) :
    (∫⁻ x, stringKernel μ U (x, y) ∂μ) ≤ (1 - q)⁻¹ * f y := by
  have hm (j : ℕ) : Measurable (fun x ↦ kernelPower μ U j (x, y)) :=
    (measurable_kernelPower μ hU j).comp (measurable_id.prodMk measurable_const)
  unfold stringKernel
  rw [lintegral_tsum (fun j ↦ (hm j).aemeasurable)]
  calc
    _ ≤ ∑' j, q ^ j * f y := ENNReal.tsum_le_tsum fun j ↦ column_kernelPower_le μ hU hcol hf j y
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

/-- On a ring of `j + 2` segments, bound one edge pointwise and integrate
the resulting string. The remaining integral retains one localized factor. -/
theorem diagonal_kernelPower_succ_le {M : ℝ≥0∞} (hU : Measurable U)
    (hmax : ∀ p, U p ≤ M) (hcol : ∀ y, (∫⁻ x, U (x, y) ∂μ) ≤ f y)
    (hf : ∀ y, f y ≤ q) (hfm : Measurable f) (j : ℕ) :
    (∫⁻ x, kernelPower μ U (j + 1) (x, x) ∂μ) ≤
      M * q ^ j * ∫⁻ x, f x ∂μ := by
  let V := kernelPower μ U j
  have hV : Measurable V := measurable_kernelPower μ hU j
  change (∫⁻ x, ∫⁻ z, U (x, z) * V (z, x) ∂μ ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ x, ∫⁻ z, M * V (z, x) ∂μ ∂μ :=
      lintegral_mono fun x ↦ lintegral_mono fun z ↦ mul_le_mul' (hmax (x, z)) le_rfl
    _ = ∫⁻ x, M * (∫⁻ z, V (z, x) ∂μ) ∂μ := by
      apply lintegral_congr
      intro x
      exact lintegral_const_mul _ (hV.comp (measurable_id.prodMk measurable_const))
    _ ≤ ∫⁻ x, (M * q ^ j) * f x ∂μ := by
      apply lintegral_mono
      intro x
      change M * (∫⁻ z, V (z, x) ∂μ) ≤ (M * q ^ j) * f x
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (column_kernelPower_le μ hU hcol hf j x)
    _ = _ := lintegral_const_mul _ hfm

/-- Upper bound for the coefficient in the ring exponential. The denominator
`j + 1` accounts for the choice of a root on a ring of that length. The
one-edge ring is estimated separately by the given kernel's diagonal mass. -/
theorem tsum_ringActivity_le {M : ℝ≥0∞} (hU : Measurable U)
    (hmax : ∀ p, U p ≤ M) (hcol : ∀ y, (∫⁻ x, U (x, y) ∂μ) ≤ f y)
    (hf : ∀ y, f y ≤ q) (hfm : Measurable f) :
    (∑' j : ℕ, (∫⁻ x, kernelPower μ U j (x, x) ∂μ) / ((j + 1 : ℕ) : ℝ≥0∞)) ≤
      (∫⁻ x, U (x, x) ∂μ) + M * (1 - q)⁻¹ * (∫⁻ x, f x ∂μ) := by
  let D (j : ℕ) := ∫⁻ x, kernelPower μ U j (x, x) ∂μ
  change (∑' j : ℕ, D j / ((j + 1 : ℕ) : ℝ≥0∞)) ≤ _
  calc
    _ ≤ ∑' j : ℕ, D j := ENNReal.tsum_le_tsum fun j ↦ by
      rw [div_eq_mul_inv]
      exact (mul_le_mul' le_rfl (by simp)).trans_eq (mul_one _)
    _ = D 0 + ∑' j : ℕ, D (j + 1) := by
      exact tsum_eq_zero_add' ENNReal.summable
    _ ≤ D 0 + ∑' j : ℕ, (M * q ^ j) * (∫⁻ x, f x ∂μ) :=
      add_le_add le_rfl (ENNReal.tsum_le_tsum fun j ↦
        diagonal_kernelPower_succ_le μ hU hmax hcol hf hfm j)
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; rfl

end
end BoseEinstein.MarkedSegment
