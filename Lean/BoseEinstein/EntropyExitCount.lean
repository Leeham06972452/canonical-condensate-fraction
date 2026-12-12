import BoseEinstein.EntropyTail
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Expected exit count from entropy and a geometric tail

A geometric tail for the reference exit count bounds its exponential
moment. Truncating the count in the entropy inequality transfers a
first-moment bound to the actual law.
-/

namespace BoseEinstein

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal

noncomputable section

private theorem lintegral_exp_natCount_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {J : Ω → ℕ} (hJ : Measurable J) {A q θ : ℝ}
    (hq : 0 ≤ q) (hr : Real.exp θ * q < 1)
    (htail : ∀ m : ℕ, ν {x | m ≤ J x} ≤ ENNReal.ofReal (Real.exp A * q ^ m)) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (θ * J x)) ∂ν) ≤
      ENNReal.ofReal (Real.exp A * (1 - Real.exp θ * q)⁻¹) := by
  let r := Real.exp θ * q
  let f (m : ℕ) := ENNReal.ofReal (Real.exp (θ * m))
  have hf : Measurable f := measurable_of_countable f
  have hs := hasSum_geometric_of_lt_one (mul_nonneg (Real.exp_nonneg _) hq) hr
  calc
    _ = ∫⁻ m, f m ∂ν.map J := (lintegral_map hf hJ).symm
    _ = ∑' m, f m * ν.map J {m} := lintegral_countable' f
    _ ≤ ∑' m, f m * ENNReal.ofReal (Real.exp A * q ^ m) := by
      apply ENNReal.tsum_le_tsum
      intro m
      apply mul_le_mul_of_nonneg_left _ zero_le
      rw [Measure.map_apply hJ (measurableSet_singleton m)]
      have hm : J ⁻¹' {m} ⊆ {x | m ≤ J x} := fun x hx ↦ (mem_singleton_iff.mp hx).ge
      exact (measure_mono hm).trans (htail m)
    _ = ∑' m : ℕ, ENNReal.ofReal (Real.exp A * r ^ m) := by
      apply tsum_congr
      intro m
      change ENNReal.ofReal (Real.exp (θ * m)) * ENNReal.ofReal (Real.exp A * q ^ m) = _
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm θ (m : ℝ), Real.exp_nat_mul]
      congr 1
      rw [show r ^ m = Real.exp θ ^ m * q ^ m from mul_pow ..]
      ring
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ mul_nonneg (Real.exp_nonneg _) (pow_nonneg (mul_nonneg (Real.exp_nonneg _) hq) m))
        (hs.summable.mul_left (Real.exp A)), tsum_mul_left, hs.tsum_eq]

/-- Entropy transfers an exponential tail for a nonnegative integer count
into a bound on its mean, without assuming the count is integrable in advance. -/
theorem lintegral_natCount_le_of_geometric_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {J : Ω → ℕ} (hJ : Measurable J) {A q θ : ℝ}
    (hq : 0 ≤ q) (hθ : 0 < θ) (hr : Real.exp θ * q < 1)
    (htail : ∀ m : ℕ, ν {x | m ≤ J x} ≤ ENNReal.ofReal (Real.exp A * q ^ m))
    (hKL : klDiv μ ν ≠ ∞) :
    (∫⁻ x, ENNReal.ofReal (J x : ℝ) ∂μ) ≤
      ENNReal.ofReal (((klDiv μ ν).toReal + A - Real.log (1 - Real.exp θ * q)) / θ) := by
  let r := Real.exp θ * q
  let Z := Real.exp A * (1 - r)⁻¹
  let C := ((klDiv μ ν).toReal + A - Real.log (1 - r)) / θ
  have hZ : 0 < Z := mul_pos (Real.exp_pos _) (inv_pos.mpr (sub_pos.mpr hr))
  have hExp := lintegral_exp_natCount_le ν hJ hq hr htail
  have hLog : Real.log Z = A - Real.log (1 - r) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr (sub_pos.mpr hr)).ne',
      Real.log_exp, Real.log_inv, ← sub_eq_add_neg]
  let g (m : ℕ) (x : Ω) : ℝ := (min (J x) m : ℕ)
  have hg (m : ℕ) : Measurable (g m) :=
    (measurable_of_countable (fun j : ℕ ↦ ((min j m : ℕ) : ℝ))).comp hJ
  have hg0 (m : ℕ) (x : Ω) : 0 ≤ g m x := Nat.cast_nonneg _
  have hgM (m : ℕ) (x : Ω) : g m x ≤ m := Nat.cast_le.mpr (min_le_right (J x) m)
  have htrunc (m : ℕ) : (∫ x, g m x ∂μ) ≤ C := by
    let f (x : Ω) := θ * g m x
    have hgI : Integrable (g m) μ :=
      (integrable_const (m : ℝ)).mono' (hg m).aestronglyMeasurable
        (Eventually.of_forall (fun x ↦ by rw [Real.norm_of_nonneg (hg0 m x)]; exact hgM m x))
    have hf : Integrable f μ := hgI.const_mul θ
    have hfExp : Integrable (fun x ↦ Real.exp (f x)) ν :=
      (integrable_const (Real.exp (θ * m))).mono' ((hg m).const_mul θ).exp.aestronglyMeasurable
        (Eventually.of_forall (fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hgM m x) hθ.le)))
    have hb : (∫ x, Real.exp (f x) ∂ν) ≤ Z := by
      apply (ENNReal.ofReal_le_ofReal_iff hZ.le).mp
      rw [ofReal_integral_eq_lintegral_ofReal hfExp (Eventually.of_forall (fun _ ↦ Real.exp_nonneg _))]
      refine le_trans (lintegral_mono (fun x ↦ ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ.le)))) hExp
      exact Nat.cast_le.mpr (min_le_left (J x) m)
    have hL := Real.log_le_log (integral_exp_pos hfExp) hb
    have hE := integral_le_klDiv_add_logExp μ ν hf hfExp hKL
    change (∫ x, θ * g m x ∂μ) ≤ _ at hE
    rw [integral_const_mul] at hE
    apply (le_div_iff₀ hθ).mpr
    have hh := hE.trans (add_le_add_right hL ((klDiv μ ν).toReal))
    rw [hLog] at hh
    rw [mul_comm]
    linarith only [hh]
  have hcap (x : Ω) : (⨆ m, ENNReal.ofReal (g m x)) = ENNReal.ofReal (J x : ℝ) := by
    apply le_antisymm
    · exact iSup_le (fun m ↦ ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr (min_le_left (J x) m)))
    · exact le_iSup_of_le (J x) (by simp [g])
  calc
    _ = ∫⁻ x, ⨆ m, ENNReal.ofReal (g m x) ∂μ := lintegral_congr (fun x ↦ (hcap x).symm)
    _ = ⨆ m, ∫⁻ x, ENNReal.ofReal (g m x) ∂μ := by
      apply lintegral_iSup (fun m ↦ (hg m).ennreal_ofReal)
      intro m n hmn x
      apply ENNReal.ofReal_le_ofReal
      exact Nat.cast_le.mpr (min_le_min_left (J x) hmn)
    _ ≤ ENNReal.ofReal C := by
      apply iSup_le
      intro m
      have hI : Integrable (g m) μ :=
        (integrable_const (m : ℝ)).mono' (hg m).aestronglyMeasurable
          (Eventually.of_forall (fun x ↦ by rw [Real.norm_of_nonneg (hg0 m x)]; exact hgM m x))
      rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (hg0 m))]
      exact ENNReal.ofReal_le_ofReal (htrunc m)

end
end BoseEinstein
