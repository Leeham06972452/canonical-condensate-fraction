import BoseEinstein.DeletionTransportMeasuredStratumComparison

/-! # Smallness of the measured stratum transport error -/

namespace BoseEinstein

open Filter
open scoped ENNReal Topology

noncomputable section

/-- The explicit stratum error vanishes with the exclusion losses and
the non-distinguished label atom bound. The same limits give the four
smallness premises of the finite-volume transport comparison. -/
theorem canonicalSubperiodStratumError_tendsto_zero {ι : Type*} {l : Filter ι}
    {base : ℕ} (hb : 0 < base) (M G q v : ι → ℝ) (d dExt : ι → ℕ) {G₀ : ℝ}
    (hG : Tendsto G l (𝓝 G₀)) (hq : Tendsto q l (𝓝 0))
    (hOuter : Tendsto (fun a ↦ M a * ((dExt a : ℝ) * v a)) l (𝓝 0))
    (hInner : Tendsto (fun a ↦ M a * ((d a : ℝ) * v a)) l (𝓝 0))
    (hOne : Tendsto (fun a ↦ M a * v a) l (𝓝 0)) :
    let D (a : ι) := 1 - M a * ((dExt a : ℝ) * v a)
    let κ (a : ι) := 14 * (4 * M a * v a) + q a * (G a / D a - 1)
    let c := 379 * (base : ℝ) * 61 ^ 3
    let C (a : ι) := Real.exp ((54 * (10233 * (base : ℝ)) /
      (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1) * (κ a * c)) - 1
    let err (a : ι) := ENNReal.ofReal (Real.sqrt (C a)) +
      ENNReal.ofReal (6 * M a * (d a : ℝ) * v a) + ENNReal.ofReal (Real.sqrt (C a))
    Tendsto err l (𝓝 0) ∧
      ∀ᶠ a in l, M a * ((dExt a : ℝ) * v a) ≤ 1 / 2 ∧ M a * (((2 * d a : ℕ) : ℝ) * v a) ≤ 1 / 4 ∧
        M a * v a ≤ 1 / 8 ∧ κ a * c ≤ (319 * (10233 * (base : ℝ)))⁻¹ := by
  intro D κ c C err
  have hD : Tendsto D l (𝓝 1) := by simpa only [D, sub_zero] using tendsto_const_nhds.sub hOuter
  have hRatio : Tendsto (fun a ↦ G a / D a - 1) l (𝓝 (G₀ - 1)) := by
    simpa only [div_one, Pi.div_apply] using (hG.div hD one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hFirst : Tendsto (fun a ↦ 4 * M a * v a) l (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using hOne.const_mul (4 : ℝ)
  have hκ : Tendsto κ l (𝓝 0) := by
    simpa only [κ, mul_zero, zero_mul, add_zero] using (hFirst.const_mul (14 : ℝ)).add (hq.mul hRatio)
  have hκc : Tendsto (fun a ↦ κ a * c) l (𝓝 0) := by simpa only [zero_mul] using hκ.mul_const c
  have hInner₂ : Tendsto (fun a ↦ M a * (((2 * d a : ℕ) : ℝ) * v a)) l (𝓝 0) := by
    push_cast
    have hEq : (fun a ↦ M a * (2 * (d a : ℝ) * v a)) = fun a ↦ 2 * (M a * ((d a : ℝ) * v a)) := by
      funext a
      ring
    rw [hEq]
    simpa only [mul_zero] using hInner.const_mul (2 : ℝ)
  have hC : Tendsto C l (𝓝 0) := by
    simpa only [C, Function.comp_apply, mul_zero, Real.exp_zero, sub_self] using
      (Real.continuous_exp.continuousAt.tendsto.comp
        (hκc.const_mul (54 * (10233 * (base : ℝ)) / (1 - Real.exp 1 * (12279600 / (base : ℝ))) + 1))).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
  have hB : Tendsto (fun a ↦ ENNReal.ofReal (Real.sqrt (C a))) l (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ Real.sqrt ∘ C) l (𝓝 0)
    simpa only [Real.sqrt_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp hC))
  have hPenalty : Tendsto (fun a ↦ ENNReal.ofReal (6 * M a * (d a : ℝ) * v a)) l (𝓝 0) := by
    simp only [mul_assoc]
    change Tendsto (ENNReal.ofReal ∘ fun a ↦ 6 * (M a * ((d a : ℝ) * v a))) l (𝓝 0)
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hInner.const_mul (6 : ℝ)))
  refine ⟨by simpa only [err, add_zero] using (hB.add hPenalty).add hB, ?_⟩
  filter_upwards [(tendsto_order.1 hOuter).2 _ (by norm_num : (0 : ℝ) < 1 / 2),
    (tendsto_order.1 hInner₂).2 _ (by norm_num : (0 : ℝ) < 1 / 4),
    (tendsto_order.1 hOne).2 _ (by norm_num : (0 : ℝ) < 1 / 8),
    (tendsto_order.1 hκc).2 _ (by positivity : (0 : ℝ) < (319 * (10233 * (base : ℝ)))⁻¹)]
    with a h₁ h₂ h₃ h₄
  exact ⟨h₁.le, h₂.le, h₃.le, h₄.le⟩

end
end BoseEinstein
