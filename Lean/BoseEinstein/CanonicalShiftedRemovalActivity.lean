import BoseEinstein.CanonicalRemovedSectorPartition

/-! # Physical activities on all removed canonical sectors -/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

/-- The bath ratio with the chemical-potential shift at the full period. -/
def canonicalShiftedRemovalActivity (b : Box) (v : Interaction) (T : Temperature)
    (μ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-T.val⁻¹ * μ * k) *
    (interactionPartitionFunction (b.withParticles (b.particles - k)) v T /
      interactionPartitionFunction b v T)

theorem canonicalShiftedRemovalActivity_zero (b : Box) (v : Interaction) (T : Temperature)
    (μ : ℝ) (hZ : 0 < interactionPartitionFunction b v T) :
    canonicalShiftedRemovalActivity b v T μ 0 = 1 := by
  have hSelf : b.withParticles b.particles = b := by cases b; rfl
  simp only [canonicalShiftedRemovalActivity, Nat.cast_zero, mul_zero, Real.exp_zero, Nat.sub_zero,
    hSelf, div_self hZ.ne', one_mul]

/-- Every removed-sector activity required in the positive cut estimate is
positive and at most one throughout the physical ordered limit. -/
theorem eventually_scaledCanonicalShiftedRemovalActivity_mem_Ioc {ι : Type*} {F : Filter ι}
    (v : Interaction) (ρ : ι → ℝ) (T : ι → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ F (𝓝 0)) {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hRatio : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) F (𝓝 θ)) :
    ∀ᶠ i in F, ∀ᶠ box in thermodynamic (ρ i),
      let B := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      ∀ k ≤ B.particles, 0 < interactionPartitionFunction (B.withParticles (B.particles - k)) w τ ∧
        0 < canonicalShiftedRemovalActivity B w τ μ k ∧ canonicalShiftedRemovalActivity B w τ μ k ≤ 1 := by
  filter_upwards [eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ hθ₁ hRatio] with i hi
  filter_upwards [hi] with box hbox
  intro B w τ μ k hk
  obtain ⟨hA, hB, hRatio⟩ := hbox k hk
  have hβ : 0 < τ.val⁻¹ := inv_pos.2 τ.property
  have h := hRatio τ.val⁻¹ hβ.le
  rw [div_self hβ.ne', Real.rpow_one] at h
  refine ⟨hA, mul_pos (Real.exp_pos _) (div_pos hA hB), ?_⟩
  unfold canonicalShiftedRemovalActivity
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add, show -τ.val⁻¹ * μ * k + τ.val⁻¹ * (μ * k) = 0 by ring, Real.exp_zero]

end
end BoseEinstein
