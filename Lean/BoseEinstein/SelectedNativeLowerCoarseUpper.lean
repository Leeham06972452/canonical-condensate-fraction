import BoseEinstein.WarmSelectedNativeLowerCountGap
import BoseEinstein.ExchangeNativeRoundedSupportingInputs

/-! The ordered coarse upper bound at the canonical support slope. -/
namespace BoseEinstein

open Filter Set
open scoped Topology

noncomputable section

/-- A fixed native exchange width supplies a coarse upper constant
uniform in all selected layouts, sectors and field strengths. -/
theorem exists_eventually_subcriticalCanonicalExchangeCoarseUpper
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {D : ℝ} (hD : 0 ≤ D) (hExchange : EventuallyNativeCoarseExchange D v ρ T hρ) :
    ∃ Dcoarse ≥ (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength v (hρ i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      CanonicalExchangeCoarseUpper Dcoarse b w τ K μ := by
  obtain ⟨β₀, hβ₀, hPhysical⟩ := exists_eventually_nativeRoundedSupportingInputs v ρ T hρ hρ₀ hθ hWarm 0
  obtain ⟨f, M, R₀, hMeas, hNonneg, hBound, hSupp, hPos, hProfile⟩ :=
    exists_nativeCoarseExchangeComparisonProfile_of_densityDilation v
  obtain ⟨width, Dcoarse, εu, hWidth, hWidth₁, hDcoarse, hεu, hCount⟩ :=
    exists_canonicalExchangeCoarseUpper_of_auxiliary f hMeas hNonneg hBound hSupp hPos hβ₀ hD
  have hDen : 0 < 4 * max 1 R₀ := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  let safe := min εu (min ((width / 2) ^ 2) (width / (4 * max 1 R₀)))
  have hSafe : 0 < safe := lt_min hεu (lt_min (sq_pos_of_pos (half_pos hWidth)) (div_pos hWidth hDen))
  refine ⟨Dcoarse, hDcoarse, ?_⟩
  have hFree := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀ hθ.1 hθ.2 hWarm
  filter_upwards [hPhysical hSafe, hFree, hExchange hWidth hWidth₁.le] with i hiPhysical hiFree hiExchange
  obtain ⟨hiβ, _, _, _, hiSmall, hiK, _, hScale, _, _, _⟩ := hiPhysical
  filter_upwards [hiFree, hiExchange] with box hbFree hbExchange
  intro b w τ K μ
  have hSuppLine (j : Fin (b.particles + 1)) :
      canonicalFreeEnergy b w τ - μ * ((b.particles : ℝ) - j.val) ≤
        canonicalFreeEnergy (b.withParticles j) w τ := by
    have hj : j.val ≤ b.particles := Nat.le_of_lt_succ j.isLt
    have h := hbFree (b.particles - j.val) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  have hSmall := hiSmall.trans (min_le_right εu _)
  have hRange : w.scatteringLength * R₀ ≤ width / 4 := by
    have h := (le_div_iff₀ hDen).mp (hSmall.trans (min_le_right _ _))
    have h' := mul_le_mul_of_nonneg_left (le_max_right 1 R₀) w.scatteringLength_pos.le
    change w.scatteringLength * (4 * max 1 R₀) ≤ width at h
    linarith only [h, h', show w.scatteringLength * (4 * max 1 R₀) =
      4 * (w.scatteringLength * max 1 R₀) by ring]
  intro m
  exact hCount b w τ (hiSmall.trans (min_le_left _ _)) (hSmall.trans (min_le_left _ _)) hRange
    hiβ hiK hScale
    (hProfile (hρ i)) hSuppLine hbExchange (m := m)

end
end BoseEinstein
