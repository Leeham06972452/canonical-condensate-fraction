import BoseEinstein.ExchangeCoarseOrderedAuxiliary
import BoseEinstein.ExchangeCoarseUpperRoundedOneColor

/-! # Native hard-sphere exchange in the original order of limits -/

namespace BoseEinstein

open Filter Set GoodSiteRouting OAI.HardSphere
open scoped Topology

set_option maxHeartbeats 3700000 in
/-- The physical hard-sphere coarse auxiliary in both subcritical
regimes follows from the uniform local upper kinetic cost. The exact
canonical input excess and output supporting line use the same
rescaled energy units in the one-color exchange. -/
theorem exists_eventually_hardSphereCoarseExchangeAuxiliary_of_uniformKinetic
    (a : SideLength) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1)
    (hTemp : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    (hKinetic : ∀ βstar > (0 : ℝ), ∃ B ≥ (0 : ℝ),
      hardSphereUpperCoarseKineticBound (zetaThreeHalves * βstar ^ (-(3 / 2 : ℝ)) + 52 / βstar) B) :
    ∃ D ≥ (0 : ℝ), ∀ l₀ ∈ Ioc (0 : ℝ) 1, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let b := scaledBox (hρ i) box
      let w := (Interaction.hardSphere a).densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let K := densityDilationHealingLength (.hardSphere a) (hρ i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      CanonicalCoarseExchangeAuxiliary D l₀ b w τ K μ := by
  refine exists_eventually_canonicalCoarseExchangeAuxiliary_of_separated
    (.hardSphere a) ρ T hρ hρ₀ hθ hTemp (sideFactor := 5) (by norm_num) ?_
  intro βstar hβstar
  obtain ⟨B, hB, hCost⟩ := hKinetic βstar hβstar
  obtain ⟨D, hD, hOne⟩ := exists_exchangeCoarseUpperNative_oneColor_of_uniformKinetic hβstar hB (S₀ := 5)
    (by norm_num) hCost
  refine ⟨D, hD, ?_⟩
  intro l₀ _
  refine ⟨1 / 64, by norm_num, ?_⟩
  intro i b w τ u K β slope μ hK hFloor huβ _ huSmall _ huK hSlope hMu hSide hSupport
  let a' : SideLength := ⟨u, w.scatteringLength_pos⟩
  have hw : w = .hardSphere a' := rfl
  let M := coldExchangeAuxiliarySide K (zero_lt_one.trans_le hK)
  have hM : M.val = 24 * K := rfl
  have hc := rescaledKineticCoefficient_pos
  have hβ : 0 < β := div_pos (inv_pos.mpr τ.property) hc
  have hT : (⟨(β * rescaledKineticCoefficient)⁻¹,
      inv_pos.mpr (mul_pos hβ hc)⟩ : Temperature) = τ := by
    apply Subtype.ext
    change ((τ.val⁻¹ / rescaledKineticCoefficient) * rescaledKineticCoefficient)⁻¹ = τ.val
    rw [div_mul_cancel₀ _ hc.ne', inv_inv]
  have hβinv : β⁻¹ = τ.val * rescaledKineticCoefficient := by
    change (τ.val⁻¹ / rescaledKineticCoefficient)⁻¹ = τ.val * rescaledKineticCoefficient
    rw [inv_div, div_inv_eq_mul, mul_comm]
  have hScaledMu : rescaledKineticCoefficient * μ = 108 * u := by
    change rescaledKineticCoefficient * (108 / rescaledKineticCoefficient * u) = 108 * u
    rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']
  unfold CanonicalSeparatedCoarseExchangeAuxiliary
  rw [hw]
  intro H' β' p hp hLo hHi j hj U hn cells hCells hSep
  let _ : NeZero p := ⟨hp.ne'⟩
  let E := U.canonicalExchangeExcess τ μ
  have hRef (k : ℕ) (hk : 0 < interactionPartitionFunction (b.withParticles k) (.hardSphere a') τ) :
      rescaledKineticCoefficient * canonicalFreeEnergy b (.hardSphere a') τ +
        slope * ((k : ℝ) - b.particles) - u ^ 2 * |(k : ℝ) - b.particles| ≤
      rescaledKineticCoefficient * canonicalFreeEnergy (b.withParticles k) (.hardSphere a') τ := by
    have hk' : 0 < interactionPartitionFunction (b.withParticles k) w τ := by rwa [hw]
    simpa only [hw] using hSupport k hk'
  have hjN : (j.val : ℝ) ≤ b.particles := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hE : 0 ≤ E := by
    have hCanon := hRef j.val (U.canonicalFreeEnergy_le τ).1
    have hMu' := mul_le_mul_of_nonneg_right hMu (sub_nonneg.mpr hjN)
    rw [abs_of_nonpos (sub_nonpos.mpr hjN)] at hCanon
    apply U.canonicalExchangeExcess_nonneg τ
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [mul_sub, ← mul_assoc, hScaledMu]
    nlinarith only [hMu', hCanon]
  have hExcess :
      rescaledKineticCoefficient * U.energy - U.entropy / β -
        rescaledKineticCoefficient * canonicalFreeEnergy b (.hardSphere a') τ +
          (108 * u) * ((b.particles : ℝ) - j.val) = rescaledKineticCoefficient * E := by
    unfold E SectorSpectralTrial.canonicalExchangeExcess
    rw [div_eq_mul_inv, hβinv]
    nlinarith only [congrArg (fun x : ℝ ↦ x * ((b.particles : ℝ) - j.val)) hScaledMu]
  refine hOne U hj M hn hK hSide.le hM hHi cells hCells hSep huSmall huK hβ hFloor huβ
    (ref := rescaledKineticCoefficient * canonicalFreeEnergy b (.hardSphere a') τ)
    (nref := b.particles) (slope := slope) (μ := 108 * u) (E := E)
    hjN hMu hE hSlope ?_ hExcess.le
  intro k hk
  rw [hT] at hk ⊢
  exact hRef k hk

end BoseEinstein
