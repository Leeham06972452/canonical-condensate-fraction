import BoseEinstein.ColdCutPhysicalSparseBound
import BoseEinstein.CanonicalShiftedRemovalActivity

/-! # The positive cut estimate on the ordered physical hard-sphere boxes -/

namespace BoseEinstein

open Filter Set MeasureTheory OAI.HardSphere
open scoped ENNReal Topology

noncomputable section

private theorem coldCutSectorFugacityRatio_removed_eq (b : Box) (v : Interaction) (T : Temperature)
    (μ : ℝ) {k : ℕ} (hk : k ≤ b.particles) :
    coldCutSectorFugacityRatio b v T μ (b.particles - k) = canonicalShiftedRemovalActivity b v T μ k := by
  unfold coldCutSectorFugacityRatio canonicalShiftedRemovalActivity
  rw [Nat.cast_sub hk, sub_sub_cancel_left, mul_div_assoc]
  congr 1
  congr 1
  ring

set_option maxHeartbeats 2500000 in
/-- In the ordered physical limit the positive cut estimate requires only
the smooth probe's gradient and sparse pressure bounds. Sector admissibility
and the support at the physical chemical-potential scale follow from the
unperturbed canonical law. -/
theorem eventually_canonicalHardSphereCut_shiftedExp_le_of_sparsePressure
    (a : {a : ℝ // 0 < a}) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hCold : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let B := scaledBox (hρ i) box
      let w := (Interaction.hardSphere a).densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      ∀ {η : Torus B.side → ℝ}, Measurable η →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coldProbeLift B.side η) →
        (∀ x, η x ∈ Icc 0 1) → ∀ {K : ℝ}, 0 ≤ K →
        (∀ x, (∑ j, coldProbePartial B.side η j x ^ 2) ≤ K) →
        ∀ {ε r mass t : ℝ}, 0 < ε → 0 < r → 0 ≤ t →
        r ^ 2 / ε * (τ.val * t + t ^ 2 * K) ≤ 1 / 2 →
        τ.val * Real.log (staticFieldMaxSectorRatio B w τ (fun x ↦ (ε / r ^ 2) * η x ^ 2) 1 μ) ≤
          ε / r ^ 2 * mass →
        ∀ k ≤ B.particles,
          ENNReal.ofReal (canonicalShiftedRemovalActivity B w τ μ k) *
            (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (B.withParticles (B.particles - k))
              (fun x ↦ η x ^ 2) X)) ∂canonicalCutLaw (B.withParticles (B.particles - k)) w τ) ≤
            ENNReal.ofReal (Real.exp (2 * t * mass)) := by
  let v := Interaction.hardSphere a
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ le_rfl zero_lt_one hCold
  have hSupport := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀
    le_rfl zero_lt_one hCold
  filter_upwards [hPart, hSupport] with i hiPart hiSupport
  filter_upwards [hiPart, hiSupport] with box hPart hSupport
  intro B w τ μ η hm hη hRange K hK₀ hK ε r mass t hε hr ht hSmall hPressure k hk
  let a' : {a : ℝ // 0 < a} := ⟨w.scatteringLength, w.scatteringLength_pos⟩
  have hw : w = .hardSphere a' := rfl
  have hZj (j : ℕ) (hj : j ≤ B.particles) : 0 < interactionPartitionFunction (B.withParticles j) w τ := by
    have h := (hPart (B.particles - j) (Nat.sub_le _ _)).1
    rw [Nat.sub_sub_self hj] at h
    exact h
  have hZ : 0 < interactionPartitionFunction B w τ := (hPart 0 (Nat.zero_le _)).2.1
  have hSupp (j : ℕ) (hj : j ≤ B.particles) : canonicalFreeEnergy B w τ - μ * ((B.particles : ℝ) - j) ≤
      canonicalFreeEnergy (B.withParticles j) w τ := by
    have h := hSupport (B.particles - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  rw [← coldCutSectorFugacityRatio_removed_eq B w τ μ hk, hw]
  rw [hw] at hZ hZj hSupp hPressure
  exact canonicalHardSphereCut_shiftedExp_le_sparsePressure B a' τ hZ hZj μ hSupp hm hη hRange hK₀ hK
    hε hr ht hSmall hPressure (Nat.sub_le _ _)

end
end BoseEinstein
