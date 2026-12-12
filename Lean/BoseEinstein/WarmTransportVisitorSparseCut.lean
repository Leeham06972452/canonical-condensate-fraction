import BoseEinstein.ColdNativeSparseCut
import BoseEinstein.ColdNativePhysicalPositiveCut

/-! # Uniform sparse cut constants in the ordered physical warm limit -/

namespace BoseEinstein

open Filter Set MeasureTheory OAI.HardSphere
open scoped ENNReal Topology

noncomputable section

open private coldCutSectorFugacityRatio_removed_eq from BoseEinstein.ColdNativePhysicalPositiveCut

set_option maxHeartbeats 2000000 in
/-- The uniform small cut parameter depends only on the sparse growth constants
and the field strength. All ordered bath sectors of both physical interactions
satisfy the cut estimate whenever the enlarged sparse field has the stated pressure. -/
theorem exists_eventually_canonicalWarmSparseCut_of_pressure
    (v : Interaction) (ρ : ℕ → ℝ) (T : ℕ → Temperature) (hρ : ∀ i, 0 < ρ i)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hWarm : Tendsto (fun i ↦ (T i).val / idealTemperature (ρ i)) atTop (𝓝 θ))
    {A : ℝ≥0∞} (hA : A ≠ ∞) (ν : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ᶠ i in atTop, ∀ᶠ box in thermodynamic (ρ i),
      let B := scaledBox (hρ i) box
      let w := v.densityDilation (hρ i)
      let τ := densityDilationTemperature (hρ i) (T i)
      let μ := 108 / rescaledKineticCoefficient * w.scatteringLength
      ∀ {n : ℕ} (_hn : 0 < n) (z : Fin n → Torus B.side) {r K mass t : ℝ},
        0 < r → (Real.pi / 2) * r ≤ K → 4 * K < B.side.val →
        SparseTorusGrowth B.side z r K A ν →
        0 ≤ t → t ≤ c * min 1 (τ.val⁻¹ / r ^ 2) →
        (let R := (Real.pi / 2) * r
         τ.val * Real.log (staticFieldMaxSectorRatio B w τ
           (fun x ↦ (ε / R ^ 2) * sparseTorusEnvelopeReal B.side R z x) 1 μ) ≤ ε / R ^ 2 * mass) →
        ∀ k ≤ B.particles,
          ENNReal.ofReal (canonicalShiftedRemovalActivity B w τ μ k) *
            (∫⁻ X, ENNReal.ofReal (Real.exp (t * cutFieldSum (B.withParticles (B.particles - k))
              (sparseTorusEnvelopeReal B.side r z) X))
                ∂canonicalCutLaw (B.withParticles (B.particles - k)) w τ) ≤
                  ENNReal.ofReal (Real.exp (2 * Real.exp 1 * t * mass)) := by
  let C := 1 + Real.exp 1 * (sparseTorusEnvelopeWeight *
    ((A * ENNReal.ofReal ((Real.pi / 2) ^ ν)) * ENNReal.ofReal (2 ^ ν))).toReal
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
  obtain ⟨c, hc, hSmall⟩ := exists_sparseEnvelopeCutSmallness hC.le hε
  refine ⟨c, hc, ?_⟩
  have hPart := eventually_scaledCanonicalRemovalRatio_rpow_le v ρ T hρ hρ₀ hθ.le hθ₁ hWarm
  have hSupport := eventually_scaledCanonicalFreeEnergy_sub_of_reducedTemperature v ρ T hρ hρ₀
    hθ.le hθ₁ hWarm
  filter_upwards [hPart, hSupport] with i hiPart hiSupport
  filter_upwards [hiPart, hiSupport] with box hPart hSupport
  intro B w τ μ n hn z r K mass t hr hRK hSide hGrowth ht hTime hPressure k hk
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨D, _, hBound, hD⟩ := exists_sparseSmoothEnvelopeUniformCap B.side z hr hRK hSide hA hGrowth
  have hBroad : ∀ x, sparseTorusEnvelopeReal B.side ((Real.pi / 2) * r) z x ≤ C / Real.exp 1 := by
    rw [hD] at hBound
    exact hBound
  have hZ : 0 < interactionPartitionFunction B w τ := (hPart 0 (Nat.zero_le _)).2.1
  have hZj (j : ℕ) (hj : j ≤ B.particles) :
      0 < interactionPartitionFunction (B.withParticles j) w τ := by
    have h := (hPart (B.particles - j) (Nat.sub_le _ _)).1
    rwa [Nat.sub_sub_self hj] at h
  have hSupp (j : ℕ) (hj : j ≤ B.particles) :
      canonicalFreeEnergy B w τ - μ * ((B.particles : ℝ) - j) ≤
        canonicalFreeEnergy (B.withParticles j) w τ := by
    have h := hSupport (B.particles - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj, Nat.cast_sub hj] at h
  rw [← coldCutSectorFugacityRatio_removed_eq B w τ μ hk]
  exact canonicalCut_sparseEnvelope_le_sparsePressure B w τ hZ hZj μ hSupp z hr hC hε ht
    hBroad (sparseEnvelopeCutCost_le_half τ hr hC.le hε ht hc.le hSmall hTime) hPressure (Nat.sub_le _ _)

end
end BoseEinstein

