import BoseEinstein.SparseFieldColdWeightedGaussian
import BoseEinstein.SparseFieldColdNormalizedPairing
import BoseEinstein.SparseFieldColdGaussianKato

/-! The physical hard-sphere cold smoothing inequality on adjacent sectors. -/

namespace BoseEinstein
open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 6500000 in
/-- The actual attractive density smooths into the full sector and its predecessor. -/
theorem ae_hardSphereColdWeightedOneBody_le_adjacentGaussian_of_pairing (b : Box) {m : ℕ}
    (hm : m + 1 ≤ b.particles) (a : {a : ℝ // 0 < a}) (T : Temperature) (p : ℕ)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (μ : ℝ) (c : ℝ≥0∞)
    (hDensity : let B := b.withParticles (m + 1)
      let v := Interaction.hardSphere a
      let Z := canonicalStaticFieldLoopMeasure B v T f 1 univ
      let split : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
      ∀ᵐ z : Torus b.side ∂volume, canonicalStaticFieldCutOneBodyDensity B v T f 1 z ≤
        ((m + 1 : ℕ) : ℝ≥0∞) * Z⁻¹ * c *
          staticFieldColdOneBodyPairing B v T split (coldDyadicWindow T p / 2) (fun x ↦ -f x) z) :
    let i : Fin (b.particles + 1) := ⟨m, by omega⟩
    let j : Fin (b.particles + 1) := ⟨m + 1, by omega⟩
    let q := staticFieldSectorWeight b (.hardSphere a) T f 1 μ
    let ρ (k : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q k) *
      canonicalStaticFieldCutOneBodyDensity (b.withParticles k) (.hardSphere a) T f 1 x
    let s := coldDyadicWindow T p
    let l := s / 2
    ∀ᵐ z : Torus b.side ∂volume,
      ρ j z ≤ c * ENNReal.ofReal (Real.exp (μ * s)) *
        (freeTorusHeatKernel b.side s 0 0 + (∫⁻ x, freeTorusHeatKernel b.side l z x * ρ j x) +
          (∫⁻ x, freeTorusHeatKernel b.side l z x * ρ i x)) := by
  intro i j q ρ s l
  let B := b.withParticles (m + 1)
  let v := Interaction.hardSphere a
  let Z := canonicalStaticFieldLoopMeasure B v T f 1 univ
  let split : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
  let P := staticFieldColdOneBodyPairing B v T split l (fun x ↦ -f x)
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  let r := s / T.val⁻¹
  have hr : 0 ≤ r := div_nonneg (coldDyadicWindow_pos T p).le hβ.le
  have hr' : r ≤ 1 := (div_le_one₀ hβ).mpr (coldDyadicWindow_lt_period T p).le
  have hOne : ENNReal.ofReal (1 - r) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ hr)
  have hR : ENNReal.ofReal r ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr'
  dsimp only at hDensity
  filter_upwards [hDensity] with z hz
  have hRaw := normalized_staticFieldColdOneBodyPairing_eq_raw b m a T p hZB hf hf₀ hfC z
  have hWeighted := canonicalHardSphereAttractiveGaussianBridge_le_weightedCutOneBody b hm a T p hZ hZA hZB hf hfc hf₀ hfC μ z
  dsimp only at hRaw hWeighted
  rw [← hRaw] at hWeighted
  let e := ENNReal.ofReal (Real.exp (μ * s))
  let J := ∫⁻ x, freeTorusHeatKernel b.side l x z * ρ j x
  let K := ∫⁻ x, freeTorusHeatKernel b.side l x z * ρ i x
  let d := freeTorusHeatKernel b.side s 0 0
  change ENNReal.ofReal (q j) * (((m + 1 : ℕ) : ℝ≥0∞) * Z⁻¹ * P z) ≤
    e * (ENNReal.ofReal (1 - r) * J + ENNReal.ofReal r * (d + K)) at hWeighted
  change canonicalStaticFieldCutOneBodyDensity B v T f 1 z ≤ ((m + 1 : ℕ) : ℝ≥0∞) * Z⁻¹ * c * P z at hz
  have hTerms : ENNReal.ofReal (1 - r) * J + ENNReal.ofReal r * (d + K) ≤ d + J + K := by
    calc
      _ ≤ J + (d + K) := add_le_add (mul_le_of_le_one_left' hOne) (mul_le_of_le_one_left' hR)
      _ = _ := by ac_rfl
  have hEval (k : Fin (b.particles + 1)) : (∫⁻ x, freeTorusHeatKernel b.side l z x * ρ k x) =
      ∫⁻ x, freeTorusHeatKernel b.side l x z * ρ k x :=
    lintegral_congr (fun x ↦ congrArg (fun q ↦ q * ρ k x) (freeTorusHeatKernel_symm b.side l z x))
  rw [hEval j, hEval i]
  change ρ j z ≤ c * e * (d + J + K)
  calc
    ρ j z ≤ ENNReal.ofReal (q j) * (((m + 1 : ℕ) : ℝ≥0∞) * Z⁻¹ * c * P z) := mul_le_mul' le_rfl hz
    _ = c * (ENNReal.ofReal (q j) * (((m + 1 : ℕ) : ℝ≥0∞) * Z⁻¹ * P z)) := by ac_rfl
    _ ≤ c * (e * (ENNReal.ofReal (1 - r) * J + ENNReal.ofReal r * (d + K))) := mul_le_mul' le_rfl hWeighted
    _ ≤ c * (e * (d + J + K)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hTerms)
    _ = _ := (mul_assoc _ _ _).symm

end
end BoseEinstein
