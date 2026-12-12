import BoseEinstein.SparseFieldColdGaussianEdges
import BoseEinstein.SparseFieldColdSectorWeights

/-! The cold Gaussian bridge after exact max-sector normalization. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private measurable_canonicalStaticFieldCutOneBodyDensity' from BoseEinstein.SparseFieldColdNormalizedOneBody

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem weightedGaussian_bound {qA qB e e' χ R α r I F G d : ℝ≥0∞}
    (he : e * e' = 1) (hShift : qB * (χ * R) = qA) (hqA : qA ≤ 1)
    (h : e' * I ≤ α * F + r * (χ * (R * (d + G)))) :
    qB * I ≤ e * (α * (qB * F) + r * (d + qA * G)) := by
  have hMove : qB * (r * (χ * (R * (d + G)))) = r * (qA * (d + G)) := by
    calc
      _ = r * ((qB * (χ * R)) * (d + G)) := by ac_rfl
      _ = _ := by rw [hShift]
  calc
    qB * I = e * (qB * (e' * I)) := by rw [mul_left_comm e qB (e' * I), ← mul_assoc e e' I, he, one_mul]
    _ ≤ e * (qB * (α * F + r * (χ * (R * (d + G))))) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
    _ = e * (α * (qB * F) + r * (qA * d + qA * G)) := by
      rw [mul_add qB, mul_left_comm qB α F, hMove, mul_add qA d G]
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (mul_le_of_le_one_left' hqA) le_rfl)))

set_option maxHeartbeats 1800000 in
/-- The centered Gaussian bridge after restoring the fugacity in the marked window.
Each density carries the maximum-normalized weight of its own sector. -/
theorem canonicalHardSphereAttractiveGaussianBridge_le_weightedCutOneBody (b : Box) {m : ℕ}
    (hm : m + 1 ≤ b.particles) (a : {a : ℝ // 0 < a}) (T : Temperature) (p : ℕ)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (μ : ℝ) (z : Torus b.side) :
    let B := b.withParticles (m + 1)
    let i : Fin (b.particles + 1) := ⟨m, by omega⟩
    let j : Fin (b.particles + 1) := ⟨m + 1, by omega⟩
    let q := staticFieldSectorWeight b (.hardSphere a) T f 1 μ
    let ρ (k : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q k) *
      canonicalStaticFieldCutOneBodyDensity (b.withParticles k) (.hardSphere a) T f 1 x
    let s := coldDyadicWindow T p
    let l := s / 2
    let r := s / T.val⁻¹
    let Z := canonicalStaticFieldLoopMeasure B (.hardSphere a) T f 1 univ
    let g (x : Torus b.side) := freeTorusHeatKernel b.side l x z
    ENNReal.ofReal (q j) * ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * (∫ y : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.hardSphere a) (T.val⁻¹ - s) f y : ℂ) *
        coldAttractiveSingletonSmearedTest b m a s f (fun x ↦ (g x).toReal) y ∂EndpointVolume B).re / Z.toReal) ≤
      ENNReal.ofReal (Real.exp (μ * s)) *
        (ENNReal.ofReal (1 - r) * (∫⁻ x, g x * ρ j x) +
          ENNReal.ofReal r * (freeTorusHeatKernel b.side s 0 0 + ∫⁻ x, g x * ρ i x)) := by
  intro B i j q ρ s l r Z g
  let A := b.withParticles m
  let v := Interaction.hardSphere a
  let ZA := canonicalStaticFieldLoopMeasure A v T f 1 univ
  let qA := ENNReal.ofReal (q i)
  let qB := ENNReal.ofReal (q j)
  let F := ∫⁻ x, g x * canonicalStaticFieldCutOneBodyDensity B v T f 1 x
  let G := ∫⁻ x, g x * canonicalStaticFieldCutOneBodyDensity A v T f 1 x
  let d := freeTorusHeatKernel b.side s 0 0
  let χ := Real.exp (-μ / T.val)
  let e := ENNReal.ofReal (Real.exp (μ * s))
  let e' := ENNReal.ofReal (Real.exp (-μ * s))
  let I := ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * (∫ y : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B v (T.val⁻¹ - s) f y : ℂ) *
        coldAttractiveSingletonSmearedTest b m a s f (fun x ↦ (g x).toReal) y ∂EndpointVolume B).re / Z.toReal)
  have hχ : 0 < χ := Real.exp_pos _
  have he : e * e' = 1 := by
    dsimp only [e, e']
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have hTime : χ ^ r = Real.exp (-μ * s) := exp_fugacity_rpow_timeFraction T μ s
  have h := canonicalHardSphereAttractiveGaussianBridge_le_cutOneBody b m a T p hZA hZB hf hfc hf₀ hfC z hχ
  change ENNReal.ofReal (χ ^ r) * I ≤ ENNReal.ofReal (1 - r) * F +
    ENNReal.ofReal r * (ENNReal.ofReal χ * ((Z⁻¹ * ZA) * (d + G))) at h
  rw [hTime] at h
  have hShift : qB * (ENNReal.ofReal χ * (Z⁻¹ * ZA)) = qA :=
    staticFieldSectorWeight_mul_shifted_attractiveBathRatio b v T hZ hm hZA hZB hf hf₀ hfC μ
  have hC (x : Torus b.side) : |f x| ≤ C := (abs_of_nonneg (hf₀ x)).trans_le (hfC x)
  have hi : q i ≤ 1 := (staticFieldSectorWeight_pos_le_one b v T hf hC 1 μ i hZ hZA).2
  have hqA : qA ≤ 1 := (ENNReal.ofReal_le_ofReal hi).trans_eq ENNReal.ofReal_one
  have hMeasEq : (fun x : Torus b.side ↦ freeTorusHeatKernel b.side l z x) = g :=
    funext (freeTorusHeatKernel_symm b.side l z)
  have hg : Measurable g := hMeasEq ▸ measurable_freeTorusHeatKernel_right b.side l z
  have hConv (k : Fin (b.particles + 1)) : (∫⁻ x, g x * ρ k x) = ENNReal.ofReal (q k) *
      ∫⁻ x, g x * canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T f 1 x := by
    let U := canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T f 1
    have hU : Measurable U := measurable_canonicalStaticFieldCutOneBodyDensity' (b.withParticles k) v T hf 1
    change (∫⁻ x, g x * (ENNReal.ofReal (q k) * U x)) = _
    calc
      _ = ∫⁻ x, ENNReal.ofReal (q k) * (g x * U x) := lintegral_congr (fun x ↦ mul_left_comm _ _ _)
      _ = _ := lintegral_const_mul _ (hg.mul hU)
  have hOut : qB * I ≤ e * (ENNReal.ofReal (1 - r) * (qB * F) + ENNReal.ofReal r * (d + qA * G)) :=
    weightedGaussian_bound he hShift hqA h
  rw [hConv i, hConv j]
  exact hOut

end
end BoseEinstein
