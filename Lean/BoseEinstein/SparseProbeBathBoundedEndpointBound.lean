import BoseEinstein.SparseProbeBathBoundedPacketAffine
import BoseEinstein.SparseProbeBathEndpointComplement
import BoseEinstein.SparseFieldColdWeightedGaussian
import BoseEinstein.SparseFieldComplementSectorWeights

/-! The exact maximum-sector-weighted bounded bath endpoint estimate. -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere
open scoped ENNReal

open private weightedGaussian_bound from BoseEinstein.SparseFieldColdWeightedGaussian
open private measurable_canonicalStaticFieldCutOneBodyDensity' from BoseEinstein.SparseFieldColdNormalizedOneBody

noncomputable section

set_option maxHeartbeats 2600000 in
/-- The normalized bounded-repulsion rank-one endpoint test is controlled
by the two physical, maximum-weighted cut densities and the packet's
scalar squared norm. -/
theorem sparseProbeBoundedRankOneTest_le_weightedCut (b : Box) {m : ℕ}
    (hm : m + 1 ≤ b.particles) (a : BoundedRepulsion) (T : Temperature) (p : ℕ)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (μ : ℝ)
    (u : Lp ℂ 2 (volume : Measure (Torus b.side))) {g : Torus b.side → ℝ}
    (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x, g x ≤ M)
    (hgEq : u =ᵐ[volume] fun x ↦ (g x : ℂ)) (hMass : (∫⁻ x, ENNReal.ofReal (g x)) ≤ 1) :
    let B := b.withParticles (m + 1)
    let v := Interaction.bounded a
    let i : Fin (b.particles + 1) := ⟨m, by omega⟩
    let j : Fin (b.particles + 1) := ⟨m + 1, by omega⟩
    let s := coldDyadicWindow T p
    let r := s / T.val⁻¹
    let g₁ (x : Torus b.side) := ENNReal.ofReal (g x)
    let d := ∫⁻ x, ENNReal.ofReal (g x ^ 2)
    let w (x : Torus b.side) := C - f x
    let q := staticFieldSectorWeight b v T w (-1) μ
    let ρ (k : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q k) *
      canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T w (-1) x
    ENNReal.ofReal (q j) * (canonicalStaticFieldLoopMeasure B v T w (-1) univ)⁻¹ *
        ((m + 1 : ℕ) : ℝ≥0∞) * sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v w s (T.val⁻¹ - s) g₁ ≤
      ENNReal.ofReal (Real.exp (μ * s)) *
        (ENNReal.ofReal (1 - r) * (∫⁻ x, g₁ x * ρ j x) +
          ENNReal.ofReal r * (d + ∫⁻ x, g₁ x * ρ i x)) := by
  intro B v i j s r g₁ d w q ρ
  let A := b.withParticles m
  let ZA := canonicalStaticFieldLoopMeasure A v T f 1 univ
  let ZB := canonicalStaticFieldLoopMeasure B v T f 1 univ
  let YB := canonicalStaticFieldLoopMeasure B v T w (-1) univ
  let γ := μ - C
  let χ := Real.exp (-γ / T.val)
  let θ := ENNReal.ofReal (Real.exp (γ * s))
  let θ' := ENNReal.ofReal (Real.exp (-γ * s))
  let qAttr := staticFieldSectorWeight b v T f 1 γ
  let qA := ENNReal.ofReal (q i)
  let qB := ENNReal.ofReal (q j)
  let S := sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v (fun x ↦ -f x) s (T.val⁻¹ - s) g₁
  let R := ((m + 1 : ℕ) : ℝ≥0∞) * S
  let I := ZB⁻¹ * R
  let F := ∫⁻ x, g₁ x * canonicalStaticFieldCutOneBodyDensity B v T f 1 x
  let G := ∫⁻ x, g₁ x * canonicalStaticFieldCutOneBodyDensity A v T f 1 x
  have hZ := boundedPartitionFunction_pos b a T
  have hZA := boundedPartitionFunction_pos A a T
  have hZB := boundedPartitionFunction_pos B a T
  have hB : 0 < ZB ∧ ZB < ∞ := staticProbeAttractiveLoopMass_pos_lt_top B v T hZB hf hf₀ hfC
  have hAbs (x : Torus b.side) : |f x| ≤ C := (abs_of_nonneg (hf₀ x)).trans_le (hfC x)
  have hq (k : Fin (b.particles + 1)) : staticFieldSectorWeight b v T f 1 γ k = q k :=
    staticFieldSectorWeight_complement_shift b v T hf hf₀ hfC μ k
  have hRank := sparseProbeTiltedArcRankOneTest_eq_attractiveTrace b m v (coldDyadicWindow_pos T p)
    (sub_pos.mpr (coldDyadicWindow_lt_period T p)) hf hf₀ hfC hg hg₀ hgM
  have hRaw := boundedColdPhysicalSingletonPacketTrace_le_affine b m a T p hf hfc hf₀ hfC u hg hg₀ hM hgM hgEq
    hMass (Real.exp_pos (-γ / T.val))
  have hRaw' : ENNReal.ofReal (χ ^ r) * R ≤ ENNReal.ofReal (1 - r) * (ZB * F) +
      ENNReal.ofReal r * (ENNReal.ofReal χ * (ZA * (d + G))) := by
    dsimp only [R, S]
    rw [hRank, ← mul_assoc]
    exact hRaw
  have hθ : θ * θ' = 1 := by
    dsimp only [θ, θ']
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_mul, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  have hχ : ENNReal.ofReal (χ ^ r) = θ' := congrArg ENNReal.ofReal (exp_fugacity_rpow_timeFraction T γ s)
  have hAffine : θ' * I ≤ ENNReal.ofReal (1 - r) * F +
      ENNReal.ofReal r * (ENNReal.ofReal χ * ((ZB⁻¹ * ZA) * (d + G))) := by
    have hFirst : ZB⁻¹ * (ENNReal.ofReal (1 - r) * (ZB * F)) = ENNReal.ofReal (1 - r) * F := by
      rw [mul_left_comm ZB⁻¹, ← mul_assoc ZB⁻¹ ZB, ENNReal.inv_mul_cancel hB.1.ne' hB.2.ne, one_mul]
    have hSecond : ZB⁻¹ * (ENNReal.ofReal r * (ENNReal.ofReal χ * (ZA * (d + G)))) =
        ENNReal.ofReal r * (ENNReal.ofReal χ * ((ZB⁻¹ * ZA) * (d + G))) := by ac_rfl
    calc
      _ = ZB⁻¹ * (ENNReal.ofReal (χ ^ r) * R) := by rw [hχ]; unfold I; ac_rfl
      _ ≤ _ := (mul_le_mul' le_rfl hRaw').trans_eq (by rw [mul_add, hFirst, hSecond])
  have hRatio := staticFieldSectorWeight_mul_shifted_attractiveBathRatio b v T hZ hm hZA hZB hf hf₀ hfC γ
  change ENNReal.ofReal (qAttr j) * (ENNReal.ofReal χ * (ZB⁻¹ * ZA)) = ENNReal.ofReal (qAttr i) at hRatio
  have hShift : qB * (ENNReal.ofReal χ * (ZB⁻¹ * ZA)) = qA := by simpa only [qAttr, hq] using hRatio
  have hqA : qA ≤ 1 := by
    have h := (staticFieldSectorWeight_pos_le_one b v T hf hAbs 1 γ i hZ hZA).2
    rw [hq i] at h
    exact (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_one
  have hMain := weightedGaussian_bound hθ hShift hqA hAffine
  have hConv (k : Fin (b.particles + 1)) (hZk : 0 < interactionPartitionFunction (b.withParticles k) v T) :
      (∫⁻ x, g₁ x * ρ k x) = ENNReal.ofReal (q k) *
        ∫⁻ x, g₁ x * canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T f 1 x := by
    let n := canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T f 1
    have hn := measurable_canonicalStaticFieldCutOneBodyDensity' (b.withParticles k) v T hf 1
    have hDensity := ae_canonicalStaticFieldCutOneBodyDensity_complement (b.withParticles k) v T hZk hf hf₀ hfC
    calc
      _ = ∫⁻ x, ENNReal.ofReal (q k) * (g₁ x * n x) := by
        apply lintegral_congr_ae
        filter_upwards [hDensity] with x hEq
        change g₁ x * (ENNReal.ofReal (q k) * canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T w (-1) x) = _
        rw [hEq]
        exact mul_left_comm _ _ _
      _ = _ := lintegral_const_mul _ (hg.ennreal_ofReal.mul hn)
  have hComp := normalized_sparseProbeTiltedArcRankOneTest_complement b m v T
    (show s + (T.val⁻¹ - s) = T.val⁻¹ by ring) hf hf₀ hfC g₁
  have hNorm : qB * YB⁻¹ * ((m + 1 : ℕ) : ℝ≥0∞) *
      sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v w s (T.val⁻¹ - s) g₁ =
      ENNReal.ofReal (Real.exp (C * s)) * (qB * I) := by
    change YB⁻¹ * sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v w s (T.val⁻¹ - s) g₁ =
      ENNReal.ofReal (Real.exp (C * s)) * (ZB⁻¹ * S) at hComp
    calc
      _ = qB * ((m + 1 : ℕ) : ℝ≥0∞) * (YB⁻¹ * sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v w s
        (T.val⁻¹ - s) g₁) := by ac_rfl
      _ = _ := by rw [hComp]; unfold I R; ac_rfl
  have hFactor : ENNReal.ofReal (Real.exp (C * s)) * θ = ENNReal.ofReal (Real.exp (μ * s)) := by
    unfold θ
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← add_mul]
    congr 3
    dsimp only [γ]
    ring
  change qB * YB⁻¹ * _ * _ ≤ _
  rw [hNorm, hConv i hZA, hConv j hZB]
  exact (mul_le_mul' le_rfl hMain).trans_eq (by rw [← mul_assoc, hFactor])

end
end BoseEinstein
