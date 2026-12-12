import BoseEinstein.SparseProbeBathEndpointComplement
import BoseEinstein.SparseFieldColdWeightedGaussian
import BoseEinstein.SparseFieldComplementSectorWeights

/-! The weighted affine bound for an arbitrary nonnegative hard-sphere bath packet. -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere
open scoped ENNReal ComplexConjugate

open private weightedGaussian_bound from BoseEinstein.SparseFieldColdWeightedGaussian
open private measurable_canonicalStaticFieldCutOneBodyDensity' from BoseEinstein.SparseFieldColdNormalizedOneBody

noncomputable section

set_option maxHeartbeats 2800000 in
/-- The exact rank-one bath test obeys the weighted two-sector interpolation
for every bounded nonnegative `L²` packet, including a sum of free heat columns. -/
theorem sparseProbeHardSphereRankOneTest_le_weightedCut (b : Box) {m : ℕ}
    (hm : m + 1 ≤ b.particles) (a : {a : ℝ // 0 < a}) (T : Temperature) (p : ℕ)
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (μ : ℝ)
    (u : Lp ℂ 2 (volume : Measure (Torus b.side))) {g : Torus b.side → ℝ}
    (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) {M : ℝ} (hM : 0 ≤ M) (hgM : ∀ x, g x ≤ M)
    (hgEq : u =ᵐ[volume] fun x ↦ (g x : ℂ)) :
    let B := b.withParticles (m + 1)
    let v := Interaction.hardSphere a
    let i : Fin (b.particles + 1) := ⟨m, by omega⟩
    let j : Fin (b.particles + 1) := ⟨m + 1, by omega⟩
    let q := staticFieldSectorWeight b v T f 1 μ
    let s := coldDyadicWindow T p
    let r := s / T.val⁻¹
    let g₁ (x : Torus b.side) := ENNReal.ofReal (g x)
    let c := ∫⁻ x, g₁ x
    let d := ∫⁻ x, ENNReal.ofReal (g x ^ 2)
    let w (x : Torus b.side) := C - f x
    let ρ (k : Fin (b.particles + 1)) (x : Torus b.side) := ENNReal.ofReal (q k) *
      canonicalStaticFieldCutOneBodyDensity (b.withParticles k) v T w (-1) x
    ENNReal.ofReal (q j) * (canonicalStaticFieldLoopMeasure B v T w (-1) univ)⁻¹ *
        ((m + 1 : ℕ) : ℝ≥0∞) * sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v w s (T.val⁻¹ - s) g₁ ≤
      ENNReal.ofReal (Real.exp ((μ + C) * s)) *
        (ENNReal.ofReal (1 - r) * (c * ∫⁻ x, g₁ x * ρ j x) +
          ENNReal.ofReal r * (d + c * ∫⁻ x, g₁ x * ρ i x)) := by
  intro B v i j q s r g₁ c d w ρ
  let A := b.withParticles m
  let ZA := canonicalStaticFieldLoopMeasure A v T f 1 univ
  let ZB := canonicalStaticFieldLoopMeasure B v T f 1 univ
  let YB := canonicalStaticFieldLoopMeasure B v T w (-1) univ
  let CA := ∫⁻ p, ENNReal.ofReal (cutFieldSum A g p.2.1.1) ∂canonicalStaticFieldLoopMeasure A v T f 1
  let CB := ∫⁻ p, ENNReal.ofReal (cutFieldSum B g p.2.1.1) ∂canonicalStaticFieldLoopMeasure B v T f 1
  let χ := Real.exp (-μ / T.val)
  let J := ((∫ p : LabelledEndpoints B,
    (symmetrizedAttractiveKernel B v (T.val⁻¹ - s) f p : ℂ) *
      coldAttractiveSingletonSmearedTest b m a s f (fun x ↦ (g x : ℂ)) p ∂EndpointVolume B).re)
  let I := ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * J / ZB.toReal)
  let F := c * ∫⁻ x, g₁ x * canonicalStaticFieldCutOneBodyDensity B v T f 1 x
  let G := c * ∫⁻ x, g₁ x * canonicalStaticFieldCutOneBodyDensity A v T f 1 x
  let qA := ENNReal.ofReal (q i)
  let qB := ENNReal.ofReal (q j)
  have hFelt (x : Torus b.side) : |f x| ≤ C := (abs_of_nonneg (hf₀ x)).trans_le (hfC x)
  have hA : 0 < ZA ∧ ZA < ∞ := staticProbeAttractiveLoopMass_pos_lt_top A v T hZA hf hf₀ hfC
  have hB : 0 < ZB ∧ ZB < ∞ := staticProbeAttractiveLoopMass_pos_lt_top B v T hZB hf hf₀ hfC
  have hAt := lintegral_canonicalStaticFieldCutField_eq_oneBodyDensity A v T hZA hf hFelt 1 hg hg₀
  have hBt := lintegral_canonicalStaticFieldCutField_eq_oneBodyDensity B v T hZB hf hFelt 1 hg hg₀
  change ZA⁻¹ * CA = _ at hAt
  change ZB⁻¹ * CB = _ at hBt
  have hA' : CA = ZA * ∫⁻ x, g₁ x * canonicalStaticFieldCutOneBodyDensity A v T f 1 x := by
    rw [← hAt, ← mul_assoc, ENNReal.mul_inv_cancel hA.1.ne' hA.2.ne, one_mul]
  have h := canonicalHardSphereAttractiveSingletonBridge_le_cutEdges b m a T p hZA hZB
    hf hfc hf₀ hfC u hg hg₀ hM hgM hgEq (Real.exp_pos (-μ / T.val))
  change ENNReal.ofReal (χ ^ r) * I ≤ ENNReal.ofReal (1 - r) * (ZB⁻¹ * (c * CB)) +
    ENNReal.ofReal r * (ENNReal.ofReal χ * (ZB⁻¹ * (d * ZA + c * CA))) at h
  have hF : ZB⁻¹ * (c * CB) = F := by rw [mul_left_comm, hBt]
  have hG : d * ZA + c * CA = ZA * (d + G) := by rw [hA', mul_add]; unfold G; ac_rfl
  rw [hF, hG, ← mul_assoc ZB⁻¹ ZA] at h
  have hShift := staticFieldSectorWeight_mul_shifted_attractiveBathRatio b v T hZ hm hZA hZB hf hf₀ hfC μ
  have hqA : qA ≤ 1 := by
    exact (ENNReal.ofReal_le_ofReal (staticFieldSectorWeight_pos_le_one b v T hf hFelt 1 μ i hZ hZA).2).trans_eq
      ENNReal.ofReal_one
  let θ := ENNReal.ofReal (Real.exp (μ * s))
  let θ' := ENNReal.ofReal (Real.exp (-μ * s))
  have hθ : θ * θ' = 1 := by
    dsimp only [θ, θ']
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have hχ : ENNReal.ofReal (χ ^ r) = θ' := congrArg ENNReal.ofReal (exp_fugacity_rpow_timeFraction T μ s)
  rw [hχ] at h
  have hMain := weightedGaussian_bound hθ hShift hqA h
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
  have hRank := sparseProbeTiltedArcRankOneTest_eq_attractiveTrace b m v (coldDyadicWindow_pos T p)
    (sub_pos.mpr (coldDyadicWindow_lt_period T p)) hf hf₀ hfC hg hg₀ hgM
  have hRank' : sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v (fun x ↦ -f x) s (T.val⁻¹ - s) g₁ =
      ENNReal.ofReal J := hRank
  have hI : I = ZB⁻¹ * (((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal J) := by
    unfold I
    rw [div_eq_mul_inv, mul_comm (_ * J), ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hB.1.ne' hB.2.ne), ENNReal.ofReal_toReal hB.2.ne]
  have hComp := normalized_sparseProbeTiltedArcRankOneTest_complement b m v T
    (show s + (T.val⁻¹ - s) = T.val⁻¹ by ring) hf hf₀ hfC g₁
  have hNorm : qB * YB⁻¹ * ((m + 1 : ℕ) : ℝ≥0∞) *
      sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v w s (T.val⁻¹ - s) g₁ =
      ENNReal.ofReal (Real.exp (C * s)) * (qB * I) := by
    have hComp' : YB⁻¹ * sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v w s (T.val⁻¹ - s) g₁ =
        ENNReal.ofReal (Real.exp (C * s)) * (ZB⁻¹ * ENNReal.ofReal J) := by
      change YB⁻¹ * sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v w s (T.val⁻¹ - s) g₁ =
        ENNReal.ofReal (Real.exp (C * s)) * (ZB⁻¹ *
          sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v (fun x ↦ -f x) s (T.val⁻¹ - s) g₁) at hComp
      rwa [hRank'] at hComp
    rw [hI]
    calc
      _ = qB * ((m + 1 : ℕ) : ℝ≥0∞) * (YB⁻¹ * sparseProbeTiltedArcRankOneTest B m finSumFinEquiv v w s
        (T.val⁻¹ - s) g₁) := by ac_rfl
      _ = _ := by rw [hComp']; ac_rfl
  have hFactor : ENNReal.ofReal (Real.exp (C * s)) * θ = ENNReal.ofReal (Real.exp ((μ + C) * s)) := by
    unfold θ
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_mul, add_comm (μ * s)]
  change qB * YB⁻¹ * _ * _ ≤ _
  rw [hNorm]
  apply (mul_le_mul' le_rfl hMain).trans_eq
  rw [← mul_assoc, hFactor, hConv i hZA, hConv j hZB]
  unfold F G
  rw [mul_left_comm qB c, mul_left_comm qA c]

end
end BoseEinstein
