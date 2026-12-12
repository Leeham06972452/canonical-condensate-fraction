import BoseEinstein.SparseFieldBoundedColdHeatPacket

/-! The bounded-repulsion affine estimate for a general nonnegative normalized packet. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

open private coldDyadicWindow_complement from BoseEinstein.SparseFieldColdPhysicalAffine
open private ofReal_weighted_add_le from BoseEinstein.CanonicalColdSingletonAffineHeat

noncomputable section

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- The affine interpolation for the physical bounded interaction uses
only integrability, positivity, and mass at most one of the packet. -/
theorem boundedColdPhysicalSingletonPacketTrace_le_affine
    (b : Box) (m : ℕ) (a : BoundedRepulsion) (T : Temperature) (p : ℕ)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (u : Lp ℂ 2 (volume : Measure (Torus b.side))) {g : Torus b.side → ℝ}
    (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) {M : ℝ} (hM : 0 ≤ M) (hgB : ∀ x, g x ≤ M)
    (hgEq : u =ᵐ[volume] fun x ↦ (g x : ℂ)) (hMass : (∫⁻ x, ENNReal.ofReal (g x)) ≤ 1)
    {χ : ℝ} (hχ : 0 < χ) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let s := coldDyadicWindow T p
    let r := s / T.val⁻¹
    let G (x : Torus b.side) := ENNReal.ofReal (g x)
    let ZA := canonicalStaticFieldLoopMeasure A (.bounded a) T f 1 univ
    let ZB := canonicalStaticFieldLoopMeasure B (.bounded a) T f 1 univ
    let dA := canonicalStaticFieldCutOneBodyDensity A (.bounded a) T f 1
    let dB := canonicalStaticFieldCutOneBodyDensity B (.bounded a) T f 1
    ENNReal.ofReal (χ ^ r) * ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((∫ q : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.bounded a) (T.val⁻¹ - s) f q : ℂ) *
        coldAttractiveSingletonKernelTest b m (.bounded a) s f (fun x ↦ (g x : ℂ)) q ∂EndpointVolume B).re) ≤
      ENNReal.ofReal (1 - r) * (ZB * ∫⁻ y, G y * dB y) +
        ENNReal.ofReal r * (ENNReal.ofReal χ * (ZA *
          ((∫⁻ y, ENNReal.ofReal (g y ^ 2)) + ∫⁻ y, G y * dA y))) := by
  intro A B s r G ZA ZB dA dB
  let v := Interaction.bounded a
  have hs : 0 < s := coldDyadicWindow_pos T p
  have hShort : s < T.val⁻¹ := coldDyadicWindow_lt_period T p
  have hInt : Integrable g := Integrable.of_bound hg.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg₀ x)]; exact hgB x)
  have hMassReal : (∫ y, g y) ≤ 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hg₀)
    rw [← h, ← ENNReal.ofReal_one] at hMass
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hMass
  have hRingInt : Integrable (fun y ↦ g y ^ 2) := Integrable.of_bound
    (hg.pow_const 2).aestronglyMeasurable (M ^ 2)
    (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hg₀ _) (hgB _) 2)
  have hRing : ENNReal.ofReal (∫ y, g y ^ 2) = ∫⁻ y, ENNReal.ofReal (g y ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal hRingInt (Eventually.of_forall fun y ↦ sq_nonneg _)
  let U := boundedColdAttractiveSpectrum A a T hf hfc hf₀ hfC
  let V := boundedColdAttractiveSpectrum B a T hf hfc hf₀ hfC
  let E (i : U.Index) := U.energy i - C * A.particles
  let F (j : V.Index) := V.energy j - C * B.particles
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let D := boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ u)
  let N := ∑' j, boltzmannWeight F T j * ‖D (V.basis j)‖ ^ 2
  let K := ∑' i, boltzmannWeight E T i * ‖D.adjoint (U.basis i)‖ ^ 2
  have hN := boundedColdAttractiveNormalMoment_le b m a T hf hfc hf₀ hfC u hg hg₀ hM hgB hgEq hMass
  have hK := boundedColdAttractiveAntiNormalMoment_le b m a T hf hfc hf₀ hfC u hg hg₀ hM hgB hgEq hMassReal
  change ENNReal.ofReal N ≤ ZB * ∫⁻ y, G y * dB y at hN
  change ENNReal.ofReal K ≤ ZA * (ENNReal.ofReal (∫ y, g y ^ 2) + ∫⁻ y, G y * dA y) at hK
  rw [hRing] at hK
  have hWindow : s = ((0 : ℕ) + 1 : ℝ) * (T.val⁻¹ / 2 * (1 / 2 : ℝ) ^ p) := by simp [s, coldDyadicWindow]
  have hRest := (coldDyadicWindow_complement T p).symm
  have hAffine := boundedColdAttractiveSingletonTrace_le_physical_dyadic_affine b m a T hs hShort hf hfc hf₀ hfC
    p 0 (2 ^ (p + 1) - 2) hWindow hRest u (fun y ↦ (g y : ℂ))
    (Complex.continuous_ofReal.measurable.comp hg) hM
    (fun y ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hg₀ y)]; exact hgB y) hgEq hχ
  let R := ((m + 1 : ℕ) : ℝ) * (∫ q : LabelledEndpoints B,
    (symmetrizedAttractiveKernel B v (T.val⁻¹ - s) f q : ℂ) *
      coldAttractiveSingletonKernelTest b m v s f (fun x ↦ (g x : ℂ)) q ∂EndpointVolume B).re
  change χ ^ r * R ≤ (1 - r) * N + r * (χ * K) at hAffine
  have hPre : ENNReal.ofReal (χ ^ r) * ENNReal.ofReal R ≤ ENNReal.ofReal ((1 - r) * N + r * (χ * K)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hχ.le _)]
    exact ENNReal.ofReal_le_ofReal hAffine
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg hs.le hβ.le
  have hr₁ : r ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  rw [mul_assoc, show ENNReal.ofReal (χ ^ r) * (((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal
      ((∫ q : LabelledEndpoints B, (symmetrizedAttractiveKernel B v (T.val⁻¹ - s) f q : ℂ) *
        coldAttractiveSingletonKernelTest b m v s f (fun x ↦ (g x : ℂ)) q ∂EndpointVolume B).re)) =
      ENNReal.ofReal (χ ^ r) * ENNReal.ofReal R from by
        dsimp only [R]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]]
  exact hPre.trans (ofReal_weighted_add_le hr hr₁ hN (by
    rw [ENNReal.ofReal_mul hχ.le]
    exact mul_le_mul' le_rfl hK))

end
end BoseEinstein
