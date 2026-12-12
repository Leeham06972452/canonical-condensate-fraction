import BoseEinstein.SparseFieldBoundedColdEndpointMoment
import BoseEinstein.SparseFieldColdRawSingletonProduct
import BoseEinstein.SparseFieldColdPhysicalAffine
import BoseEinstein.SparseFieldColdGaussianDensity

/-! The physical heat-packet endpoint bound for bounded repulsion. -/
namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

open private coldDyadicWindow_complement from BoseEinstein.SparseFieldColdPhysicalAffine
open private ofReal_weighted_add_le from BoseEinstein.CanonicalColdSingletonAffineHeat
open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 3800000 in
/-- The actual bounded attractive singleton heat-packet trace has its
thermal endpoint masses on the two neighboring physical sector laws. -/
theorem boundedColdPhysicalHeatPacketTrace_le_affine
    (b : Box) (m : ℕ) (a : BoundedRepulsion) (T : Temperature) (p : ℕ) (hL : 1 ≤ b.side.val)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (x : Torus b.side) {χ : ℝ} (hχ : 0 < χ) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let s := coldDyadicWindow T p
    let l := s / 2
    let r := s / T.val⁻¹
    let g (y : Torus b.side) := ((freeTorusHeatKernel b.side l x y).toReal : ℂ)
    let ZA := canonicalStaticFieldLoopMeasure A (.bounded a) T f 1 univ
    let ZB := canonicalStaticFieldLoopMeasure B (.bounded a) T f 1 univ
    let dA := canonicalStaticFieldCutOneBodyDensity A (.bounded a) T f 1
    let dB := canonicalStaticFieldCutOneBodyDensity B (.bounded a) T f 1
    ENNReal.ofReal (χ ^ r) * ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((∫ q : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.bounded a) (T.val⁻¹ - s) f q : ℂ) *
        coldAttractiveSingletonKernelTest b m (.bounded a) s f g q ∂EndpointVolume B).re) ≤
      ENNReal.ofReal (1 - r) * (ZB * ∫⁻ y, freeTorusHeatKernel b.side l x y * dB y) +
        ENNReal.ofReal r * (ENNReal.ofReal χ * (ZA *
          (freeTorusHeatKernel b.side s x x + ∫⁻ y, freeTorusHeatKernel b.side l x y * dA y))) := by
  intro A B s l r g ZA ZB dA dB
  let v := Interaction.bounded a
  let G (y : Torus b.side) := (freeTorusHeatKernel b.side l x y).toReal
  have hs : 0 < s := coldDyadicWindow_pos T p
  have hl : 0 < l := half_pos hs
  have hShort : s < T.val⁻¹ := coldDyadicWindow_lt_period T p
  have hl_s : l + l = s := by dsimp only [l]; ring
  let u := freeHeatPacket b.side hl hL x
  have hEq : u =ᵐ[volume] fun y ↦ (G y : ℂ) := freeHeatPacket_ae b.side hl hL x
  have hG : Measurable G := ((measurable_freeTorusHeatKernel b.side l).comp
    (measurable_const.prodMk measurable_id)).ennreal_toReal
  have hG₀ (y : Torus b.side) : 0 ≤ G y := ENNReal.toReal_nonneg
  have hGENN (y : Torus b.side) : ENNReal.ofReal (G y) = freeTorusHeatKernel b.side l x y :=
    ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top b.side hl _ _)
  obtain ⟨M, hM, hGM⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hl
  have hGB (y : Torus b.side) : G y ≤ M.toReal := ENNReal.toReal_mono hM (hGM _ _)
  have hGInt : Integrable G := Integrable.of_bound hG.aestronglyMeasurable M.toReal
    (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hG₀ y)]; exact hGB y)
  have hMass : (∫⁻ y, ENNReal.ofReal (G y)) = 1 := by
    simp_rw [hGENN]
    exact lintegral_freeTorusHeatKernel_right b.side hl x
  have hMassReal : (∫ y, G y) ≤ 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hGInt (Eventually.of_forall hG₀)
    rw [hMass, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h.le
  have hRingInt : Integrable (fun y ↦ G y ^ 2) := Integrable.of_bound
    (hG.pow_const 2).aestronglyMeasurable (M.toReal ^ 2)
    (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hG₀ y) (hGB y) 2)
  have hRing : ENNReal.ofReal (∫ y, G y ^ 2) = freeTorusHeatKernel b.side s x x := by
    rw [ofReal_integral_eq_lintegral_ofReal hRingInt (Eventually.of_forall fun y ↦ sq_nonneg _), ← hl_s,
      ← lintegral_freeTorusHeatKernel_convolution b.side hl hl x x]
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_pow (hG₀ y), hGENN, pow_two, freeTorusHeatKernel_symm b.side l y x]
  let U := boundedColdAttractiveSpectrum A a T hf hfc hf₀ hfC
  let V := boundedColdAttractiveSpectrum B a T hf hfc hf₀ hfC
  let E (i : U.Index) := U.energy i - C * A.particles
  let F (j : V.Index) := V.energy j - C * B.particles
  let _ : CompleteSpace (BosonicL2 A) := (isClosed_bosonicSubmodule A).isComplete.completeSpace_coe
  let _ : CompleteSpace (BosonicL2 B) := (isClosed_bosonicSubmodule B).isComplete.completeSpace_coe
  let D := boundedColdSmearedAnnihilationProduct b m 1 (fun _ ↦ u)
  let N := ∑' j, boltzmannWeight F T j * ‖D (V.basis j)‖ ^ 2
  let K := ∑' i, boltzmannWeight E T i * ‖D.adjoint (U.basis i)‖ ^ 2
  have hN := boundedColdAttractiveNormalMoment_le b m a T hf hfc hf₀ hfC u hG hG₀
    ENNReal.toReal_nonneg hGB hEq hMass.le
  have hK := boundedColdAttractiveAntiNormalMoment_le b m a T hf hfc hf₀ hfC u hG hG₀
    ENNReal.toReal_nonneg hGB hEq hMassReal
  change ENNReal.ofReal N ≤ ZB * ∫⁻ y, ENNReal.ofReal (G y) * dB y at hN
  change ENNReal.ofReal K ≤ ZA * (ENNReal.ofReal (∫ y, G y ^ 2) +
    ∫⁻ y, ENNReal.ofReal (G y) * dA y) at hK
  simp_rw [hGENN] at hN hK
  rw [hRing] at hK
  have hH : s = ((0 : ℕ) + 1 : ℝ) * (T.val⁻¹ / 2 * (1 / 2 : ℝ) ^ p) := by simp [s, coldDyadicWindow]
  have hRest := (coldDyadicWindow_complement T p).symm
  have hAffine := boundedColdAttractiveSingletonTrace_le_physical_dyadic_affine b m a T hs hShort hf hfc hf₀ hfC
    p 0 (2 ^ (p + 1) - 2) hH hRest u (fun y ↦ (G y : ℂ))
      (Complex.continuous_ofReal.measurable.comp hG) ENNReal.toReal_nonneg
      (fun y ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hG₀ y)]; exact hGB y) hEq hχ
  let R := ((m + 1 : ℕ) : ℝ) * (∫ q : LabelledEndpoints B,
    (symmetrizedAttractiveKernel B v (T.val⁻¹ - s) f q : ℂ) *
      coldAttractiveSingletonKernelTest b m v s f g q ∂EndpointVolume B).re
  change χ ^ r * R ≤ (1 - r) * N + r * (χ * K) at hAffine
  have hPre : ENNReal.ofReal (χ ^ r) * ENNReal.ofReal R ≤ ENNReal.ofReal ((1 - r) * N + r * (χ * K)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hχ.le _)]
    exact ENNReal.ofReal_le_ofReal hAffine
  have hβ : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hr : 0 ≤ r := div_nonneg hs.le hβ.le
  have hr₁ : r ≤ 1 := (div_le_one₀ hβ).mpr hShort.le
  rw [mul_assoc, show ENNReal.ofReal (χ ^ r) * (((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal
      ((∫ q : LabelledEndpoints B, (symmetrizedAttractiveKernel B v (T.val⁻¹ - s) f q : ℂ) *
        coldAttractiveSingletonKernelTest b m v s f g q ∂EndpointVolume B).re)) =
        ENNReal.ofReal (χ ^ r) * ENNReal.ofReal R from by
        dsimp only [R]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]]
  exact hPre.trans (ofReal_weighted_add_le hr hr₁ hN (by
    rw [ENNReal.ofReal_mul hχ.le]
    exact mul_le_mul' le_rfl hK))

set_option maxHeartbeats 2600000 in
/-- The bounded tilted cut density is controlled by its two physical
neighboring heat-packet endpoint convolutions at the dyadic duration. -/
theorem ae_boundedColdAttractiveCutOneBodyDensity_le_shifted_gaussian
    (b : Box) (m : ℕ) (a : BoundedRepulsion) (T : Temperature) (p : ℕ) (hL : 1 ≤ b.side.val)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hHeat : ∀ x y, wholePeriodOneParticleFieldKernel b.side (coldDyadicWindow T p / 2)
      (fun z ↦ -f z) (x, y) ≤ c * freeTorusHeatKernel b.side (coldDyadicWindow T p / 2) x y)
    {χ : ℝ} (hχ : 0 < χ) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let s := coldDyadicWindow T p
    let l := s / 2
    let r := s / T.val⁻¹
    let ZA := canonicalStaticFieldLoopMeasure A (.bounded a) T f 1 univ
    let ZB := canonicalStaticFieldLoopMeasure B (.bounded a) T f 1 univ
    let dA := canonicalStaticFieldCutOneBodyDensity A (.bounded a) T f 1
    let dB := canonicalStaticFieldCutOneBodyDensity B (.bounded a) T f 1
    ∀ᵐ x : Torus b.side ∂volume,
      ENNReal.ofReal (χ ^ r) * dB x ≤
        (c * c) * (ENNReal.ofReal (1 - r) * (∫⁻ y, freeTorusHeatKernel b.side l x y * dB y) +
          ENNReal.ofReal r * (ENNReal.ofReal χ * ((ZB⁻¹ * ZA) *
            (freeTorusHeatKernel b.side s x x + ∫⁻ y, freeTorusHeatKernel b.side l x y * dA y)))) := by
  intro A B s l r ZA ZB dA dB
  let v := Interaction.bounded a
  let split : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
  have hs : 0 < s := coldDyadicWindow_pos T p
  have hl : 0 < l := half_pos hs
  have hShort : l < T.val⁻¹ / 2 := div_lt_div_of_pos_right (coldDyadicWindow_lt_period T p) (by norm_num)
  have hTime : l + l = s := add_halves s
  have hF (x : Torus b.side) : |(-f x)| ≤ C := by
    rw [abs_neg, abs_of_nonneg (hf₀ x)]
    exact hfC x
  have hBound := ae_canonicalStaticFieldCutOneBodyDensity_le_coldPairing B v T
    (boundedPartitionFunction_pos B a T) split hl hShort hf.neg hF c hc hHeat
  have hZB : 0 < ZB ∧ ZB < ∞ :=
    staticProbeAttractiveLoopMass_pos_lt_top B v T (boundedPartitionFunction_pos B a T) hf hf₀ hfC
  filter_upwards [hBound] with x hx
  let H := staticFieldColdOneBodyPairing B v T split l (fun y ↦ -f y) x
  let N := ∫⁻ y, freeTorusHeatKernel b.side l x y * dB y
  let K := freeTorusHeatKernel b.side s x x + ∫⁻ y, freeTorusHeatKernel b.side l x y * dA y
  let n : ℝ≥0∞ := (m + 1 : ℕ)
  have hH := staticFieldColdOneBodyPairing_neg_eq_rawSingletonProduct b m v T hl hShort hf hf₀ hfC x
  change H = ENNReal.ofReal ((∫ q : LabelledEndpoints B,
    (symmetrizedAttractiveKernel B v (T.val⁻¹ - (l + l)) f q : ℂ) *
      coldAttractiveSingletonKernelTest b m v (l + l) f
        (fun y ↦ ((freeTorusHeatKernel b.side l x y).toReal : ℂ)) q ∂EndpointVolume B).re) at hH
  rw [hTime] at hH
  have hAffine := boundedColdPhysicalHeatPacketTrace_le_affine b m a T p hL hf hfc hf₀ hfC x hχ
  dsimp only at hAffine
  rw [← hH] at hAffine
  change ENNReal.ofReal (χ ^ r) * n * H ≤
    ENNReal.ofReal (1 - r) * (ZB * N) + ENNReal.ofReal r * (ENNReal.ofReal χ * (ZA * K)) at hAffine
  change canonicalStaticFieldCutOneBodyDensity B v T (fun y ↦ -f y) (-1) x ≤
    n * (canonicalStaticFieldLoopMeasure B v T (fun y ↦ -f y) (-1) univ)⁻¹ * (c * c) * H at hx
  rw [canonicalStaticFieldCutOneBodyDensity_neg_eq_attractive,
    canonicalStaticFieldLoopMeasure_neg_eq_attractive] at hx
  change dB x ≤ n * ZB⁻¹ * (c * c) * H at hx
  have h₁ := mul_le_mul' le_rfl hx (a := ENNReal.ofReal (χ ^ r))
  have h₂ := mul_le_mul' (a := (c * c) * ZB⁻¹) le_rfl hAffine
  have hJoin : ENNReal.ofReal (χ ^ r) * (n * ZB⁻¹ * (c * c) * H) =
      (c * c) * ZB⁻¹ * (ENNReal.ofReal (χ ^ r) * n * H) := by ac_rfl
  rw [hJoin] at h₁
  refine (h₁.trans h₂).trans_eq ?_
  rw [mul_assoc (c * c)]
  congr 1
  rw [mul_add]
  congr 1
  · rw [show ZB⁻¹ * (ENNReal.ofReal (1 - r) * (ZB * N)) =
        ENNReal.ofReal (1 - r) * ((ZB⁻¹ * ZB) * N) by ac_rfl,
      ENNReal.inv_mul_cancel hZB.1.ne' hZB.2.ne, one_mul]
  · change ZB⁻¹ * (ENNReal.ofReal r * (ENNReal.ofReal χ * (ZA * K))) =
      ENNReal.ofReal r * (ENNReal.ofReal χ * ((ZB⁻¹ * ZA) * K))
    ac_rfl

end
end BoseEinstein
