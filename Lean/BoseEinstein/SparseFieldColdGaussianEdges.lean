import BoseEinstein.SparseFieldColdPhysicalCutEdges
import BoseEinstein.SparseFieldColdNormalizedOneBody

/-! Gaussian endpoint smoothing with the exact attractive bath-to-full ratio. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ComplexConjugate ENNReal InnerProductSpace

open private exists_freeTorusHeatKernel_fixedSide_bound from BoseEinstein.OpenArmCanonicalSubperiodDiameterLoss

noncomputable section

set_option maxHeartbeats 5000000 in
/-- The physical attractive mixed endpoint integral for the free Gaussian column is
bounded by the normalized full and bath one-body diagonals and the free return. -/
theorem canonicalHardSphereAttractiveGaussianBridge_le_cutOneBody (b : Box) (m : ℕ)
    (a : {a : ℝ // 0 < a}) (T : Temperature) (p : ℕ)
    (hZA : 0 < interactionPartitionFunction (b.withParticles m) (.hardSphere a) T)
    (hZB : 0 < interactionPartitionFunction (b.withParticles (m + 1)) (.hardSphere a) T)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hfc : ∀ᵐ x ∂volume, ContinuousAt f x)
    {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) (z : Torus b.side) {χ : ℝ} (hχ : 0 < χ) :
    let A := b.withParticles m
    let B := b.withParticles (m + 1)
    let s := coldDyadicWindow T p
    let l := s / 2
    let r := s / T.val⁻¹
    let Z₀ := canonicalStaticFieldLoopMeasure A (.hardSphere a) T f 1 univ
    let Z₁ := canonicalStaticFieldLoopMeasure B (.hardSphere a) T f 1 univ
    let g (x : Torus b.side) := freeTorusHeatKernel b.side l x z
    let F := ∫⁻ x, g x * canonicalStaticFieldCutOneBodyDensity B (.hardSphere a) T f 1 x
    let G := ∫⁻ x, g x * canonicalStaticFieldCutOneBodyDensity A (.hardSphere a) T f 1 x
    ENNReal.ofReal (χ ^ r) * ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * (∫ q : LabelledEndpoints B,
      (symmetrizedAttractiveKernel B (.hardSphere a) (T.val⁻¹ - s) f q : ℂ) *
        coldAttractiveSingletonSmearedTest b m a s f (fun x ↦ (g x).toReal) q ∂EndpointVolume B).re / Z₁.toReal) ≤
      ENNReal.ofReal (1 - r) * F + ENNReal.ofReal r *
        (ENNReal.ofReal χ * ((Z₁⁻¹ * Z₀) * (freeTorusHeatKernel b.side s 0 0 + G))) := by
  intro A B s l r Z₀ Z₁ g F G
  have hl : 0 < l := half_pos (coldDyadicWindow_pos T p)
  have hShort : l + l = s := add_halves s
  let k (x : Torus b.side) := (g x).toReal
  have hk : Measurable k :=
    ((measurable_freeTorusHeatKernel b.side l).comp (measurable_id.prodMk measurable_const)).ennreal_toReal
  have hk₀ (x : Torus b.side) : 0 ≤ k x := ENNReal.toReal_nonneg
  obtain ⟨M, hM, hB⟩ := exists_freeTorusHeatKernel_fixedSide_bound b.side hl
  have hkB (x : Torus b.side) : k x ≤ M.toReal := ENNReal.toReal_mono hM (hB x z)
  have hKlp : MemLp (fun x ↦ (k x : ℂ)) 2 (volume : Measure (Torus b.side)) := by
    apply MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hk).aestronglyMeasurable M.toReal
    refine Eventually.of_forall fun x ↦ ?_
    change ‖(k x : ℂ)‖ ≤ M.toReal
    rw [Complex.norm_real, Real.norm_of_nonneg (hk₀ x)]
    exact hkB x
  let u := hKlp.toLp (fun x ↦ (k x : ℂ))
  have hU : u =ᵐ[volume] fun x ↦ (k x : ℂ) := hKlp.coeFn_toLp
  have h := canonicalHardSphereAttractiveSingletonBridge_le_cutEdges b m a T p hZA hZB hf hfc hf₀ hfC
    u hk hk₀ ENNReal.toReal_nonneg hkB hU hχ
  dsimp only at h
  have hK (x : Torus b.side) : ENNReal.ofReal (k x) = g x :=
    ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top b.side hl x z)
  have hk1 : (∫⁻ x, ENNReal.ofReal (k x)) = 1 := (freeTorusHeatColumn_mass_and_sq b.side hl z).1
  have hk2 : (∫⁻ x, ENNReal.ofReal (k x ^ 2)) = freeTorusHeatKernel b.side s 0 0 := by
    rw [(freeTorusHeatColumn_mass_and_sq b.side hl z).2, hShort]
    simp only [freeTorusHeatKernel, sub_self]
  have hfB (x : Torus b.side) : |f x| ≤ C := (abs_of_nonneg (hf₀ x)).trans_le (hfC x)
  let Cut₀ := ∫⁻ q, ENNReal.ofReal (cutFieldSum A k q.2.1.1) ∂canonicalStaticFieldLoopMeasure A (.hardSphere a) T f 1
  let Cut₁ := ∫⁻ q, ENNReal.ofReal (cutFieldSum B k q.2.1.1) ∂canonicalStaticFieldLoopMeasure B (.hardSphere a) T f 1
  have hCut₀ : Z₀⁻¹ * Cut₀ = G := by
    have h' := lintegral_canonicalStaticFieldCutField_eq_oneBodyDensity A (.hardSphere a) T hZA hf hfB 1 hk hk₀
    dsimp only at h'
    simpa only [hK] using h'
  have hCut₁ : Z₁⁻¹ * Cut₁ = F := by
    have h' := lintegral_canonicalStaticFieldCutField_eq_oneBodyDensity B (.hardSphere a) T hZB hf hfB 1 hk hk₀
    dsimp only at h'
    simpa only [hK] using h'
  have hZ₀ := staticProbeAttractiveLoopMass_pos_lt_top A (.hardSphere a) T hZA hf hf₀ hfC
  have hCut₀' : Cut₀ = Z₀ * G := by
    rw [← hCut₀, ← mul_assoc, ENNReal.mul_inv_cancel hZ₀.1.ne' hZ₀.2.ne, one_mul]
  change _ ≤ ENNReal.ofReal (1 - r) * (Z₁⁻¹ * ((∫⁻ x, ENNReal.ofReal (k x)) * Cut₁)) +
    ENNReal.ofReal r * (ENNReal.ofReal χ *
      (Z₁⁻¹ * ((∫⁻ x, ENNReal.ofReal (k x ^ 2)) * Z₀ + (∫⁻ x, ENNReal.ofReal (k x)) * Cut₀))) at h
  rw [hk1, hk2, one_mul, one_mul, hCut₁, hCut₀', mul_comm (freeTorusHeatKernel b.side s 0 0) Z₀,
    ← mul_add, ← mul_assoc] at h
  simpa only [mul_assoc] using h

end
end BoseEinstein
