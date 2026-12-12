import BoseEinstein.SparseFieldActiveGibbsState
import BoseEinstein.StaticProbeAttractiveVariational

/-! The physical active Gibbs trial at an attractive static field. -/
namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal Topology

open private staticFieldHalfOccupation_complement from BoseEinstein.StaticProbeAttractiveVariational

noncomputable section

/-- A fixed-number spatially constant energy shift cancels from the
normalized tilted path law. -/
theorem canonicalStaticFieldTiltedLaw_complement (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C) :
    canonicalStaticFieldTiltedLaw b v T (fun x ↦ C - f x) (-1) =
      canonicalStaticFieldTiltedLaw b v T f 1 := by
  let μ := canonicalLoopMeasure b v T
  let A := canonicalStaticFieldOccupation b T f
  let W := canonicalStaticFieldOccupation b T (fun x ↦ C - f x)
  let c := Real.exp (-(C * b.particles) / T.val)
  have hW (p : CanonicalLoopSample b) : W p = C * b.particles - A p := by
    simp only [W, A, canonicalStaticFieldOccupation,
      staticFieldHalfOccupation_complement b hf hf₀ hfC]
    ring
  have hExp (p : CanonicalLoopSample b) :
      Real.exp (-1 / T.val * W p) = c * Real.exp (1 / T.val * A p) := by
    rw [hW]
    dsimp only [c]
    rw [← Real.exp_add]
    congr 1
    ring
  have hRatio : staticFieldPartitionRatio μ W (-1 / T.val) =
      c * staticFieldPartitionRatio μ A (1 / T.val) := by
    simp only [staticFieldPartitionRatio, hExp, integral_const_mul]
  change staticFieldTiltedLaw μ W (-1 / T.val) = staticFieldTiltedLaw μ A (1 / T.val)
  unfold staticFieldTiltedLaw
  congr 1
  funext p
  rw [hExp, hRatio, mul_div_mul_left _ _ (Real.exp_pos _).ne']

set_option maxHeartbeats 1200000 in
/-- The attractive tilt is realized by the Gibbs trial for the complementary
nonnegative potential. The excess and all symmetric bounded cut tests agree
with the original attractive path law. -/
theorem exists_staticFieldSectorAttractiveGibbsTrial (b : Box) (a : SideLength)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    (hCont : ∀ᵐ x ∂volume, ContinuousAt f x) (hf₀ : ∀ x, 0 ≤ f x)
    {C : ℝ} (hfC : ∀ x, f x ≤ C) (μ : ℝ) (j : Fin (b.particles + 1))
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T) :
    ∃ U : SectorSpectralTrial (b.withParticles j) (.hardSphere a),
      staticFieldSectorExcess b (.hardSphere a) T f 1 μ j =
        U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T +
          μ * ((b.particles : ℝ) - j.val) ∧
      ∀ {G : Configuration (b.withParticles j) → ℝ}, Measurable G → (∀ X, 0 ≤ G X) →
        ∀ {L : ℝ}, (∀ X, G X ≤ L) →
        (∀ (σ : Equiv.Perm (Fin (b.withParticles j).particles)) X,
          G (relabelConfiguration (b.withParticles j) σ X) = G X) →
      HasSum (fun i ↦ U.weight i * ∫ X, G X *
        ‖(formEmbedding (b.withParticles j) (.hardSphere a) (U.state i)).val X‖ ^ 2)
        (∫ p, G p.2.1.1 ∂canonicalStaticFieldTiltedLaw (b.withParticles j) (.hardSphere a) T f 1) := by
  let B := b.withParticles j
  let v := Interaction.hardSphere a
  let w (x : Torus b.side) := C - f x
  have hw : Measurable w := measurable_const.sub hf
  have hwc : ∀ᵐ x ∂volume, ContinuousAt w x := hCont.mono fun _ hx ↦ continuousAt_const.sub hx
  have hw₀ (x : Torus b.side) : 0 ≤ w x := sub_nonneg.mpr (hfC x)
  have hwC (x : Torus b.side) : |w x| ≤ C := by
    rw [abs_of_nonneg (hw₀ x)]
    exact sub_le_self _ (hf₀ x)
  obtain ⟨U, hE, hTests⟩ := exists_staticFieldSectorRepulsiveGibbsTrial b a T hw hwc hw₀ hwC
    zero_le_one μ j hZj
  have hLaw : canonicalStaticFieldTiltedLaw B v T w (-1) =
      canonicalStaticFieldTiltedLaw B v T f 1 :=
    canonicalStaticFieldTiltedLaw_complement B v T hf hf₀ hfC
  refine ⟨U, ?_, ?_⟩
  · rw [← hE]
    have hOcc (p : CanonicalLoopSample B) :
        canonicalStaticFieldOccupation B T w p = C * B.particles - canonicalStaticFieldOccupation B T f p := by
      have hHalf := staticFieldHalfOccupation_complement B (f := f) hf hf₀ hfC
      unfold canonicalStaticFieldOccupation
      rw [show w = (fun x : Torus B.side ↦ C - f x) from rfl, hHalf, hHalf]
      ring
    have hfAbs (x : Torus B.side) : |f x| ≤ C := (abs_of_nonneg (hf₀ x)).trans_le (hfC x)
    let η := canonicalStaticFieldTiltedLaw B v T f 1
    let _ := isProbabilityMeasure_canonicalLoopMeasure B v T hZj
    let _ : IsProbabilityMeasure η := isProbabilityMeasure_staticFieldTiltedLaw
      (canonicalLoopMeasure B v T) (measurable_canonicalStaticFieldOccupation B T hf)
      (abs_canonicalStaticFieldOccupation_le B T hfAbs) (1 / T.val)
    have hInt : Integrable (canonicalStaticFieldOccupation B T f) η :=
      memLp_one_iff_integrable.mp (MemLp.of_bound
        (measurable_canonicalStaticFieldOccupation B T hf).aestronglyMeasurable ((B.particles : ℝ) * C)
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs] using abs_canonicalStaticFieldOccupation_le B T hfAbs p))
    have hMean : canonicalStaticFieldTiltedOccupation B v T w (-1) =
        C * B.particles - canonicalStaticFieldTiltedOccupation B v T f 1 := by
      unfold canonicalStaticFieldTiltedOccupation
      rw [hLaw]
      simp_rw [hOcc]
      rw [integral_sub (integrable_const _) hInt, integral_const, probReal_univ, one_smul]
    have hPressure := canonicalStaticFieldPressure_complement B v T hZj hf hf₀ hfC
    change _ = staticFieldSectorExcess b v T w (-1) μ j
    unfold staticFieldSectorExcess
    rw [hMean, hPressure]
    ring
  · intro G hG hG₀ L hL hSym
    rw [← hLaw]
    exact hTests hG hG₀ hL hSym

set_option maxHeartbeats 1600000 in
/-- The pressure at twice the attractive field bounds the true untilted
free-energy excess of the active Gibbs trial. The bound uses the pressure
curvature at the same finite-volume reference sector. -/
theorem exists_activeAttractiveFieldGibbsTrial_of_doubledPressure (b : Box)
    (a : SideLength) (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    (hCont : ∀ᵐ x ∂volume, ContinuousAt f x) (hf₀ : ∀ x, 0 ≤ f x)
    {C : ℝ} (hfC : ∀ x, f x ≤ C) (μ : ℝ) (j : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hActive : staticFieldMaxSectorRatio b (.hardSphere a) T f 1 μ =
      staticFieldSectorRatio b (.hardSphere a) T f 1 μ j)
    (hSupport : canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) :
    let v := Interaction.hardSphere a
    let pressure := T.val * Real.log (staticFieldMaxSectorRatio b v T f 1 μ)
    let doublePressure := T.val * Real.log
      (staticFieldMaxSectorRatio b v T (fun x ↦ 2 * f x) 1 μ)
    ∃ U : SectorSpectralTrial (b.withParticles j) v,
      U.energy - T.val * U.entropy - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val) ∈
        Icc 0 (doublePressure - 2 * pressure) ∧
      0 ≤ pressure ∧
      ∀ {G : Configuration (b.withParticles j) → ℝ}, Measurable G → (∀ X, 0 ≤ G X) →
        ∀ {L : ℝ}, (∀ X, G X ≤ L) →
        (∀ (σ : Equiv.Perm (Fin (b.withParticles j).particles)) X,
          G (relabelConfiguration (b.withParticles j) σ X) = G X) →
      HasSum (fun i ↦ U.weight i * ∫ X, G X *
        ‖(formEmbedding (b.withParticles j) v (U.state i)).val X‖ ^ 2)
        (∫ p, G p.2.1.1 ∂canonicalStaticFieldTiltedLaw (b.withParticles j) v T f 1) := by
  intro v pressure doublePressure
  let B := b.withParticles j
  have hAbs (x : Torus b.side) : |f x| ≤ C := (abs_of_nonneg (hf₀ x)).trans_le (hfC x)
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b v T
    (f := f) 1 μ j (hActive ▸ staticFieldMaxSectorRatio_pos b v T hf hAbs 1 μ hZ)
  obtain ⟨U, hE, hLaw⟩ := exists_staticFieldSectorAttractiveGibbsTrial b a T hf hCont hf₀ hfC μ j hZj
  have hLog := neg_log_staticFieldMaxSectorRatio_le_reference b v T hf hAbs 1 μ hZ
  have hP₀ : 0 ≤ pressure := by
    have hOcc : 0 ≤ ∫ p, canonicalStaticFieldOccupation b T f p ∂canonicalLoopMeasure b v T :=
      integral_nonneg (canonicalStaticFieldOccupation_nonneg b T hf₀)
    change -T.val * Real.log (staticFieldMaxSectorRatio b v T f 1 μ) ≤ _ at hLog
    dsimp only [pressure]
    linarith only [hLog, hOcc]
  refine ⟨U, ⟨?_, ?_⟩, hP₀, hLaw⟩
  · rw [← hE]
    exact staticFieldSectorExcess_nonneg b v T hf hAbs 1 μ j hZj hSupport
  · let M := canonicalStaticFieldTiltedOccupation B v T f 1
    have hOrder := staticFieldSectorExcess_eq_log b v T hf hAbs 1 μ j hZ hZj
    rw [staticFieldSectorWeight_eq_one_of_active b v T hf hAbs 1 μ j hZ hActive, mul_one, one_mul, hE] at hOrder
    have hExact :
        U.energy - T.val * U.entropy - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val) =
          -pressure + M := by simpa only [pressure, M, neg_mul] using hOrder
    have hG₀ (X : Configuration B) : 0 ≤ cutFieldSum B f X := Finset.sum_nonneg fun i _ ↦ hf₀ (X i)
    have hGC (X : Configuration B) : cutFieldSum B f X ≤ (B.particles : ℝ) * C :=
      (Finset.sum_le_sum fun i _ ↦ hfC (X i)).trans_eq (by simp)
    have hGsym (σ : Equiv.Perm (Fin B.particles)) (X : Configuration B) :
        cutFieldSum B f (relabelConfiguration B σ X) = cutFieldSum B f X := by
      unfold cutFieldSum
      simpa only [relabelConfiguration_apply] using Equiv.sum_comp σ (fun i ↦ f (X i))
    have hM : U.staticCutMoment f = M := by
      unfold SectorSpectralTrial.staticCutMoment
      rw [(hLaw (measurable_cutFieldSum B hf) hG₀ hGC hGsym).tsum_eq,
        show (∫ p, cutFieldSum B f p.2.1.1 ∂canonicalStaticFieldTiltedLaw B v T f 1) =
          canonicalStaticFieldCutOccupation B v T f 1 from rfl,
        ← canonicalStaticFieldTiltedOccupation_eq_cut B v T hf hAbs hZj 1]
    let g (x : Torus b.side) := 2 * f x
    have hg : Measurable g := hf.const_mul _
    have hgc : ∀ᵐ x ∂volume, ContinuousAt g x := hCont.mono fun _ hx ↦ continuousAt_const.mul hx
    have hg₀ (x : Torus b.side) : 0 ≤ g x := mul_nonneg (by norm_num) (hf₀ x)
    have hgC (x : Torus b.side) : g x ≤ 2 * C := mul_le_mul_of_nonneg_left (hfC x) (by norm_num)
    have hgAbs (x : Torus b.side) : |g x| ≤ 2 * C := (abs_of_nonneg (hg₀ x)).trans_le (hgC x)
    have h2 := U.staticCutMoment_le_attractivePressure T hg hgc hg₀ hgC
    change U.staticCutMoment (fun x ↦ 2 * f x) ≤ _ at h2
    rw [U.staticCutMoment_const_mul, hM] at h2
    have hUpper := mul_le_mul_of_nonneg_left
      (Real.log_le_log (staticFieldSectorRatio_pos b v T hg hgAbs 1 μ j hZ hZj)
        (staticFieldSectorRatio_le_max b v T g 1 μ j)) T.property.le
    rw [staticFieldSectorRatio_log b v T hg hgAbs 1 μ j hZ hZj] at hUpper
    change canonicalStaticFieldPressure B v T g 1 -
      (canonicalFreeEnergy B v T - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val)) ≤
      doublePressure at hUpper
    change U.energy - T.val * U.entropy - canonicalFreeEnergy b v T + μ * ((b.particles : ℝ) - j.val) ≤ _
    linarith only [h2, hUpper, hExact]

end
end BoseEinstein
