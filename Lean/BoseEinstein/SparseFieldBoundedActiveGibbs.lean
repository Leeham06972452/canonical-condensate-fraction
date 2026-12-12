import BoseEinstein.StaticProbeBoundedGibbsState
import BoseEinstein.SparseFieldActiveTiltedGibbs
import BoseEinstein.StaticProbeBoundedAttractiveVariational

/-! Exact attractive and repulsive active Gibbs trials for bounded repulsion. -/
namespace BoseEinstein

open MeasureTheory Filter Set GoodSiteRouting
open scoped Topology ENNReal

open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity
open private staticFieldHalfOccupation_complement from BoseEinstein.StaticProbeAttractiveVariational

noncomputable section

set_option maxHeartbeats 1100000 in
/-- For a repulsively tilted sector the path excess is the exact physical
Gibbs-state excess, and bounded symmetric cut observations agree in both
representations. -/
theorem exists_staticFieldSectorBoundedRepulsiveGibbsTrial (b : Box) (p : BoundedRepulsion) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hCont : ∀ᵐ x ∂volume, ContinuousAt f x)
    (hf₀ : ∀ x, 0 ≤ f x) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {s : ℝ} (hs : 0 ≤ s) (μ : ℝ) (j : Fin (b.particles + 1))
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) (.bounded p) T) :
    ∃ U : SectorSpectralTrial (b.withParticles j) (.bounded p),
      staticFieldSectorExcess b (.bounded p) T f (-s) μ j =
        U.energy - T.val * U.entropy - canonicalFreeEnergy b (.bounded p) T + μ * ((b.particles : ℝ) - j.val) ∧
      ∀ {G : Configuration (b.withParticles j) → ℝ}, Measurable G → (∀ X, 0 ≤ G X) →
        ∀ {L : ℝ}, (∀ X, G X ≤ L) →
        (∀ (σ : Equiv.Perm (Fin (b.withParticles j).particles)) X,
          G (relabelConfiguration (b.withParticles j) σ X) = G X) →
      HasSum (fun i ↦ U.weight i * ∫ X, G X * ‖(formEmbedding (b.withParticles j) (.bounded p) (U.state i)).val X‖ ^ 2)
        (∫ p, G p.2.1.1 ∂canonicalStaticFieldTiltedLaw (b.withParticles j) (.bounded p) T f (-s)) := by
  let B := b.withParticles j
  let w (x : Torus B.side) := s * f x
  have hw : Measurable w := hf.const_mul s
  have hWCont : ∀ᵐ x ∂volume, ContinuousAt w x := hCont.mono (fun _ h ↦ continuousAt_const.mul h)
  have hw₀ (x : Torus B.side) : 0 ≤ w x := mul_nonneg hs (hf₀ x)
  have hWC (x : Torus B.side) : |w x| ≤ s * C := by
    change |s * f x| ≤ s * C
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hC x) hs
  let U := staticProbeBoundedPhysicalGibbsTrial B p T hZj hw hWCont hw₀ hWC
  have hLaw := canonicalStaticFieldTiltedLaw_repulsive_scale B (.bounded p) T hZj hf hC s
  have hMass := canonicalStaticFieldLoopMeasure_scale B (.bounded p) T f (-s)
  rw [neg_neg] at hMass
  refine ⟨U, ?_, ?_⟩
  · have hGibbs := staticProbeBoundedPhysicalGibbsTrial_exact_freeEnergy B p T hZj hw hWCont hw₀ hWC
    have hCut := canonicalStaticFieldTiltedOccupation_eq_cut B (.bounded p) T hw hWC hZj (-1)
    have hWork : canonicalStaticFieldCutOccupation B (.bounded p) T w (-1) =
        s * canonicalStaticFieldCutOccupation B (.bounded p) T f (-s) := by
      unfold canonicalStaticFieldCutOccupation
      change (∫ p, ∑ i, s * f (p.2.1.1 i) ∂canonicalStaticFieldTiltedLaw B (.bounded p) T w (-1)) = _
      rw [hLaw]
      simp_rw [← Finset.mul_sum, integral_const_mul]
    change U.energy - T.val * U.entropy + canonicalStaticFieldTiltedOccupation B (.bounded p) T w (-1) = _ at hGibbs
    rw [hCut, hWork, hMass] at hGibbs
    refine staticFieldSectorExcess_eq_spectralTrial b (.bounded p) T hf hC (-s) μ j U hZj
      (canonicalStaticFieldTiltedOccupation_eq_cut B (.bounded p) T hf hC hZj (-s)) ?_
    simpa only [neg_mul, sub_neg_eq_add] using hGibbs
  · intro G hG hG₀ L hL hSym
    rw [← hLaw]
    exact staticProbeBoundedPhysicalGibbsTrial_cut_hasSum B p T hZj hw hWCont hw₀ hWC hG hG₀ hL hSym

/-- The active quarter-cell Gibbs trial has the exact cut law and the sharp
surface-scale excess bound supplied by the reference sector. -/
theorem exists_activeQuarterProbeBoundedPhysicalGibbsTrial (b : Box) (p : BoundedRepulsion) (T : Temperature)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : ℝ) (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b (.bounded p) T)
    (hSupport : canonicalFreeEnergy b (.bounded p) T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) (.bounded p) T) :
    let radius := torusMeshWidth b.side m
    let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
    let f := inner.indicator (fun _ ↦ (1 : ℝ))
    let s := ε / radius ^ 2
    staticFieldMaxSectorRatio b (.bounded p) T f (-s) μ = staticFieldSectorRatio b (.bounded p) T f (-s) μ j →
    ∃ U : SectorSpectralTrial (b.withParticles j) (.bounded p),
      U.energy - T.val * U.entropy - canonicalFreeEnergy b (.bounded p) T + μ * ((b.particles : ℝ) - j.val) ∈
        Icc 0 (ε * b.density * (S.card : ℝ) * radius / 64) ∧
      ∀ {G : Configuration (b.withParticles j) → ℝ}, Measurable G → (∀ X, 0 ≤ G X) →
        ∀ {L : ℝ}, (∀ X, G X ≤ L) →
        (∀ (σ : Equiv.Perm (Fin (b.withParticles j).particles)) X,
          G (relabelConfiguration (b.withParticles j) σ X) = G X) →
      HasSum (fun i ↦ U.weight i * ∫ X, G X * ‖(formEmbedding (b.withParticles j) (.bounded p) (U.state i)).val X‖ ^ 2)
        (∫ p, G p.2.1.1 ∂canonicalStaticFieldTiltedLaw (b.withParticles j) (.bounded p) T f (-s)) := by
  intro radius inner f s hActive
  have hInner : MeasurableSet inner := measurableSet_coldProbeHalfRegion _ _ _ _
  have hf : Measurable f := measurable_const.indicator hInner
  have hf₀ (x : Torus b.side) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hC (x : Torus b.side) : |f x| ≤ 1 := by
    change |inner.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1
    by_cases hx : x ∈ inner <;> simp [hx]
  have hCont : ∀ᵐ x ∂volume, ContinuousAt f x := ae_continuousAt_coldProbeHalfRegionIndicator b.side S
    (torusMeshCenter b.side) (radius / 4) 1
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b (.bounded p) T (f := f) (-s) μ j
    (hActive ▸ staticFieldMaxSectorRatio_pos b (.bounded p) T hf hC (-s) μ hZ)
  obtain ⟨U, hExact, hLaw⟩ := exists_staticFieldSectorBoundedRepulsiveGibbsTrial b p T hf hCont hf₀ hC
    (div_nonneg hε (sq_nonneg radius)) μ j hZj
  have hE := staticFieldSectorExcess_active_quarterCells_le b (.bounded p) T hm S hε μ j hZ hSupport hActive
  refine ⟨U, ?_, hLaw⟩
  rwa [← hExact]
set_option maxHeartbeats 1200000 in
/-- The attractive tilt is realized by the Gibbs trial for the complementary
nonnegative potential. The excess and all symmetric bounded cut tests agree
with the original attractive path law. -/
theorem exists_staticFieldSectorBoundedAttractiveGibbsTrial (b : Box) (p : BoundedRepulsion)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    (hCont : ∀ᵐ x ∂volume, ContinuousAt f x) (hf₀ : ∀ x, 0 ≤ f x)
    {C : ℝ} (hfC : ∀ x, f x ≤ C) (μ : ℝ) (j : Fin (b.particles + 1))
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) (.bounded p) T) :
    ∃ U : SectorSpectralTrial (b.withParticles j) (.bounded p),
      staticFieldSectorExcess b (.bounded p) T f 1 μ j =
        U.energy - T.val * U.entropy - canonicalFreeEnergy b (.bounded p) T +
          μ * ((b.particles : ℝ) - j.val) ∧
      ∀ {G : Configuration (b.withParticles j) → ℝ}, Measurable G → (∀ X, 0 ≤ G X) →
        ∀ {L : ℝ}, (∀ X, G X ≤ L) →
        (∀ (σ : Equiv.Perm (Fin (b.withParticles j).particles)) X,
          G (relabelConfiguration (b.withParticles j) σ X) = G X) →
      HasSum (fun i ↦ U.weight i * ∫ X, G X *
        ‖(formEmbedding (b.withParticles j) (.bounded p) (U.state i)).val X‖ ^ 2)
        (∫ p, G p.2.1.1 ∂canonicalStaticFieldTiltedLaw (b.withParticles j) (.bounded p) T f 1) := by
  let B := b.withParticles j
  let v := Interaction.bounded p
  let w (x : Torus b.side) := C - f x
  have hw : Measurable w := measurable_const.sub hf
  have hwc : ∀ᵐ x ∂volume, ContinuousAt w x := hCont.mono fun _ hx ↦ continuousAt_const.sub hx
  have hw₀ (x : Torus b.side) : 0 ≤ w x := sub_nonneg.mpr (hfC x)
  have hwC (x : Torus b.side) : |w x| ≤ C := by
    rw [abs_of_nonneg (hw₀ x)]
    exact sub_le_self _ (hf₀ x)
  obtain ⟨U, hE, hTests⟩ := exists_staticFieldSectorBoundedRepulsiveGibbsTrial b p T hw hwc hw₀ hwC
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
theorem exists_activeAttractiveFieldBoundedGibbsTrial_of_doubledPressure (b : Box)
    (p : BoundedRepulsion) (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f)
    (hCont : ∀ᵐ x ∂volume, ContinuousAt f x) (hf₀ : ∀ x, 0 ≤ f x)
    {C : ℝ} (hfC : ∀ x, f x ≤ C) (μ : ℝ) (j : Fin (b.particles + 1))
    (hZ : 0 < interactionPartitionFunction b (.bounded p) T)
    (hActive : staticFieldMaxSectorRatio b (.bounded p) T f 1 μ =
      staticFieldSectorRatio b (.bounded p) T f 1 μ j)
    (hSupport : canonicalFreeEnergy b (.bounded p) T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) (.bounded p) T) :
    let v := Interaction.bounded p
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
  obtain ⟨U, hE, hLaw⟩ := exists_staticFieldSectorBoundedAttractiveGibbsTrial b p T hf hCont hf₀ hfC μ j hZj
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
    have h2 := U.staticCutMoment_le_boundedAttractivePressure T hg hgc hg₀ hgC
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

