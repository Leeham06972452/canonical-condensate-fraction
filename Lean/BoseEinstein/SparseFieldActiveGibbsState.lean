import BoseEinstein.StaticProbeGibbsState
import BoseEinstein.SparseFieldActiveSectorExcess

/-! The physical Gibbs state and sharp excess for an active quarter-cell sector. -/

namespace BoseEinstein

open MeasureTheory Filter Set GoodSiteRouting
open scoped Topology ENNReal

open private canonicalStaticFieldLoopMeasure_scale from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

set_option maxHeartbeats 1100000 in
/-- For a repulsively tilted sector the path excess is the exact physical
Gibbs-state excess, and bounded symmetric cut observations agree in both
representations. -/
theorem exists_staticFieldSectorRepulsiveGibbsTrial (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (hCont : ∀ᵐ x ∂volume, ContinuousAt f x)
    (hf₀ : ∀ x, 0 ≤ f x) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {s : ℝ} (hs : 0 ≤ s) (μ : ℝ) (j : Fin (b.particles + 1))
    (hZj : 0 < interactionPartitionFunction (b.withParticles j) (.hardSphere a) T) :
    ∃ U : SectorSpectralTrial (b.withParticles j) (.hardSphere a),
      staticFieldSectorExcess b (.hardSphere a) T f (-s) μ j =
        U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T + μ * ((b.particles : ℝ) - j.val) ∧
      ∀ {G : Configuration (b.withParticles j) → ℝ}, Measurable G → (∀ X, 0 ≤ G X) →
        ∀ {L : ℝ}, (∀ X, G X ≤ L) →
        (∀ (σ : Equiv.Perm (Fin (b.withParticles j).particles)) X,
          G (relabelConfiguration (b.withParticles j) σ X) = G X) →
      HasSum (fun i ↦ U.weight i * ∫ X, G X * ‖(formEmbedding (b.withParticles j) (.hardSphere a) (U.state i)).val X‖ ^ 2)
        (∫ p, G p.2.1.1 ∂canonicalStaticFieldTiltedLaw (b.withParticles j) (.hardSphere a) T f (-s)) := by
  let B := b.withParticles j
  let w (x : Torus B.side) := s * f x
  have hw : Measurable w := hf.const_mul s
  have hWCont : ∀ᵐ x ∂volume, ContinuousAt w x := hCont.mono (fun _ h ↦ continuousAt_const.mul h)
  have hw₀ (x : Torus B.side) : 0 ≤ w x := mul_nonneg hs (hf₀ x)
  have hWC (x : Torus B.side) : |w x| ≤ s * C := by
    change |s * f x| ≤ s * C
    rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (hC x) hs
  let U := staticProbePhysicalGibbsTrial B a T hZj hw hWCont hw₀ hWC
  have hLaw := canonicalStaticFieldTiltedLaw_repulsive_scale B (.hardSphere a) T hZj hf hC s
  have hMass := canonicalStaticFieldLoopMeasure_scale B (.hardSphere a) T f (-s)
  rw [neg_neg] at hMass
  refine ⟨U, ?_, ?_⟩
  · have hGibbs := staticProbePhysicalGibbsTrial_exact_freeEnergy B a T hZj hw hWCont hw₀ hWC
    have hCut := canonicalStaticFieldTiltedOccupation_eq_cut B (.hardSphere a) T hw hWC hZj (-1)
    have hWork : canonicalStaticFieldCutOccupation B (.hardSphere a) T w (-1) =
        s * canonicalStaticFieldCutOccupation B (.hardSphere a) T f (-s) := by
      unfold canonicalStaticFieldCutOccupation
      change (∫ p, ∑ i, s * f (p.2.1.1 i) ∂canonicalStaticFieldTiltedLaw B (.hardSphere a) T w (-1)) = _
      rw [hLaw]
      simp_rw [← Finset.mul_sum, integral_const_mul]
    change U.energy - T.val * U.entropy + canonicalStaticFieldTiltedOccupation B (.hardSphere a) T w (-1) = _ at hGibbs
    rw [hCut, hWork, hMass] at hGibbs
    refine staticFieldSectorExcess_eq_spectralTrial b (.hardSphere a) T hf hC (-s) μ j U hZj
      (canonicalStaticFieldTiltedOccupation_eq_cut B (.hardSphere a) T hf hC hZj (-s)) ?_
    simpa only [neg_mul, sub_neg_eq_add] using hGibbs
  · intro G hG hG₀ L hL hSym
    rw [← hLaw]
    exact staticProbePhysicalGibbsTrial_cut_hasSum B a T hZj hw hWCont hw₀ hWC hG hG₀ hL hSym

/-- The active quarter-cell Gibbs trial has the exact cut law and the sharp
surface-scale excess bound supplied by the reference sector. -/
theorem exists_activeQuarterProbePhysicalGibbsTrial (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : ℝ) (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hSupport : canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) :
    let radius := torusMeshWidth b.side m
    let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
    let f := inner.indicator (fun _ ↦ (1 : ℝ))
    let s := ε / radius ^ 2
    staticFieldMaxSectorRatio b (.hardSphere a) T f (-s) μ = staticFieldSectorRatio b (.hardSphere a) T f (-s) μ j →
    ∃ U : SectorSpectralTrial (b.withParticles j) (.hardSphere a),
      U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T + μ * ((b.particles : ℝ) - j.val) ∈
        Icc 0 (ε * b.density * (S.card : ℝ) * radius / 64) ∧
      ∀ {G : Configuration (b.withParticles j) → ℝ}, Measurable G → (∀ X, 0 ≤ G X) →
        ∀ {L : ℝ}, (∀ X, G X ≤ L) →
        (∀ (σ : Equiv.Perm (Fin (b.withParticles j).particles)) X,
          G (relabelConfiguration (b.withParticles j) σ X) = G X) →
      HasSum (fun i ↦ U.weight i * ∫ X, G X * ‖(formEmbedding (b.withParticles j) (.hardSphere a) (U.state i)).val X‖ ^ 2)
        (∫ p, G p.2.1.1 ∂canonicalStaticFieldTiltedLaw (b.withParticles j) (.hardSphere a) T f (-s)) := by
  intro radius inner f s hActive
  have hInner : MeasurableSet inner := measurableSet_coldProbeHalfRegion _ _ _ _
  have hf : Measurable f := measurable_const.indicator hInner
  have hf₀ (x : Torus b.side) : 0 ≤ f x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hC (x : Torus b.side) : |f x| ≤ 1 := by
    change |inner.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1
    by_cases hx : x ∈ inner <;> simp [hx]
  have hCont : ∀ᵐ x ∂volume, ContinuousAt f x := ae_continuousAt_coldProbeHalfRegionIndicator b.side S
    (torusMeshCenter b.side) (radius / 4) 1
  have hZj := interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b (.hardSphere a) T (f := f) (-s) μ j
    (hActive ▸ staticFieldMaxSectorRatio_pos b (.hardSphere a) T hf hC (-s) μ hZ)
  obtain ⟨U, hExact, hLaw⟩ := exists_staticFieldSectorRepulsiveGibbsTrial b a T hf hCont hf₀ hC
    (div_nonneg hε (sq_nonneg radius)) μ j hZj
  have hE := staticFieldSectorExcess_active_quarterCells_le b (.hardSphere a) T hm S hε μ j hZ hSupport hActive
  refine ⟨U, ?_, hLaw⟩
  rwa [← hExact]

end
end BoseEinstein
