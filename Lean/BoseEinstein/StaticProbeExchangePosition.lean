import BoseEinstein.SparseFieldActiveGibbsState
import BoseEinstein.CanonicalExchangeWeightedOccupancy

/-! The active spectral sector supplies the physical exchange position tests. -/

namespace BoseEinstein

open Filter Set MeasureTheory GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The spectral trial's exchange position law evaluates every nonnegative
bounded symmetric test at any phase of the actual active tilted loop. -/
theorem exists_activeQuarterProbeExchangePositionLaw (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : ℝ) (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b (.hardSphere a) T)
    (hSupport : canonicalFreeEnergy b (.hardSphere a) T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) (.hardSphere a) T) :
    let radius := torusMeshWidth b.side m
    let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
    let f := inner.indicator (fun _ ↦ (1 : ℝ))
    let s := ε / radius ^ 2
    let B := b.withParticles j
    staticFieldMaxSectorRatio b (.hardSphere a) T f (-s) μ = staticFieldSectorRatio b (.hardSphere a) T f (-s) μ j →
    ∃ U : SectorSpectralTrial B (.hardSphere a),
      U.energy - T.val * U.entropy - canonicalFreeEnergy b (.hardSphere a) T + μ * ((b.particles : ℝ) - j.val) ∈
        Icc 0 (ε * b.density * (S.card : ℝ) * radius / 64) ∧
      ∀ {G : Configuration B → ℝ}, Measurable G → (∀ X, 0 ≤ G X) → ∀ {M : ℝ}, (∀ X, G X ≤ M) →
        (∀ (σ : Equiv.Perm (Fin B.particles)) X, G (relabelConfiguration B σ X) = G X) →
        ∀ (side : Bool) (u : Time), (∫ X, G X ∂U.exchangePositionMeasure) =
          ∫ p, G (canonicalLoopHalfPath B T side p u) ∂canonicalStaticFieldTiltedLaw B (.hardSphere a) T f (-s) := by
  intro radius inner f s B hActive
  obtain ⟨U, hE, hTests⟩ := exists_activeQuarterProbePhysicalGibbsTrial b a T hm S hε μ j hZ hSupport hActive
  refine ⟨U, hE, ?_⟩
  intro G hG hG₀ M hM hSym side u
  have hInner : MeasurableSet inner := measurableSet_coldProbeHalfRegion _ _ _ _
  have hf : Measurable f := measurable_const.indicator hInner
  have hC (x : Torus b.side) : |f x| ≤ 1 := by
    change |inner.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1
    by_cases hx : x ∈ inner <;> simp [hx]
  have hZj : 0 < interactionPartitionFunction B (.hardSphere a) T :=
    interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b (.hardSphere a) T (f := f) (-s) μ j
      (hActive ▸ staticFieldMaxSectorRatio_pos b (.hardSphere a) T hf hC (-s) μ hZ)
  rw [U.integral_exchangePositionMeasure hG (fun X ↦ (Real.norm_of_nonneg (hG₀ X)).trans_le (hM X)),
    (hTests hG hG₀ hM hSym).tsum_eq]
  let ν := canonicalStaticFieldTiltedLaw B (.hardSphere a) T f (-s)
  let X (p : CanonicalLoopSample B) := p.2.1.1
  let Y (p : CanonicalLoopSample B) := canonicalLoopHalfPath B T side p u
  have hX : Measurable X := measurable_snd.fst.fst
  have hY : Measurable Y := (continuous_eval_const u).measurable.comp (measurable_canonicalLoopHalfPath B T side)
  have hCut : ν.map Y = ν.map X := map_canonicalStaticFieldTiltedLaw_phase_eq_cut B (.hardSphere a) T hf hC hZj (-s) side u
  change (∫ p, G (X p) ∂ν) = ∫ p, G (Y p) ∂ν
  rw [← integral_map hX.aemeasurable hG.aestronglyMeasurable, ← integral_map hY.aemeasurable hG.aestronglyMeasurable, hCut]

end
end BoseEinstein
