import BoseEinstein.SparseFieldBoundedActiveGibbs
import BoseEinstein.ExchangeFillingTiltedBridgeWave

/-! The bounded active Gibbs trial reads the actual exchange position and count. -/
namespace BoseEinstein

open Classical Filter Set MeasureTheory GoodSiteRouting
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Topology
open private localNumber_relabelConfiguration from BoseEinstein.OpenArmCanonicalSurvivingDiagonalLower

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The spectral trial's exchange position law evaluates every nonnegative
bounded symmetric test at any phase of the actual active tilted loop. -/
theorem exists_activeQuarterProbeBoundedExchangePositionLaw (b : Box) (v : BoundedRepulsion) (T : Temperature)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : ℝ) (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b (.bounded v) T)
    (hSupport : canonicalFreeEnergy b (.bounded v) T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) (.bounded v) T) :
    let radius := torusMeshWidth b.side m
    let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
    let f := inner.indicator (fun _ ↦ (1 : ℝ))
    let s := ε / radius ^ 2
    let B := b.withParticles j
    staticFieldMaxSectorRatio b (.bounded v) T f (-s) μ = staticFieldSectorRatio b (.bounded v) T f (-s) μ j →
    ∃ U : SectorSpectralTrial B (.bounded v),
      U.energy - T.val * U.entropy - canonicalFreeEnergy b (.bounded v) T + μ * ((b.particles : ℝ) - j.val) ∈
        Icc 0 (ε * b.density * (S.card : ℝ) * radius / 64) ∧
      ∀ {G : Configuration B → ℝ}, Measurable G → (∀ X, 0 ≤ G X) → ∀ {M : ℝ}, (∀ X, G X ≤ M) →
        (∀ (σ : Equiv.Perm (Fin B.particles)) X, G (relabelConfiguration B σ X) = G X) →
        ∀ (side : Bool) (u : Time), (∫ X, G X ∂U.exchangePositionMeasure) =
          ∫ p, G (canonicalLoopHalfPath B T side p u) ∂canonicalStaticFieldTiltedLaw B (.bounded v) T f (-s) := by
  intro radius inner f s B hActive
  obtain ⟨U, hE, hTests⟩ := exists_activeQuarterProbeBoundedPhysicalGibbsTrial b v T hm S hε μ j hZ hSupport hActive
  refine ⟨U, hE, ?_⟩
  intro G hG hG₀ M hM hSym side u
  have hInner : MeasurableSet inner := measurableSet_coldProbeHalfRegion _ _ _ _
  have hf : Measurable f := measurable_const.indicator hInner
  have hC (x : Torus b.side) : |f x| ≤ 1 := by
    change |inner.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1
    by_cases hx : x ∈ inner <;> simp [hx]
  have hZj : 0 < interactionPartitionFunction B (.bounded v) T :=
    interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b (.bounded v) T (f := f) (-s) μ j
      (hActive ▸ staticFieldMaxSectorRatio_pos b (.bounded v) T hf hC (-s) μ hZ)
  rw [U.integral_exchangePositionMeasure hG (fun X ↦ (Real.norm_of_nonneg (hG₀ X)).trans_le (hM X)),
    (hTests hG hG₀ hM hSym).tsum_eq]
  let ν := canonicalStaticFieldTiltedLaw B (.bounded v) T f (-s)
  let X (p : CanonicalLoopSample B) := p.2.1.1
  let Y (p : CanonicalLoopSample B) := canonicalLoopHalfPath B T side p u
  have hX : Measurable X := measurable_snd.fst.fst
  have hY : Measurable Y := (continuous_eval_const u).measurable.comp (measurable_canonicalLoopHalfPath B T side)
  have hCut : ν.map Y = ν.map X := map_canonicalStaticFieldTiltedLaw_phase_eq_cut B (.bounded v) T hf hC hZj (-s) side u
  change (∫ p, G (X p) ∂ν) = ∫ p, G (Y p) ∂ν
  rw [← integral_map hX.aemeasurable hG.aestronglyMeasurable, ← integral_map hY.aemeasurable hG.aestronglyMeasurable, hCut]


/-- The exchange Gibbs trial in an active quarter-probe field has exactly the
same local count mean as the actual path at the phase-zero cut, including
for coarse observation regions larger than the probes. -/
theorem exists_activeQuarterProbeBoundedExchangeTerminalCountLaw (b : Box) (v : BoundedRepulsion)
    (T : Temperature) {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : ℝ) (j : Fin (b.particles + 1)) (hZ : 0 < interactionPartitionFunction b (.bounded v) T)
    (hSupport : canonicalFreeEnergy b (.bounded v) T - μ * ((b.particles : ℝ) - j.val) ≤
      canonicalFreeEnergy (b.withParticles j) (.bounded v) T) :
    let radius := torusMeshWidth b.side m
    let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
    let f := inner.indicator (1 : Torus b.side → ℝ)
    let s := ε / radius ^ 2
    let B := b.withParticles j
    staticFieldMaxSectorRatio b (.bounded v) T f (-s) μ = staticFieldSectorRatio b (.bounded v) T f (-s) μ j →
    ∃ U : SectorSpectralTrial B (.bounded v),
      U.energy - T.val * U.entropy - canonicalFreeEnergy b (.bounded v) T + μ * ((b.particles : ℝ) - j.val) ∈
        Icc 0 (ε * b.density * (S.card : ℝ) * radius / 64) ∧
      ∀ {A : Set (Torus b.side)}, MeasurableSet A →
        (∫ X, (localNumber A X : ℝ) ∂U.exchangePositionMeasure) =
          ∫ p, canonicalTerminalCount B A (fun _ ↦ univ) p
            ∂canonicalStaticFieldTiltedLaw B (.bounded v) T f (-s) := by
  intro radius inner f s B hActive
  obtain ⟨U, hE, hTests⟩ := exists_activeQuarterProbeBoundedExchangePositionLaw b v T hm S hε μ j hZ hSupport hActive
  refine ⟨U, hE, ?_⟩
  intro A hA
  let ν := canonicalStaticFieldTiltedLaw B (.bounded v) T f (-s)
  let G (X : Configuration B) := (localNumber A X : ℝ)
  have hG : Measurable G := (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_localNumber hA)
  have hG₀ (X : Configuration B) : 0 ≤ G X := Nat.cast_nonneg _
  have hG₁ (X : Configuration B) : G X ≤ B.particles := by
    change (localNumber A X : ℝ) ≤ (B.particles : ℝ)
    exact_mod_cast (show localNumber A X ≤ B.particles from by
      simpa only [Fintype.card_fin] using localNumber_le_card A X)
  have hSym σ X : G (relabelConfiguration B σ X) = G X := by
    exact congrArg (fun k : ℕ ↦ (k : ℝ)) (localNumber_relabelConfiguration B A σ X)
  rw [hTests hG hG₀ hG₁ hSym false 1]
  let Q (p : CanonicalLoopSample B) := canonicalLoopHalfPath B T false p
  have hQ : ∀ᵐ p ∂ν, pathEndpoints B (Q p) = (p.2.1.1, p.2.1.2) := by
    have h := canonicalLoopHalfPath_endpoints_ae B (.bounded v) T false
    simp only [Bool.false_eq_true, ite_false] at h
    exact (withDensity_absolutelyContinuous _ _).ae_le h
  apply integral_congr_ae
  filter_upwards [hQ] with p hp
  rw [canonicalTerminalTotalCount_eq_localNumber]
  exact congrArg G (congrArg Prod.snd hp)

end
end BoseEinstein

