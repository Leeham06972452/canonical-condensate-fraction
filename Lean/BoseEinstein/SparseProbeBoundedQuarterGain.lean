import BoseEinstein.SparseProbeBoundedSurvival
import BoseEinstein.SparseProbeQuarterRetained

/-! The finite one-period gain at retained roots of a bounded repulsive gas. -/

namespace BoseEinstein

open MeasureTheory Set
open GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped Classical ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 1300000 in
/-- A surviving proposal in a selected quarter-cell supplies the actual
local replant gain at the original exterior. -/
theorem staticProbeRootLocalMass_quarterGain (b : Box) (v : BoundedRepulsion)
    {l r : ℝ} (hl : 0 ≤ l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (root : Fin b.particles) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hw₀ : ∀ x, 0 ≤ w x) {M : ℝ} (hwM : ∀ x, |w x| ≤ M)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (fill : CanonicalSubperiodLift b)
    {m : ℕ} (i : Child m) (y₀ y₁ : Torus b.side → Point)
    (hy₀ : ∀ x ∈ sparseProbeCell b.side i (1 / 4), localTorusPositionProject b.side (y₀ x) = x)
    (hy₁ : ∀ x ∈ sparseProbeCell b.side i (1 / 4), localTorusPositionProject b.side (y₁ x) = x)
    (old : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞)
    (hOld : ∀ x a, old ((e, fun _ ↦ x), a) ≤ 1)
    {a C p : ℝ≥0∞} (ha : a ≠ ∞) (hC₀ : C ≠ 0) (hCtop : C ≠ ∞)
    (hHeat : freeTorusHeatKernel b.side (r + r) (staticProbeRootAnchor b τ σ root e.1.1 0)
      (staticProbeRootAnchor b τ σ root e.1.1 1) ≤ C)
    (hGaussian : ∀ x ∈ sparseProbeCell b.side i (1 / 4),
      a ≤ staticProbeRootDirectGaussian b r τ σ root e 0 (y₀ x) *
        staticProbeRootDirectGaussian b r τ σ root e 1 (y₁ x))
    (hSurvive : p ≤ staticProbeRootDirectSurvivingMass b (.bounded v) r τ σ root w e
      (sparseProbeCell b.side i (1 / 4)) y₀ y₁ (fun _ ↦ 1)) :
    (a * p / C) * staticProbeRootLocalMass b (.bounded v) l hr τ σ root w old e ≤
      staticProbeRootLocalMass b (.bounded v) l hr τ σ root w
        (staticProbeRootProbeIndicator b root (sparseProbeCell b.side i (1 / 4))) e := by
  let D := sparseProbeCell b.side i (1 / 4)
  have hD : MeasurableSet D := measurableSet_sparseProbeCell b.side i (1 / 4)
  let new := staticProbeRootProbeIndicator b root D
  have hNew : Measurable new := measurable_staticProbeRootProbeIndicator b root hD
  refine staticProbeRootLocalMass_replant b (.bounded v) hl hr τ σ root hw hw₀ hwM
    e fill hD y₀ y₁ hy₀ hy₁ old new hOld hNew ha hC₀ hCtop hHeat hGaussian
      (hSurvive.trans_eq ?_)
  unfold staticProbeRootDirectSurvivingMass
  apply setLIntegral_congr_fun hD
  intro x hx
  apply lintegral_congr
  intro β
  have h : ∀ a, new ((e, fun _ ↦ x), a) = 1 := by
    intro a
    exact indicator_of_mem hx _
  simp only [h]

set_option maxHeartbeats 1650000 in
/-- In an active bounded sector, the exact normalized retained-root gains
supply the quarter-cell density required by the growing-temperature readout. -/
theorem sparseProbeQuarterActiveDensity_bounded_of_retainedGains
    (b : Box) (v : BoundedRepulsion) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b (.bounded v) T)
    {m : ℕ} (hm : 0 < m) (S : Finset (Child m)) (ε μ density : ℝ)
    (j : Fin (b.particles + 1)) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (ht : l + r = T.val⁻¹ / 2)
    (hActive : let radius := torusMeshWidth b.side m
      let inner := coldProbeHalfRegion b.side S (torusMeshCenter b.side) (radius / 4)
      let f := inner.indicator (fun _ ↦ (1 : ℝ))
      staticFieldMaxSectorRatio b (.bounded v) T f (-(ε / radius ^ 2)) μ =
        staticFieldSectorRatio b (.bounded v) T f (-(ε / radius ^ 2)) μ j)
    (old : let B := b.withParticles j
      (τ σ : Equiv.Perm (Fin B.particles)) → (root : Fin B.particles) →
        Child m → SubperiodFrozenMarkSample B (Frozen root) → ℝ≥0∞)
    (gain : let B := b.withParticles j
      (τ σ : Equiv.Perm (Fin B.particles)) → (root : Fin B.particles) →
        Child m → SubperiodFrozenMarkExterior B (Frozen root) → ℝ≥0∞)
    (hOld : ∀ τ σ root i, i ∈ S → Measurable (old τ σ root i))
    (hGain : ∀ τ σ root i, i ∈ S → Measurable (gain τ σ root i))
    (hGainTop : ∀ τ σ root i, i ∈ S → ∀ e, gain τ σ root i e ≠ ∞)
    (hCompare : let B := b.withParticles j
      let radius := torusMeshWidth B.side m
      let inner := coldProbeHalfRegion B.side S (torusMeshCenter B.side) (radius / 4)
      let w := fun x ↦ (ε / radius ^ 2) * inner.indicator (fun _ ↦ (1 : ℝ)) x
      ∀ τ σ root i, i ∈ S → ∀ e,
        gain τ σ root i e * staticProbeRootLocalMass B (.bounded v) l hr τ σ root w (old τ σ root i) e ≤
          staticProbeRootLocalMass B (.bounded v) l hr τ σ root w
            (staticProbeRootProbeIndicator B root (sparseProbeCell B.side i (1 / 4))) e)
    (hSupply : let B := b.withParticles j
      let radius := torusMeshWidth B.side m
      let inner := coldProbeHalfRegion B.side S (torusMeshCenter B.side) (radius / 4)
      let w := fun x ↦ (ε / radius ^ 2) * inner.indicator (fun _ ↦ (1 : ℝ)) x
      let Z := canonicalStaticFieldLoopMeasure B (.bounded v) T w (-1) univ
      let c := ENNReal.ofReal ((B.particles.factorial : ℝ)⁻¹)
      ENNReal.ofReal (density * (volume : Measure (Torus B.side)).real inner) ≤
        (Z⁻¹ * c ^ 2) * (∑ τ, ∑ σ, ∑ root, ∑ i ∈ S, ∫⁻ p,
          let E := splitTiltedSubperiodArms B (Frozen root) p
          gain τ σ root i E.1.1 * old τ σ root i E
          ∂staticProbeSubperiodLiftedBranch B (.bounded v) l hr τ σ w)) :
    sparseProbeQuarterActiveDensity b (.bounded v) T S ε μ density := by
  let B := b.withParticles j
  let radius := torusMeshWidth B.side m
  let inner := coldProbeHalfRegion B.side S (torusMeshCenter B.side) (radius / 4)
  let f := inner.indicator (fun _ ↦ (1 : ℝ))
  let s := ε / radius ^ 2
  let w := fun x ↦ s * f x
  have hInner : MeasurableSet inner := measurableSet_coldProbeHalfRegion _ _ _ _
  have hf : Measurable f := measurable_const.indicator hInner
  have hf₁ (x) : |f x| ≤ 1 := by by_cases h : x ∈ inner <;> simp [f, h]
  have hw : Measurable w := measurable_const.mul hf
  have hZj : 0 < interactionPartitionFunction B (.bounded v) T :=
    interactionPartitionFunction_pos_of_staticFieldSectorRatio_pos b (.bounded v) T (f := f)
      (-s) μ j (hActive ▸ staticFieldMaxSectorRatio_pos b (.bounded v) T hf hf₁ (-s) μ hZ)
  let G (τ σ : Equiv.Perm (Fin B.particles)) := ∑ root, ∑ i ∈ S, ∫⁻ p,
    let E := splitTiltedSubperiodArms B (Frozen root) p
    gain τ σ root i E.1.1 * old τ σ root i E
    ∂staticProbeSubperiodLiftedBranch B (.bounded v) l hr τ σ w
  have hBranch (τ σ : Equiv.Perm (Fin B.particles)) : G τ σ ≤ ∫⁻ p,
      ENNReal.ofReal (cutProbeCount B (sparseProbeRegion B.side S (1 / 4)) p.1.1.2)
      ∂staticProbeSubperiodLiftedBranch B (.bounded v) l hr τ σ w :=
    lintegral_staticProbeSubperiodLiftedBranch_sparseGains_le_cutCount B (.bounded v) hl hr τ σ hw
      hm S (by norm_num : (1 / 4 : ℝ) ≤ 1) (old τ σ) (gain τ σ) (hOld τ σ) (hGain τ σ)
      (hGainTop τ σ) (hCompare τ σ)
  exact ⟨j, hActive, quarterRetained_density_le_of_branchGains B (.bounded v) T hZj hm S ε density
    hl hr ht G hBranch hSupply⟩

end
end BoseEinstein
