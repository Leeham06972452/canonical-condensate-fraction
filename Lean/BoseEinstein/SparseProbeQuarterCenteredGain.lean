import BoseEinstein.SparseProbeBoundedBathContact
import BoseEinstein.SparseProbeBoundedQuarterGain

/-! Exterior-measurable geometric gains for the one-period quarter probe. -/

namespace BoseEinstein

open MeasureTheory Set
open GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped Classical ENNReal

open private rootDirectLift rootLiveArmCoordinate rootLiveTag from BoseEinstein.StaticProbeRootDirectWindings
open private measurable_staticProbeRootAnchor from BoseEinstein.SparseProbeSurvivingProposals

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

set_option maxHeartbeats 1400000 in
private theorem measurable_centeredDirectSample (b : Box)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) :
    Measurable (fun p : SubperiodFrozenMarkExterior b (Frozen root) ×
        (Torus b.side × (Bridge.Noise × Bridge.Noise)) ↦
      staticProbeRootDirectSample b τ σ root p.1
        (staticProbeRootCenteredEnd b τ σ root p.1 0 p.2.1)
        (staticProbeRootCenteredEnd b τ σ root p.1 1 p.2.1) p.2.2) := by
  let Ω := SubperiodFrozenMarkExterior b (Frozen root) × (Torus b.side × (Bridge.Noise × Bridge.Noise))
  let y (d : Fin 2) (p : Ω) := staticProbeRootCenteredEnd b τ σ root p.1 d p.2.1
  have hy (d : Fin 2) : Measurable (y d) :=
    (measurable_staticProbeRootCenteredEnd_joint b τ σ root d).comp
      (measurable_fst.prodMk measurable_snd.fst)
  have ha (d : Fin 2) : Measurable (fun p : Ω ↦
      localTorusPositionLift b.side (staticProbeRootAnchor b τ σ root p.1.1.1 d)) :=
    (measurePreserving_localTorusPositionLift b.side).measurable.comp
      ((measurable_staticProbeRootAnchor b τ σ root d).comp measurable_fst)
  have hLift (d : Fin 2) (β : Ω → Bridge.Noise) (hβ : Measurable β) :
      Measurable (fun p : Ω ↦ rootDirectLift b τ σ root p.1 d (y d p) (β p)) :=
    measurable_const.prodMk ((ha d).prodMk ((hy d).prodMk hβ))
  exact (rootLiveArmCoordinate b root).symm.measurable.comp
    ((hLift 0 _ measurable_snd.snd.fst).prodMk (hLift 1 _ measurable_snd.snd.snd))

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem measurable_staticProbeRootBathWeight_joint (b : Box) (rad : {a : ℝ // 0 < a})
    (t : ℝ) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) :
    Measurable (fun p : (FrozenArm (Frozen root) → CanonicalSubperiodLift b) ×
        (RemainingArm (Frozen root) → CanonicalSubperiodLift b) ↦
      staticProbeRootBathWeight b rad t τ σ root p.1 p.2) := by
  let F := Frozen root
  let Ω := (FrozenArm F → CanonicalSubperiodLift b) × (RemainingArm F → CanonicalSubperiodLift b)
  have hOwn (d : Fin 2) (j : RemainingArm F) :
      Measurable (fun p : Ω ↦ canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d
        (.inr (.inl j)) p.1 (fun _ ↦ p.2 j)) := by
    let Q (p : Ω) : Ω := (p.1, fun _ ↦ p.2 j)
    have hQ : Measurable Q := measurable_fst.prodMk
      (Measurable.of_eval fun _ ↦ (measurable_pi_apply j).comp measurable_snd)
    let W (p : Ω) := canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d (.inr (.inl j)) p.1 p.2
    have hW : Measurable W := measurable_canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F d
      (.inr (.inl j))
    change Measurable (W ∘ Q)
    exact hW.comp hQ
  change Measurable (fun p : Ω ↦
    (∏ j : RemainingArm F, canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F 0
      (.inr (.inl j)) p.1 (fun _ ↦ p.2 j)) *
    ∏ j : RemainingArm F, canonicalSubperiodLiftedFactor b (.hardSphere rad) t τ σ F 1
      (.inr (.inl j)) p.1 (fun _ ↦ p.2 j))
  exact (Finset.measurable_prod _ fun j _ ↦ hOwn 0 j).mul (Finset.measurable_prod _ fun j _ ↦ hOwn 1 j)

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The centered conditional contact mass is measurable in the unchanged exterior. -/
theorem measurable_staticProbeRootDirectBathContactMass_centered (b : Box) (rad : {a : ℝ // 0 < a})
    (t : ℝ) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (D : Set (Torus b.side)) :
    Measurable (fun e ↦ staticProbeRootDirectBathContactMass b rad t τ σ root e D
      (staticProbeRootCenteredEnd b τ σ root e 0) (staticProbeRootCenteredEnd b τ σ root e 1)) := by
  let Ω := SubperiodFrozenMarkExterior b (Frozen root)
  let Ξ := Torus b.side × (Bridge.Noise × Bridge.Noise)
  let μ := staticProbeRootDirectProposal b D
  let _ : IsFiniteMeasure μ := by unfold μ staticProbeRootDirectProposal; infer_instance
  let B (p : Ω × Ξ) := staticProbeRootBathWeight b rad t τ σ root p.1.2
    (staticProbeRootDirectSample b τ σ root p.1 (staticProbeRootCenteredEnd b τ σ root p.1 0 p.2.1)
      (staticProbeRootCenteredEnd b τ σ root p.1 1 p.2.1) p.2.2)
  let Q (p : Ω × Ξ) : (FrozenArm (Frozen root) → CanonicalSubperiodLift b) ×
      (RemainingArm (Frozen root) → CanonicalSubperiodLift b) :=
    (p.1.2, staticProbeRootDirectSample b τ σ root p.1 (staticProbeRootCenteredEnd b τ σ root p.1 0 p.2.1)
      (staticProbeRootCenteredEnd b τ σ root p.1 1 p.2.1) p.2.2)
  have hQ : Measurable Q := measurable_fst.snd.prodMk (measurable_centeredDirectSample b τ σ root)
  let W (p : (FrozenArm (Frozen root) → CanonicalSubperiodLift b) ×
      (RemainingArm (Frozen root) → CanonicalSubperiodLift b)) :=
    staticProbeRootBathWeight b rad t τ σ root p.1 p.2
  have hW : Measurable W := measurable_staticProbeRootBathWeight_joint b rad t τ σ root
  have hB : Measurable B := by
    change Measurable (W ∘ Q)
    exact hW.comp hQ
  let bad : Set (Ω × Ξ) := {p | B p ≠ 1}
  have hBad : MeasurableSet bad := (measurableSet_eq_fun hB measurable_const).compl
  let F : Ω × Ξ → ℝ≥0∞ := bad.indicator (fun _ ↦ 1)
  have hF : Measurable F := measurable_const.indicator hBad
  let M (e : Ω) := ∫⁻ p, F (e, p) ∂μ
  have hM : Measurable M := hF.lintegral_prod_right' (ν := μ)
  have hEq (e : Ω) : μ (Prod.mk e ⁻¹' bad) = M e := by
    have hSec : MeasurableSet (Prod.mk e ⁻¹' bad) := measurable_prodMk_left hBad
    rw [← lintegral_indicator_one hSec]
    apply lintegral_congr
    intro p
    change (Prod.mk e ⁻¹' bad).indicator (fun _ ↦ (1 : ℝ≥0∞)) p =
      bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (e, p)
    by_cases hp : (e, p) ∈ bad
    · rw [indicator_of_mem (show p ∈ Prod.mk e ⁻¹' bad from hp)]
      rw [indicator_of_mem hp]
    · rw [indicator_of_notMem (show p ∉ Prod.mk e ⁻¹' bad from hp)]
      rw [indicator_of_notMem hp]
  change Measurable (fun e : Ω ↦ (μ (Prod.mk e ⁻¹' bad)).toReal)
  simp_rw [hEq]
  exact hM.ennreal_toReal

set_option maxHeartbeats 1300000 in
/-- The quarter-cell centered gain has a uniform Gaussian coefficient at
the coarse scale, for an exterior whose anchors are near the target. -/
theorem exists_staticProbeRootLocalMass_quarterCenteredGain {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (b : Box) (v : BoundedRepulsion) {l t R : ℝ} (_hl : 0 ≤ l) (ht : 0 < t),
        0 < R → a * R ^ 2 ≤ t → t ≤ A * R ^ 2 → t + t ≤ b.side.val ^ 2 →
      ∀ (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
        (w : Torus b.side → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
      ∀ (M : ℝ), (∀ x, |w x| ≤ M) →
      ∀ (e : SubperiodFrozenMarkExterior b (Frozen root)) {m : ℕ} (i : Child m),
        (∀ x ∈ sparseProbeCell b.side i (1 / 4), ∀ d : Fin 2,
          torusDistance b.side (staticProbeRootAnchor b τ σ root e.1.1 d) x ≤ 4 * R) →
      ∀ (old : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞),
        (∀ x s, old ((e, fun _ ↦ x), s) ≤ 1) →
      ∀ (p : ℝ≥0∞), p ≤ staticProbeRootDirectSurvivingMass b (.bounded v) t τ σ root w e
        (sparseProbeCell b.side i (1 / 4)) (staticProbeRootCenteredEnd b τ σ root e 0)
        (staticProbeRootCenteredEnd b τ σ root e 1) (fun _ ↦ 1) →
      (ENNReal.ofReal (c / R ^ 3) * p) * staticProbeRootLocalMass b (.bounded v) l ht τ σ root w old e ≤
        staticProbeRootLocalMass b (.bounded v) l ht τ σ root w
          (staticProbeRootProbeIndicator b root (sparseProbeCell b.side i (1 / 4))) e := by
  obtain ⟨c, hc, h⟩ := exists_staticProbeRootLocalMass_replant_coarseWidth ha hA
  refine ⟨c, hc, ?_⟩
  intro b v l t R hl ht hR hLo hHi hSide τ σ root w hw hw₀ M hwM e m i hNear old hOld p hp
  let D := sparseProbeCell b.side i (1 / 4)
  have hD : MeasurableSet D := measurableSet_sparseProbeCell b.side i (1 / 4)
  let new := staticProbeRootProbeIndicator b root D
  have hNew : Measurable new := measurable_staticProbeRootProbeIndicator b root hD
  apply h b (.bounded v) hl ht hR hLo hHi hSide τ σ root w hw hw₀ M hwM e D hD hNear old new hOld hNew p
  refine hp.trans_eq ?_
  unfold staticProbeRootDirectSurvivingMass
  apply setLIntegral_congr_fun hD
  intro x hx
  apply lintegral_congr
  intro β
  have hOn : ∀ a, new ((e, fun _ ↦ x), a) = 1 := fun _ ↦ indicator_of_mem hx _
  simp only [hOn]

end
end BoseEinstein
