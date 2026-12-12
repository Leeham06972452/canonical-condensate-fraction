import BoseEinstein.StaticProbeSubperiodRoot
import BoseEinstein.StaticProbeSubperiodFieldFactors

/-! The replant comparison for the two physical arms incident to a cold root. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped ENNReal

open private wholePeriodFieldWeight_le_one_of_nonneg from BoseEinstein.StaticProbeSubperiodFieldFactors

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

private theorem canonicalSubperiodLiftedFactor_le_one (b : Box) (v : Interaction) (r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (d : Fin 2)
    (j : Unit ⊕ (RemainingArm F ⊕ Sym2 (RemainingArm F)))
    (e : FrozenArm F → CanonicalSubperiodLift b) (a : RemainingArm F → CanonicalSubperiodLift b) :
    canonicalSubperiodLiftedFactor b v r τ σ F d j e a ≤ 1 := by
  unfold canonicalSubperiodLiftedFactor
  apply PhysicalPieces.factor_le_one

theorem staticProbeFrozenPathWeight_le_one (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    {w : Torus b.side → ℝ} (hw₀ : ∀ x, 0 ≤ w x)
    (e : SubperiodFrozenMarkExterior b F) (fill : CanonicalSubperiodLift b) :
    staticProbeFrozenPathWeight b v l r τ σ F w e fill ≤ 1 := by
  unfold staticProbeFrozenPathWeight
  exact mul_le_one'
    (mul_le_one' (mul_le_one' (interactionPathWeight_le_one b v hl _) (interactionPathWeight_le_one b v hl _))
      (mul_le_one' (canonicalSubperiodLiftedFactor_le_one b v r τ σ F _ _ _ _)
        (canonicalSubperiodLiftedFactor_le_one b v r τ σ F _ _ _ _)))
    (mul_le_one'
      (mul_le_one' (wholePeriodFieldWeight_le_one_of_nonneg b hl hw₀ _)
        (wholePeriodFieldWeight_le_one_of_nonneg b hl hw₀ _))
      (Finset.prod_le_one fun _ _ ↦ wholePeriodFieldWeight_le_one_of_nonneg (b.withParticles 1) hr hw₀ _))

theorem staticProbeLivePathWeight_le_one (b : Box) (v : Interaction) {r : ℝ}
    (hr : 0 ≤ r) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    {w : Torus b.side → ℝ} (hw₀ : ∀ x, 0 ≤ w x)
    (e : FrozenArm F → CanonicalSubperiodLift b) (a : RemainingArm F → CanonicalSubperiodLift b) :
    staticProbeLivePathWeight b v r τ σ F w e a ≤ 1 := by
  unfold staticProbeLivePathWeight
  refine mul_le_one' (mul_le_one' (mul_le_one' ?_ ?_) (mul_le_one' ?_ ?_)) ?_
  · exact Finset.prod_le_one fun j _ ↦ canonicalSubperiodLiftedFactor_le_one b v r τ σ F _ _ _ _
  · exact Finset.prod_le_one fun j _ ↦ canonicalSubperiodLiftedFactor_le_one b v r τ σ F _ _ _ _
  · exact Finset.prod_le_one fun j _ ↦ canonicalSubperiodLiftedFactor_le_one b v r τ σ F _ _ _ _
  · exact Finset.prod_le_one fun j _ ↦ canonicalSubperiodLiftedFactor_le_one b v r τ σ F _ _ _ _
  · exact Finset.prod_le_one fun j _ ↦ wholePeriodFieldWeight_le_one_of_nonneg (b.withParticles 1) hr hw₀ _

set_option maxHeartbeats 900000 in
/-- Physical live weights are measurable in the replantable arm trajectories. -/
theorem measurable_staticProbeLivePathWeight (b : Box) (v : Interaction) (r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    {w : Torus b.side → ℝ} (hw : Measurable w) (e : FrozenArm F → CanonicalSubperiodLift b) :
    Measurable (staticProbeLivePathWeight b v r τ σ F w e) := by
  have hOwn (d : Fin 2) (j : RemainingArm F) : Measurable (fun a : RemainingArm F → CanonicalSubperiodLift b ↦
      canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j)) e (fun _ ↦ a j)) := by
    let Q (a : RemainingArm F → CanonicalSubperiodLift b) :
        (FrozenArm F → CanonicalSubperiodLift b) × (RemainingArm F → CanonicalSubperiodLift b) :=
      (e, fun _ ↦ a j)
    have hQ : Measurable Q := measurable_const.prodMk (Measurable.of_eval fun _ ↦ measurable_pi_apply j)
    let W (p : (FrozenArm F → CanonicalSubperiodLift b) × (RemainingArm F → CanonicalSubperiodLift b)) :=
      canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j)) p.1 p.2
    have hW : Measurable W := measurable_canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inl j))
    change Measurable (W ∘ Q)
    exact hW.comp hQ
  have hPair (d : Fin 2) (j : Sym2 (RemainingArm F)) :
      Measurable (canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inr j)) e) := by
    let W (p : (FrozenArm F → CanonicalSubperiodLift b) × (RemainingArm F → CanonicalSubperiodLift b)) :=
      canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inr j)) p.1 p.2
    have hW : Measurable W := measurable_canonicalSubperiodLiftedFactor b v r τ σ F d (.inr (.inr j))
    change Measurable (W ∘ Prod.mk e)
    exact hW.comp measurable_prodMk_left
  have hField (j : RemainingArm F) : Measurable (fun a : RemainingArm F → CanonicalSubperiodLift b ↦
      wholePeriodFieldWeight (b.withParticles 1) r w (openArmPinnedSamplePath b.side r (a j).2)) :=
    (measurable_staticFieldHalfWeight (b.withParticles 1) hw (-r)).comp
      ((measurable_openArmPinnedSamplePath b.side r).comp (measurable_snd.comp (measurable_pi_apply j)))
  exact (((Finset.measurable_prod _ (fun j _ ↦ hOwn 0 j)).mul
      (Finset.measurable_prod _ (fun j _ ↦ hOwn 1 j))).mul
    ((Finset.measurable_prod _ (fun j _ ↦ hPair 0 j)).mul
      (Finset.measurable_prod _ (fun j _ ↦ hPair 1 j)))).mul
    (Finset.measurable_prod _ (fun j _ ↦ hField j))

/-- Integrate only the two moving arms and their root, retaining all interactions with the fixed bath. -/
def staticProbeRootLiveMass (b : Box) (v : Interaction) {r : ℝ} (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (w : Torus b.side → ℝ)
    (G : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) : ℝ≥0∞ :=
  let F := Frozen root
  let J := staticProbeRemainingArmKernel b hr τ σ F
  ∫⁻ x : Torus b.side, ∫⁻ a,
    (freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 0) x *
      freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 1) x) *
        staticProbeLivePathWeight b v r τ σ F w e.2 a * G ((e, fun _ ↦ x), a)
    ∂J (e, fun _ ↦ x)

set_option maxHeartbeats 1200000 in
/-- The root's old and new conditional masses share the identical frozen path factor. -/
theorem staticProbeRootLocalMass_eq_frozen_mul_live (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 ≤ l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ}
    (hwC : ∀ x, |w x| ≤ C) (G : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (fill : CanonicalSubperiodLift b) :
    staticProbeRootLocalMass b v l hr τ σ root w G e =
      staticProbeFrozenPathWeight b v l r τ σ (Frozen root) w e fill *
      staticProbeRootLiveMass b v hr τ σ root w G e := by
  have hE : staticProbeFrozenPathWeight b v l r τ σ (Frozen root) w e fill ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (staticProbeFrozenPathWeight_le_one b v hl hr.le τ σ (Frozen root) hw₀ e fill)
  unfold staticProbeRootLocalMass staticProbeRootLiveMass
  rw [← lintegral_const_mul' _ _ hE]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul' _ _ hE]
  apply lintegral_congr
  intro a
  rw [staticProbeSubperiodPathWeight_split b v l hr.le τ σ (Frozen root) hw hwC e _ a fill]
  ac_rfl

/-- After removing the losses of old arms, their exact conditional mass is bounded by the free heat across the two anchors. -/
theorem staticProbeRootLiveMass_le_anchorHeat (b : Box) (v : Interaction) {r : ℝ}
    (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {w : Torus b.side → ℝ} (hw₀ : ∀ x, 0 ≤ w x)
    (G : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (hG : ∀ x a, G ((e, fun _ ↦ x), a) ≤ 1) :
    staticProbeRootLiveMass b v hr τ σ root w G e ≤
      freeTorusHeatKernel b.side (r + r) (staticProbeRootAnchor b τ σ root e.1.1 0)
        (staticProbeRootAnchor b τ σ root e.1.1 1) := by
  let y := staticProbeRootAnchor b τ σ root e.1.1 0
  let z := staticProbeRootAnchor b τ σ root e.1.1 1
  let J := staticProbeRemainingArmKernel b hr τ σ (Frozen root)
  change _ ≤ freeTorusHeatKernel b.side (r + r) y z
  rw [← lintegral_freeTorusHeatKernel_convolution b.side hr hr y z]
  unfold staticProbeRootLiveMass
  apply lintegral_mono
  intro x
  let K := freeTorusHeatKernel b.side r y x * freeTorusHeatKernel b.side r z x
  have hK : K = freeTorusHeatKernel b.side r y x * freeTorusHeatKernel b.side r x z := by
    unfold K
    rw [freeTorusHeatKernel_symm b.side r z x]
  change (∫⁻ a, K * staticProbeLivePathWeight b v r τ σ (Frozen root) w e.2 a *
    G ((e, fun _ ↦ x), a) ∂J (e, fun _ ↦ x)) ≤
      freeTorusHeatKernel b.side r y x * freeTorusHeatKernel b.side r x z
  rw [← hK]
  have hProb : IsProbabilityMeasure (J (e, fun _ ↦ x)) := inferInstanceAs
    (IsProbabilityMeasure (staticProbeRemainingArmKernel b hr τ σ (Frozen root) (e, fun _ ↦ x)))
  calc
    _ ≤ ∫⁻ _, K ∂J (e, fun _ ↦ x) := by
      apply lintegral_mono
      intro a
      exact (mul_le_of_le_one_right zero_le (hG x a)).trans
        (mul_le_of_le_one_right zero_le (staticProbeLivePathWeight_le_one b v hr.le τ σ _ hw₀ e.2 a))
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end
end BoseEinstein
