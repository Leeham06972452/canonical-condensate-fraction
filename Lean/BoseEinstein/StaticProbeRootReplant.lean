import BoseEinstein.StaticProbeRootDirectWindings

/-! Comparing old and replanted conditional masses at the same physical exterior. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open OpenArmFreezeContext
open scoped ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- Surviving direct Euclidean noise mass on a proposed new root set. -/
def staticProbeRootDirectSurvivingMass (b : Box) (v : Interaction) (r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (w : Torus b.side → ℝ)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (D : Set (Torus b.side))
    (y₀ y₁ : Torus b.side → Point) (G : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∫⁻ x in D, ∫⁻ β, let a := staticProbeRootDirectSample b τ σ root e (y₀ x) (y₁ x) β
    staticProbeLivePathWeight b v r τ σ (Frozen root) w e.2 a * G ((e, fun _ ↦ x), a)
    ∂Bridge.law.prod Bridge.law

set_option maxHeartbeats 1250000 in
/-- The new physical mass contains the direct proposal for every root in the chosen probe. -/
theorem mul_staticProbeRootDirectSurvivingMass_le (b : Box) (v : Interaction) {r : ℝ}
    (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {w : Torus b.side → ℝ} (hw : Measurable w) (e : SubperiodFrozenMarkExterior b (Frozen root))
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (y₀ y₁ : Torus b.side → Point)
    (hy₀ : ∀ x ∈ D, localTorusPositionProject b.side (y₀ x) = x)
    (hy₁ : ∀ x ∈ D, localTorusPositionProject b.side (y₁ x) = x)
    {G : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞} (hG : Measurable G)
    {a : ℝ≥0∞} (ha : a ≠ ∞)
    (hGaussian : ∀ x ∈ D, a ≤ staticProbeRootDirectGaussian b r τ σ root e 0 (y₀ x) *
      staticProbeRootDirectGaussian b r τ σ root e 1 (y₁ x)) :
    a * staticProbeRootDirectSurvivingMass b v r τ σ root w e D y₀ y₁ G ≤
      staticProbeRootLiveMass b v hr τ σ root w G e := by
  let F := Frozen root
  let J := staticProbeRemainingArmKernel b hr τ σ F
  let W := staticProbeLivePathWeight b v r τ σ F w e.2
  unfold staticProbeRootDirectSurvivingMass staticProbeRootLiveMass
  rw [← lintegral_const_mul' _ _ ha, ← lintegral_indicator hD]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    let f (s : RemainingArm F → CanonicalSubperiodLift b) := W s * G ((e, fun _ ↦ x), s)
    have hf : Measurable f := (measurable_staticProbeLivePathWeight b v r τ σ F hw e.2).mul
      (hG.comp measurable_prodMk_left)
    let K := freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 0) x *
      freeTorusHeatKernel b.side r (staticProbeRootAnchor b τ σ root e.1.1 1) x
    have hK : K ≠ ∞ := ENNReal.mul_ne_top (freeTorusHeatKernel_ne_top _ hr _ _)
      (freeTorusHeatKernel_ne_top _ hr _ _)
    change a * (∫⁻ β, f (staticProbeRootDirectSample b τ σ root e (y₀ x) (y₁ x) β)
      ∂Bridge.law.prod Bridge.law) ≤ ∫⁻ s, K * W s * G ((e, fun _ ↦ x), s) ∂J (e, fun _ ↦ x)
    refine (mul_le_mul_of_nonneg_right (hGaussian x hx) zero_le).trans ?_
    refine (staticProbeRootDirectContribution_le b hr τ σ root e x _ _ (hy₀ x hx) (hy₁ x hx) hf).trans_eq ?_
    change K * (∫⁻ s, f s ∂J (e, fun _ ↦ x)) = _
    rw [← lintegral_const_mul' _ _ hK]
    apply lintegral_congr
    intro s
    exact (mul_assoc _ _ _).symm
  · rw [indicator_of_notMem hx]
    exact zero_le

set_option maxHeartbeats 1000000 in
/-- The fixed exterior comparison for the actual tilted ensemble.
The proposed direct survival mass multiplies the Gaussian gain divided by the old free upper bound. -/
theorem staticProbeRootLocalMass_replant (b : Box) (v : Interaction) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {M : ℝ} (hwM : ∀ x, |w x| ≤ M)
    (e : SubperiodFrozenMarkExterior b (Frozen root)) (fill : CanonicalSubperiodLift b)
    {D : Set (Torus b.side)} (hD : MeasurableSet D) (y₀ y₁ : Torus b.side → Point)
    (hy₀ : ∀ x ∈ D, localTorusPositionProject b.side (y₀ x) = x)
    (hy₁ : ∀ x ∈ D, localTorusPositionProject b.side (y₁ x) = x)
    (old new : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞)
    (hOld : ∀ x a, old ((e, fun _ ↦ x), a) ≤ 1) (hNew : Measurable new)
    {a C p : ℝ≥0∞} (ha : a ≠ ∞) (hC₀ : C ≠ 0) (hCtop : C ≠ ∞)
    (hHeat : freeTorusHeatKernel b.side (r + r) (staticProbeRootAnchor b τ σ root e.1.1 0)
      (staticProbeRootAnchor b τ σ root e.1.1 1) ≤ C)
    (hGaussian : ∀ x ∈ D, a ≤ staticProbeRootDirectGaussian b r τ σ root e 0 (y₀ x) *
      staticProbeRootDirectGaussian b r τ σ root e 1 (y₁ x))
    (hSurvive : p ≤ staticProbeRootDirectSurvivingMass b v r τ σ root w e D y₀ y₁ new) :
    (a * p / C) * staticProbeRootLocalMass b v l hr τ σ root w old e ≤
      staticProbeRootLocalMass b v l hr τ σ root w new e := by
  let B := staticProbeFrozenPathWeight b v l r τ σ (Frozen root) w e fill
  rw [staticProbeRootLocalMass_eq_frozen_mul_live b v hl hr τ σ root hw hw₀ hwM old e fill,
    staticProbeRootLocalMass_eq_frozen_mul_live b v hl hr τ σ root hw hw₀ hwM new e fill]
  change (a * p / C) * (B * _) ≤ B * _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ zero_le
  calc
    _ ≤ (a * p / C) * C := mul_le_mul_of_nonneg_left
      ((staticProbeRootLiveMass_le_anchorHeat b v hr τ σ root hw₀ old e hOld).trans hHeat) zero_le
    _ = a * p := by
      rw [ENNReal.div_eq_inv_mul, mul_comm C⁻¹ (a * p), mul_assoc, ENNReal.inv_mul_cancel hC₀ hCtop, mul_one]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSurvive zero_le).trans
      (mul_staticProbeRootDirectSurvivingMass_le b v hr τ σ root hw e hD y₀ y₁ hy₀ hy₁ hNew ha hGaussian)

end
end BoseEinstein
