import BoseEinstein.StaticProbeRootReplant

/-! Integrating the pointwise root replant comparison over its true exterior law. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped ENNReal

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- An exterior-dependent gain at each retained old root can be integrated under the actual tilted branch. -/
theorem lintegral_staticProbeSubperiodLiftedBranch_root_compare (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles)
    {w : Torus b.side → ℝ} (hw : Measurable w)
    {old new : SubperiodFrozenMarkSample b (Frozen root) → ℝ≥0∞} (hOld : Measurable old) (hNew : Measurable new)
    {gain : SubperiodFrozenMarkExterior b (Frozen root) → ℝ≥0∞} (hGain : Measurable gain)
    (hGainTop : ∀ e, gain e ≠ ∞)
    (hCompare : ∀ e, gain e * staticProbeRootLocalMass b v l hr τ σ root w old e ≤
      staticProbeRootLocalMass b v l hr τ σ root w new e) :
    let E := splitTiltedSubperiodArms b (Frozen root)
    let μ := staticProbeSubperiodLiftedBranch b v l hr τ σ w
    (∫⁻ p, gain (E p).1.1 * old (E p) ∂μ) ≤ ∫⁻ p, new (E p) ∂μ := by
  let E := splitTiltedSubperiodArms b (Frozen root)
  let det (p : SubperiodFrozenMarkSample b (Frozen root)) := gain p.1.1 * old p
  have hdet : Measurable det := (hGain.comp measurable_fst.fst).mul hOld
  change (∫⁻ p, det (E p) ∂_) ≤ _
  rw [lintegral_staticProbeSubperiodLiftedBranch_root b v hl hr τ σ root hw hdet,
    lintegral_staticProbeSubperiodLiftedBranch_root b v hl hr τ σ root hw hNew]
  apply lintegral_mono
  intro e
  have hDet : staticProbeRootLocalMass b v l hr τ σ root w det e =
      gain e * staticProbeRootLocalMass b v l hr τ σ root w old e := by
    unfold staticProbeRootLocalMass
    rw [← lintegral_const_mul' _ _ (hGainTop e)]
    apply lintegral_congr
    intro x
    rw [← lintegral_const_mul' _ _ (hGainTop e)]
    apply lintegral_congr
    intro a
    dsimp only [det]
    ac_rfl
  dsimp only
  rw [hDet]
  exact mul_le_mul_of_nonneg_left (hCompare e) zero_le

end
end BoseEinstein
