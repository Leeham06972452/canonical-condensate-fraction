import BoseEinstein.WarmTransportSitePhysicalReadout

/-! The exact projected diameter cutoff gives the short confinement of each physical lifted arm. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.Wiener OAI.HardSphere.PathCutoff
open scoped Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "Y" => s.LiftedFreezeSample
local notation "t" => s.armDuration.val

set_option maxHeartbeats 1300000 in
/-- A small projected full-arm diameter implies confinement of the actual
sampled lift. The pinned initial noise identifies the center with its pin. -/
theorem warmTransportOpenArmConfined_of_projectedDiameter (a : s.FreezeArm) {R : ℝ}
    (hSide : R < b.side.val / 2) (hNoise : ∀ l : Fin 3, a.2.2.2 l 0 = 0)
    (hDiameter : intervalDiameter 0 1 (openArmPinnedSamplePath b.side t a.2) ≤ R) :
    a.2.2.2 ∈ openArmConfined t a.2.1 a.2.2.1 R := by
  let ζPath := leg t a.2.1 a.2.2.1 a.2.2.2
  let ζ : EuclideanPath := fun l ↦ ⟨fun q ↦ ζPath q l, (continuous_apply l).comp ζPath.continuous⟩
  have hLift : IsPathLift (openArmPinnedSamplePath b.side t a.2) ζ := fun l q ↦
    (congrFun (openArmPinnedSamplePath_apply b.side t a.2 q) l).symm
  have hLifted := (interval_small_iff_lifted_small hLift 0 1 hSide).mp hDiameter
  have hInitial : ζPath 0 = a.2.1 := by
    funext l
    change mean a.2.1 a.2.2.1 0 l + Real.sqrt (2 * t) * a.2.2.2 l 0 = _
    simp [mean, hNoise l]
  have hTime (q : Time) : intervalTime 0 1 q = q := by
    apply Subtype.ext
    simp [intervalTime]
  intro q
  change openArmLiftedNorm (ζPath q - a.2.1) ≤ R
  rw [← hInitial]
  refine le_trans ?_ hLifted
  calc
    _ = liftedDiameterMap 0 1 ζ (q, 0) := by
      rw [openArmLiftedNorm, EuclideanSpace.norm_eq]
      simp only [liftedDiameterMap, ContinuousMap.coe_mk, hTime, Real.norm_eq_abs, sq_abs, ζ, Pi.sub_apply]
    _ ≤ liftedDiameter 0 1 ζ := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, liftedDiameter] using ContinuousMap.norm_coe_le_norm (liftedDiameterMap 0 1 ζ) (q, 0))

variable [Fintype s.Exposed] [Fintype s.Exterior]

/-- This confinement implication holds for all physical arm labels at
once under the actual interacting closed lifted law. -/
theorem ae_warmTransportOpenArmConfined_of_projectedDiameter (v : Interaction) {R : ℝ}
    (hSide : R < b.side.val / 2) :
    ∀ᵐ p ∂s.fullyLiftedFreezeMeasure v, ∀ j : s.Active × Fin 2,
      intervalDiameter 0 1 (openArmPinnedSamplePath b.side t (p.2 j).2) ≤ R →
      (p.2 j).2.2.2 ∈ openArmConfined t (p.2 j).2.1 (p.2 j).2.2.1 R := by
  filter_upwards [s.fullyLiftedFreezeMeasure_noise_pinned_ae v] with p hp j hj
  exact s.warmTransportOpenArmConfined_of_projectedDiameter (p.2 j) hSide (fun l ↦ (hp j l).1) hj

end
end BoseEinstein.OpenArmWholePeriodStitch
