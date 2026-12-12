import BoseEinstein.StaticProbeRootReplant
import BoseEinstein.LongProbeBridgeKatoTorus

/-! Uniform field action on the new direct root bridges. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped ENNReal

noncomputable section

/-- Field action of a direct Euclidean bridge with the physical torus projection. -/
def staticProbeDirectBridgeAction (L : SideLength) (t : ℝ) (f : Torus L → ℝ≥0∞)
    (a z : Point) (β : Bridge.Noise) : ℝ≥0∞ :=
  katoTorusPathAction L t f (openArmPinnedSamplePath L t (a, z, β))

/-- The checked sparse Kato estimate applies to the direct replanted winding with either anchor. -/
theorem lintegral_staticProbeDirectBridgeAction_le (L : SideLength) {t r K d : ℝ}
    (ht : 0 < t) (hT : t ≤ 4 * K ^ 2) (hr : 0 < r) (hK : 0 ≤ K) (hd : 2 < d)
    (a z : Point) {f : Torus L → ℝ≥0∞} (hf : Measurable f) (B M : ℝ≥0∞)
    (hB : ∀ x, f x ≤ B)
    (hM : ∀ (c : Point) (δ : ℝ), r ≤ δ → δ ≤ K →
      ∫⁻ x in cube c δ, f (katoTorusProjection L x) ≤
        M * ENNReal.ofReal ((2 * δ) ^ 3 * (r / δ) ^ d)) :
    (∫⁻ β, staticProbeDirectBridgeAction L t f a z β ∂Bridge.law) ≤
      (B + bridgeKatoGaussianConstant * M) * ENNReal.ofReal (4 * r ^ 2 * (1 + (d / 2 - 1)⁻¹)) := by
  let P (x : Point) := f (katoTorusProjection L x)
  have hP : Measurable P := hf.comp (continuous_katoTorusProjection L).measurable
  have hA : Measurable (fun β : Bridge.Noise ↦ ∫⁻ s : Time, P (leg t a z β s)) := by
    exact (hP.comp
      (continuous_eval.comp ((leg_continuous t a z).comp continuous_fst |>.prodMk continuous_snd)).measurable).lintegral_prod_right'
  have hAction (β : Bridge.Noise) :
      staticProbeDirectBridgeAction L t f a z β = ENNReal.ofReal t * ∫⁻ s : Time, P (leg t a z β s) := by
    unfold staticProbeDirectBridgeAction katoTorusPathAction
    congr 1
    apply lintegral_congr
    intro s
    rw [openArmPinnedSamplePath_apply]
    rfl
  simp_rw [hAction]
  rw [lintegral_const_mul _ hA]
  exact lintegral_bridge_leg_action_le ht hT hr hK hd a z hP B M (fun _ ↦ hB _) hM

end
end BoseEinstein
