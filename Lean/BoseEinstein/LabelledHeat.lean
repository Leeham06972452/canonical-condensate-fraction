import BoseEinstein.PathRelabel
import OAI.Analysis.HardSphere.Operators.KilledTransitionAdd

/-!
# Labelled heat operators for the two interactions

Both path weights are bounded by one. Time reversal makes their
labelled heat operators self-adjoint, and splitting a path gives the
positive-time semigroup law.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

def interactionPathWeight (b : Box) (v : Interaction) (t : ℝ)
    (ω : ConfigurationPath b.particles b.side) : ℝ≥0∞ := by
  classical
  exact match v with
  | .bounded w => ENNReal.ofReal (softPathWeight b w t ω)
  | .hardSphere a => (staysAllowed b.particles b.side a.val).indicator (fun _ ↦ 1) ω

theorem measurable_interactionPathWeight (b : Box) (v : Interaction) (t : ℝ) :
    Measurable (interactionPathWeight b v t) := by
  cases v with
  | bounded w => exact (measurable_softPathWeight b w t).ennreal_ofReal
  | hardSphere a => exact measurable_const.indicator (staysAllowed_open b.particles b.side a.val).measurableSet

theorem interactionPathWeight_le_one (b : Box) (v : Interaction) {t : ℝ} (ht : 0 ≤ t)
    (ω : ConfigurationPath b.particles b.side) : interactionPathWeight b v t ω ≤ 1 := by
  cases v with
  | bounded w =>
    change ENNReal.ofReal (softPathWeight b w t ω) ≤ 1
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (softPathWeight_le_one b w ht ω)
  | hardSphere a =>
    classical
    change (staysAllowed b.particles b.side a.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤ 1
    by_cases h : ω ∈ staysAllowed b.particles b.side a.val <;> simp [h]

def labelledHeat (b : Box) (v : Interaction) (t : ℝ) (ht : 0 < t) :
    ConfigurationL2 b →L[ℂ] ConfigurationL2 b :=
  match v with
  | .bounded w => softPathTransition b w t ht.le
  | .hardSphere a => killedTransition b.particles b.side a.val t

theorem labelledHeat_add (b : Box) (v : Interaction) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    labelledHeat b v (s + t) (add_pos hs ht) = (labelledHeat b v s hs).comp (labelledHeat b v t ht) := by
  cases v with
  | bounded w => exact softPathTransition_add b w s t hs ht
  | hardSphere a => exact killedTransition_add b.particles b.side a.val s t hs ht

private theorem softPathWeight_reverse (b : Box) (v : BoundedRepulsion) (t : ℝ)
    (ω : ConfigurationPath b.particles b.side) :
    softPathWeight b v t (reverseConfigurationPath b.particles b.side ω) = softPathWeight b v t ω := by
  apply congrArg (fun A : ℝ ↦ Real.exp (-t * A))
  have h := unitInterval.measurePreserving_symm.integral_comp
    unitInterval.symmMeasurableEquiv.measurableEmbedding
    (fun u ↦ (Interaction.bounded v).pairEnergy b (ω u))
  exact h

theorem isSelfAdjoint_softPathTransition (b : Box) (v : BoundedRepulsion) {t : ℝ} (ht : 0 ≤ t) :
    IsSelfAdjoint (softPathTransition b v t ht) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪softPathTransition b v t ht f, g⟫_ℂ = ⟪f, softPathTransition b v t ht g⟫_ℂ
  rw [← inner_conj_symm, softPathTransition_pairing, ← integral_conj, softPathTransition_pairing]
  have h := (reverse_freePath_preserving b.particles b.side t).integral_comp
    (reversePathEquiv b.particles b.side).measurableEmbedding
    (fun ω : ConfigurationPath b.particles b.side ↦ conj (f (ω 0)) * (softPathWeight b v t ω : ℂ) * g (ω 1))
  rw [← h]
  apply integral_congr_ae
  exact Eventually.of_forall (fun ω ↦ by
    simp only [map_mul, starRingEnd_self_apply, Complex.conj_ofReal, reverseConfigurationPath_apply,
      reverseTime_zero, reverseTime_one, softPathWeight_reverse]
    ring)

theorem isSelfAdjoint_labelledHeat (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) :
    IsSelfAdjoint (labelledHeat b v t ht) := by
  cases v with
  | bounded w => exact isSelfAdjoint_softPathTransition b w ht.le
  | hardSphere a => exact killedTransition_selfAdjoint b.particles b.side a.val t

theorem labelledHeat_pathPairing (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t) (f g : ConfigurationL2 b) :
    ⟪f, labelledHeat b v t ht g⟫_ℂ =
      ∫ ω, conj (f (ω 0)) * g (ω 1)
        ∂(freePathLaw b.particles b.side t).withDensity (interactionPathWeight b v t) := by
  cases v with
  | hardSphere a =>
    change ⟪f, killedTransition b.particles b.side a.val t g⟫_ℂ =
      ∫ ω, conj (f (ω 0)) * g (ω 1) ∂(freePathLaw b.particles b.side t).withDensity
        ((staysAllowed b.particles b.side a.val).indicator (1 : ConfigurationPath b.particles b.side → ℝ≥0∞))
    rw [withDensity_indicator_one (staysAllowed_open b.particles b.side a.val).measurableSet]
    exact killedTransition_pairing b.particles b.side a.val t f g
  | bounded v =>
    change ⟪f, softPathTransition b v t ht.le g⟫_ℂ = _
    rw [softPathTransition_pairing, integral_withDensity_eq_integral_toReal_smul
      (measurable_interactionPathWeight b (.bounded v) t)
      (Eventually.of_forall (fun ω ↦ (interactionPathWeight_le_one b (.bounded v) ht.le ω).trans_lt ENNReal.one_lt_top))]
    apply integral_congr_ae
    exact Eventually.of_forall (fun ω ↦ by
      change conj (f (ω 0)) * (softPathWeight b v t ω : ℂ) * g (ω 1) =
        (ENNReal.ofReal (softPathWeight b v t ω)).toReal • (conj (f (ω 0)) * g (ω 1))
      rw [ENNReal.toReal_ofReal (softPathWeight_pos b v t ω).le, Complex.real_smul]
      ring)

end
end BoseEinstein
