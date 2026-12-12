import BoseEinstein.HalfPeriodIncrements

/-!
# Exchangeability of the canonical half-period increments

Particle relabelling preserves the free bridge sample, the path
interaction weight, and the symmetrized endpoint kernel. Consequently
all particles have the same canonical increment marginal.
-/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

theorem symmetrizedHeatKernel_relabel_right (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (X Y : Configuration b) :
    symmetrizedHeatKernel b v t (X, relabelConfiguration b σ Y) =
      symmetrizedHeatKernel b v t (X, Y) := by
  have h (τ : Equiv.Perm (Fin b.particles)) :
      relabelConfiguration b τ (relabelConfiguration b σ Y) = relabelConfiguration b (σ * τ) Y := by
    funext i
    simp only [relabelConfiguration_apply, Equiv.Perm.mul_apply]
  unfold symmetrizedHeatKernel
  simp_rw [h]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft σ)
    (fun τ ↦ interactionKernel b v t (X, relabelConfiguration b τ Y))

theorem symmetrizedHeatKernel_relabel_ae (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (σ : Equiv.Perm (Fin b.particles)) :
    ∀ᵐ p ∂EndpointVolume b, symmetrizedHeatKernel b v t (relabelConfiguration b σ p.1,
      relabelConfiguration b σ p.2) = symmetrizedHeatKernel b v t p := by
  have hP := (measurePreserving_relabelConfiguration b σ).prod
    (MeasurePreserving.id (volume : Measure (Configuration b)))
  have h := symmetrizedHeatKernel_symmetric_ae b v ht
  filter_upwards [h, hP.quasiMeasurePreserving.ae h] with p hp hq
  change symmetrizedHeatKernel b v t (relabelConfiguration b σ p.1, p.2) =
    symmetrizedHeatKernel b v t (p.2, relabelConfiguration b σ p.1) at hq
  rw [symmetrizedHeatKernel_relabel_right, hq, symmetrizedHeatKernel_relabel_right, ← hp]

private def relabelBridgeSample (b : Box) (σ : Equiv.Perm (Fin b.particles))
    (p : BridgeSample b) : BridgeSample b :=
  (((fun j ↦ p.1.1 (σ j.1, j.2)), fun j ↦ p.1.2 (σ j.1, j.2)), relabelConfiguration b σ p.2)

private theorem measurePreserving_relabelBridgeSample (b : Box) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) :
    MeasurePreserving (relabelBridgeSample b σ) (bridgeSampleMeasure b t) (bridgeSampleMeasure b t) := by
  let e := (σ.prodCongr (Equiv.refl (Fin 3))).symm
  let U := MeasurableEquiv.piCongrLeft (fun _ : Direction b ↦ ℝ) e
  let V := MeasurableEquiv.piCongrLeft (fun _ : Direction b ↦ C(Time, ℝ)) e
  have hU : MeasurePreserving U (displacementLaw b t) (displacementLaw b t) :=
    measurePreserving_piCongrLeft (fun _ : Direction b ↦ gaussianReal 0 (2*t).toNNReal) e
  have hV : MeasurePreserving V (coordinateBridge b.particles) (coordinateBridge b.particles) :=
    measurePreserving_piCongrLeft (fun _ : Direction b ↦ bridgeLaw) e
  have h := (hU.prod hV).prod (measurePreserving_relabelConfiguration b σ)
  have he : Prod.map (Prod.map U V) (relabelConfiguration b σ) = relabelBridgeSample b σ := by
    funext p
    simp only [relabelBridgeSample, Prod.map, U, V]
    congr 1
    apply Prod.ext
    · funext j
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Prod.map]
    · funext j
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, Prod.map]
  rw [← he]
  exact h

private theorem bridgeTrajectory_relabelBridgeSample (b : Box) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (p : BridgeSample b) :
    bridgeTrajectory b t (relabelBridgeSample b σ p) = relabelPath b σ (bridgeTrajectory b t p) := by
  apply ContinuousMap.ext
  intro u
  funext i j
  simp only [relabelPath_apply, bridgeTrajectory, displaceConfiguration, relabelBridgeSample,
    ContinuousMap.coe_mk, relabelConfiguration_apply]

private theorem bridgeSampleEndpoints_relabelBridgeSample (b : Box)
    (σ : Equiv.Perm (Fin b.particles)) (p : BridgeSample b) :
    bridgeSampleEndpoints b (relabelBridgeSample b σ p) =
      (relabelConfiguration b σ (bridgeSampleEndpoints b p).1,
        relabelConfiguration b σ (bridgeSampleEndpoints b p).2) := by
  apply Prod.ext
  · rfl
  · funext i j
    simp only [bridgeSampleEndpoints, displaceConfiguration, relabelBridgeSample, relabelConfiguration_apply]

private theorem interactionPathWeight_relabel (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (ω : ConfigurationPath b.particles b.side) :
    interactionPathWeight b v t (relabelPath b σ ω) = interactionPathWeight b v t ω := by
  cases v with
  | bounded w =>
    change ENNReal.ofReal (softPathWeight b w t (relabelPath b σ ω)) = ENNReal.ofReal (softPathWeight b w t ω)
    rw [softPathWeight_relabel]
  | hardSphere a =>
    classical
    simp only [interactionPathWeight, Set.indicator_apply, relabelPath_mem_staysAllowed]

private theorem canonicalHalfMeasure_relabel_preserving (b : Box) (v : Interaction) (T : Temperature)
    (σ : Equiv.Perm (Fin b.particles)) :
    MeasurePreserving (relabelBridgeSample b σ) (canonicalHalfMeasure b v T) (canonicalHalfMeasure b v T) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  let μ := bridgeSampleMeasure b t
  let U := relabelBridgeSample b σ
  let f := canonicalHalfDensity b v T
  have hU := measurePreserving_relabelBridgeSample b t σ
  have hK : ∀ᵐ p ∂μ, symmetrizedHeatKernel b v t
      (relabelConfiguration b σ (bridgeSampleEndpoints b p).1, relabelConfiguration b σ (bridgeSampleEndpoints b p).2) =
      symmetrizedHeatKernel b v t (bridgeSampleEndpoints b p) :=
    ae_of_ae_map (measurable_bridgeSampleEndpoints b).aemeasurable
      ((bridgeSampleEndpoints_absolutelyContinuous b ht).ae_le (symmetrizedHeatKernel_relabel_ae b v ht σ))
  have hf : f ∘ U =ᵐ[μ] f := by
    filter_upwards [hK] with p hp
    simp only [f, U, Function.comp_apply, canonicalHalfDensity, bridgeTrajectory_relabelBridgeSample,
      bridgeSampleEndpoints_relabelBridgeSample, interactionPathWeight_relabel]
    rw [hp]
  refine ⟨hU.measurable, ?_⟩
  rw [canonicalHalfMeasure_eq_withDensity]
  calc
    (μ.withDensity f).map U = (μ.withDensity (f ∘ U)).map U :=
      congrArg (fun P ↦ P.map U) (withDensity_congr_ae hf).symm
    _ = μ.withDensity f := map_withDensity_comp_of_preserving hU (measurable_canonicalHalfDensity b v T)

/-- Relabeling the physical first half preserves its path law. -/
theorem canonicalHalfTrajectory_relabel_map_eq (b : Box) (v : Interaction) (T : Temperature)
    (σ : Equiv.Perm (Fin b.particles)) :
    ((canonicalHalfMeasure b v T).map (bridgeTrajectory b (T.val⁻¹ / 2))).map (relabelPath b σ) =
      (canonicalHalfMeasure b v T).map (bridgeTrajectory b (T.val⁻¹ / 2)) := by
  let t := T.val⁻¹ / 2
  let P := bridgeTrajectory b t
  let U := relabelBridgeSample b σ
  have hP := (continuous_bridgeTrajectory b t).measurable
  have hU := canonicalHalfMeasure_relabel_preserving b v T σ
  have hσ := (freePathLaw_relabel_preserving b σ t).measurable
  have hComm : relabelPath b σ ∘ P = P ∘ U :=
    funext (fun p ↦ (bridgeTrajectory_relabelBridgeSample b t σ p).symm)
  rw [Measure.map_map hσ hP, hComm, ← Measure.map_map hP hU.measurable, hU.map_eq]

theorem canonicalHalfIncrementLaw_eq (b : Box) (v : Interaction) (T : Temperature)
    (i j : Fin b.particles) :
    canonicalHalfIncrementLaw b v T i = canonicalHalfIncrementLaw b v T j := by
  let σ := Equiv.swap i j
  let P := canonicalHalfMeasure b v T
  let t := T.val⁻¹ / 2
  let F (k : Fin b.particles) (p : BridgeSample b) := liftedHalfIncrements b t p k
  have hF (k : Fin b.particles) : Measurable (F k) :=
    (measurable_pi_apply k).comp (measurable_liftedHalfIncrements b t)
  have hU := canonicalHalfMeasure_relabel_preserving b v T σ
  have he : F i ∘ relabelBridgeSample b σ = F j := by
    funext p k
    have hi : σ i = j := Equiv.swap_apply_left _ _
    simp only [F, Function.comp_apply, liftedHalfIncrements, relabelBridgeSample, hi]
  change P.map (F i) = P.map (F j)
  have hMap : P.map (relabelBridgeSample b σ) = P := hU.map_eq
  calc
    _ = (P.map (relabelBridgeSample b σ)).map (F i) := congrArg (Measure.map (F i)) hMap.symm
    _ = _ := by rw [Measure.map_map (hF i) hU.measurable, he]

end
end BoseEinstein
