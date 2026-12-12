import BoseEinstein.WarmTransportTerminalHomeSurvival
import BoseEinstein.OpenArmTorusInteractionGraph

/-! Actual whole-period bridge endpoint support turns short physical arms into terminal candidates. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open Filter MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.Wiener
open scoped Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "X" => Torus b.side
local notation "Y" => s.LiftedFreezeSample

private theorem measurableSet_warmTransportFreezeArmNoisePinned :
    MeasurableSet {a : s.FreezeArm | ∀ l : Fin 3, a.2.2.2 l 0 = 0 ∧ a.2.2.2 l 1 = 0} := by
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro l
  have h (q : Time) : Measurable (fun a : s.FreezeArm ↦ a.2.2.2 l q) :=
    (continuous_eval_const q).measurable.comp ((measurable_pi_apply l).comp measurable_snd.snd.snd)
  exact (measurableSet_eq_fun (h 0) measurable_const).inter (measurableSet_eq_fun (h 1) measurable_const)

private theorem warmTransportLiftedFreezeArmKernel_noise_pinned (j : s.Active × Fin 2) (z : s.LiftedExterior) :
    ∀ᵐ a ∂s.liftedFreezeArmKernel j z, ∀ l : Fin 3, a.2.2.2 l 0 = 0 ∧ a.2.2.2 l 1 = 0 := by
  let e := s.freezePins (s.freezeArmIndex j) z.1
  rw [liftedFreezeArmKernel, Kernel.comap_apply, freezeArmKernel, Kernel.comap_apply,
    openArmTaggedLiftedPinnedKernel, Kernel.map_apply _ measurable_prodMk_left]
  exact (ae_map_iff measurable_prodMk_left.aemeasurable (s.measurableSet_warmTransportFreezeArmNoisePinned)).mpr
    (openArmLiftedPinnedKernel_noise_endpoints_ae b.side s.armDuration.property e)

variable [Fintype s.Exposed] [Fintype s.Exterior]

set_option maxHeartbeats 900000 in
/-- The actual interacting whole-period lifted law retains centered noise
at both physical endpoints of every cut arm. -/
theorem fullyLiftedFreezeMeasure_noise_pinned_ae (v : Interaction) :
    ∀ᵐ p ∂s.fullyLiftedFreezeMeasure v, ∀ j : s.Active × Fin 2, ∀ l : Fin 3,
      (p.2 j).2.2.2 l 0 = 0 ∧ (p.2 j).2.2.2 l 1 = 0 := by
  let μ := s.liftedExteriorMeasure ⊗ₘ openArmProductKernel s.liftedFreezeArmKernel
  have h : ∀ᵐ p : Y ∂μ, ∀ j : s.Active × Fin 2, ∀ l : Fin 3,
      (p.2 j).2.2.2 l 0 = 0 ∧ (p.2 j).2.2.2 l 1 = 0 := by
    apply Measure.ae_compProd_of_ae_ae
    · simp only [Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro j
      have hEval : Measurable (fun p : Y ↦ p.2 j) := (measurable_pi_apply j).comp measurable_snd
      rw [← Set.ofPred_forall]
      exact hEval (s.measurableSet_warmTransportFreezeArmNoisePinned)
    · filter_upwards with z
      rw [ae_all_iff]
      intro j
      change ∀ᵐ a ∂Measure.pi (fun j ↦ s.liftedFreezeArmKernel j z),
        ∀ l : Fin 3, (a j).2.2.2 l 0 = 0 ∧ (a j).2.2.2 l 1 = 0
      exact (measurePreserving_eval (fun j ↦ s.liftedFreezeArmKernel j z) j).quasiMeasurePreserving.ae
        (s.warmTransportLiftedFreezeArmKernel_noise_pinned j z)
  exact (withDensity_absolutelyContinuous μ (s.liftedFreezeWeight v)).ae_le h

omit [Fintype s.Exposed] [Fintype s.Exterior] in
/-- If a supported physical arm remains within the short radius of its
lifted pin, its original projected mark remains within that radius too. -/
theorem torusDistance_physicalFreezeEnds_le_of_confined (p : Y) (j : s.Active × Fin 2) {R : ℝ}
    (hFits : s.PhysicalFreezeArmFits j (p.1, p.2 j))
    (hNoise : ∀ l : Fin 3, (p.2 j).2.2.2 l 1 = 0)
    (hShort : (p.2 j).2.2.2 ∈ openArmConfined s.armDuration.val (p.2 j).2.1 (p.2 j).2.2.1 R) :
    torusDistance b.side (openArmPhysicalAnchor b.side (p.2 j)) (s.physicalFreezeEnds p.1 j.1 j.2) ≤ R := by
  let a := (p.2 j).2
  have hEnd : leg s.armDuration.val a.1 a.2.1 a.2.2 1 = a.2.1 := by
    funext l
    change mean a.1 a.2.1 1 l + Real.sqrt (2 * s.armDuration.val) * a.2.2 l 1 = _
    simp [mean, hNoise l, a]
  have h := torusDistance_projected_leg_le_of_confined b.side hShort 1
  change torusDistance b.side (openArmPhysicalAnchor b.side (p.2 j))
    (localTorusPositionProject b.side (leg s.armDuration.val a.1 a.2.1 a.2.2 1)) ≤ R at h
  rw [hEnd, hFits.2.2] at h
  exact h

variable [DiscreteMeasurableSpace s.Arm]

set_option maxHeartbeats 1400000 in
/-- In the actual lifted law, shortness of the two confined arms yields
the short physical pins required by the surviving terminal event. -/
theorem ae_mem_warmTransportLiftedUnfrozenTerminalHit_of_confined_at_passing_site
    (v : Interaction) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (site : Fin 3 → Fin m) (cell : Fin 3 → Fin n)
    (reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm) {w R : ℝ}
    (hw : w ≤ 1 / 2) (hR : R < w * torusMeshWidth b.side m)
    (hRr : R ≤ torusMeshWidth b.side m) (hPair : 2 * R ≤ torusMeshWidth b.side m)
    (hClear : clearance ≤ torusMeshWidth b.side m) (x : X) :
    let r := torusMeshWidth b.side m
    let H := s.physicalFreezeSampledLayout r reg clearance cap visitors
    let U := torusTerminalCube b.side site w cell
    ∀ᵐ p ∂s.fullyLiftedFreezeMeasure v, ∀ i : s.Active,
      s.WarmTransportPhysicalSitePass r reg clearance cap visitors p x →
      s.physicalFreezeEnds p.1 i 0 ∈ U → torusDistance b.side x (s.physicalFreezeEnds p.1 i 0) ≤ r →
      (∀ d : Fin 2, (p.2 (i, d)).2.2.2 ∈ openArmConfined s.armDuration.val
        (p.2 (i, d)).2.1 (p.2 (i, d)).2.2.1 R) →
      (∀ d : Fin 2, ¬ (H.context (p.1, s.physicalFreezeRecord p)).armIrregular (p.2 (i, d))) →
      p ∈ s.warmTransportLiftedUnfrozenTerminalHit r reg clearance cap visitors fill (torusMeshCell b.side site) U i := by
  intro r H U
  filter_upwards [s.fullyLiftedFreezeMeasure_noise_pinned_ae v, s.fullyLiftedFreezeMeasure_fits_ae v] with p hNoise hFits
  intro i hPass hHit hLocal hConf hRegular
  have hr : 0 < r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hShortRadius : R ≤ 10 * r := by
    have hSmall : R ≤ r := hRr
    linarith only [hSmall, hr]
  exact s.mem_warmTransportLiftedUnfrozenTerminalHit_of_short_at_passing_site hm hn site cell reg clearance cap visitors
    p x i fill hw hR hRr hPair hClear (fun d ↦ hFits (i, d)) hPass hHit hLocal
    (fun d ↦ s.torusDistance_physicalFreezeEnds_le_of_confined p (i, d) (hFits (i, d))
      (fun l ↦ (hNoise (i, d) l).2) (hConf d)) hRegular (fun d hUnconfined ↦ by
      apply hUnconfined
      intro q
      exact (hConf d q).trans hShortRadius)

end
end BoseEinstein.OpenArmWholePeriodStitch
