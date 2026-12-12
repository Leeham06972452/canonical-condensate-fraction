import BoseEinstein.OpenArmWholePeriodCutoffExpansion

/-! # Exact projected edge means of the accepted whole-period lifts -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exterior] [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.PhysicalFreezeBranchRecord F
local notation "Arm" => s.FreezeArm
local notation "Path" => ConfigurationPath 1 b.side
local notation "norm" => s.physicalFreezeNormalizedArm F v r reg clearance cap visitors fill
local notation "tested" => s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill
local notation "normalized" => s.physicalFreezeNormalizedProduct F v r reg clearance cap visitors fill

private def liftPath (p : Arm) : Path := openArmPinnedSamplePath b.side s.armDuration.val p.2

omit [Fintype s.Exterior] [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
private theorem measurable_liftPath : Measurable (liftPath s) :=
  (measurable_openArmPinnedSamplePath b.side s.armDuration.val).comp measurable_snd

/-- Project the normalized accepted lift to its actual anchor-to-mark
torus trajectory. -/
def physicalFreezeNormalizedPath (z : Z) (j : RemainingArm F) : Measure Path :=
  (norm z j).map (liftPath s)

local notation "projected" => s.physicalFreezeNormalizedPath F v r reg clearance cap visitors fill

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
instance (z : Z) (j : RemainingArm F) : IsProbabilityMeasure (projected z j) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_liftPath s).aemeasurable).mpr inferInstance

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem physicalFreezeNormalizedPath_le_two_smul (z : Z) (j : RemainingArm F)
    (hHalf : (2 : ℝ≥0∞)⁻¹ ≤ tested z j univ) :
    projected z j ≤ (2 : ℝ≥0∞) • freePinnedPathLaw ⟨1, b.side⟩ s.armDuration.val
      (s.freezePins (s.freezeArmIndex j.val) z.1.1) := by
  have hMeas := measurable_liftPath s
  have h := Measure.map_mono (f := liftPath s) (s.physicalFreezeNormalizedArm_le_two_smul F v r reg clearance
    cap visitors fill z j hHalf) hMeas
  rw [Measure.map_smul _ hMeas.aemeasurable] at h
  unfold liftedFreezeArmKernel freezeArmKernel at h
  simp only [Kernel.comap_apply] at h
  change projected z j ≤ (2 : ℝ≥0∞) •
    (openArmTaggedLiftedPinnedKernel (s.freezeArmIndex j.val) b.side s.armDuration.property
      (s.freezePins (s.freezeArmIndex j.val) z.1.1)).map (openArmPinnedSamplePath b.side s.armDuration.val ∘ Prod.snd) at h
  have hProj : Measurable (openArmPinnedSamplePath b.side s.armDuration.val ∘ (Prod.snd : Arm → OpenArmPinnedSample)) := hMeas
  rw [← Kernel.map_apply _ hProj, openArmTaggedLiftedPinnedKernel_map_path] at h
  exact h

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
set_option maxHeartbeats 900000 in
/-- The mean used in the positive expansion is exactly the canonical
mutual mean on the two independent projected accepted paths. -/
theorem integral_freezeMutualDeficit_eq_projected_pair (z : Z) (e : s.MutualEdge F) (he : ¬e.IsDiag) :
    let T := s.freezeMutualTimes F e
    (∫ a, s.freezeMutualDeficit F v e (fun j ↦ a j.val) ∂normalized z) =
      ∫ p, openArmCanonicalPairDeficit b.side v T.overlap T.phase p
        ∂(projected z e.out.1).prod (projected z e.out.2) := by
  intro T
  let Q (u : RemainingArm F → Arm) := (liftPath s (u e.out.1), liftPath s (u e.out.2))
  let D := openArmCanonicalPairDeficit b.side v T.overlap T.phase
  have hNe : e.out.1 ≠ e.out.2 := by
    intro h
    have hD := Sym2.mk_isDiag_iff.mpr h
    rw [show s(e.out.1, e.out.2) = e from Quot.out_eq e] at hD
    exact he hD
  have hEval (j : RemainingArm F) : Measurable (fun u : RemainingArm F → Arm ↦ liftPath s (u j)) :=
    (measurable_liftPath s).comp (measurable_pi_apply j)
  have hQ : Measurable Q := (hEval _).prodMk (hEval _)
  have hInd : iIndepFun (fun (j : RemainingArm F) (u : RemainingArm F → Arm) ↦ liftPath s (u j)) (normalized z) :=
    iIndepFun_pi (fun _ ↦ (measurable_liftPath s).aemeasurable)
  have hMap (j : RemainingArm F) : (normalized z).map (fun u ↦ liftPath s (u j)) = projected z j := by
    rw [show (fun u : RemainingArm F → Arm ↦ liftPath s (u j)) = liftPath s ∘ Function.eval j from rfl,
      ← Measure.map_map (measurable_liftPath s) (measurable_pi_apply j)]
    exact congrArg (fun m : Measure Arm ↦ m.map (liftPath s)) (measurePreserving_eval (norm z) j).map_eq
  have hPair : (normalized z).map Q = (projected z e.out.1).prod (projected z e.out.2) := by
    change (normalized z).map (fun u ↦ (liftPath s (u e.out.1), liftPath s (u e.out.2))) = _
    rw [(hInd.indepFun hNe).map_prod_eq_prod_map_map (hEval _).aemeasurable (hEval _).aemeasurable, hMap, hMap]
  have := T.sfinite_phase
  have hD : Measurable D := measurable_openArmCanonicalPairDeficit b.side v T.closed_overlap T.phase
  rw [← hPair, integral_map hQ.aemeasurable hD.aestronglyMeasurable]
  rfl

/-- An accepted nonzero fibre projects to paths confined to their own
observed anchor, using the actual geometric test. -/
theorem physicalFreezeNormalizedPath_confined_ae (z : Z) (j : RemainingArm F) (hMass : tested z j univ ≠ 0) :
    ∀ᵐ γ ∂projected z j, γ ∈ deletionArmConfined b.side (s.observedFreezeAnchor F z.1.1 j) (10 * r) := by
  let G := s.physicalFreezeGeometry r reg clearance cap visitors fill
  let T := G.allowedArms Finset.univ F s.physicalFreezeEnds fill z j
  have hT : MeasurableSet T := measurable_prodMk_left (x := z)
    (s.measurableSet_physicalAllowed F r reg clearance cap visitors fill j)
  have hDom : tested z j ≪ (s.liftedFreezeArmKernel j.val z.1).restrict T := withDensity_absolutelyContinuous _ _
  have hAllowed : ∀ᵐ a ∂tested z j, a ∈ T := hDom.ae_le (ae_restrict_mem hT)
  have hAnchor : ∀ᵐ a ∂tested z j, openArmPhysicalAnchor b.side a = s.observedFreezeAnchor F z.1.1 j :=
    (Measure.absolutelyContinuous_of_le (s.physicalFreezeTestedArmMeasure_le F v r reg clearance cap visitors fill z j)).ae_le
      ((s.liftedFreezeArmKernel_anchor_ae F z.1 j).mono (fun _ h ↦ h.2))
  unfold physicalFreezeNormalizedPath
  rw [physicalFreezeNormalizedArm, ite_eq_right hMass]
  apply (ae_map_iff (measurable_liftPath s).aemeasurable (measurableSet_deletionArmConfined ..)).mpr
  apply Measure.ae_smul_measure
  filter_upwards [hAllowed, hAnchor] with a ha hp
  have hConf := (s.confinement_and_cap_of_physicalAllowed F r reg clearance cap visitors fill z j a hp ha).1
  intro t
  change torusDistance b.side (s.observedFreezeAnchor F z.1.1 j) (openArmPinnedSamplePath b.side s.armDuration.val a.2 t 0) ≤ 10 * r
  rw [openArmPinnedSamplePath_apply, ← hp]
  exact torusDistance_projected_leg_le_of_confined b.side hConf t

end
end BoseEinstein.OpenArmWholePeriodStitch
