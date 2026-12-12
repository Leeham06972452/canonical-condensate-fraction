import BoseEinstein.CanonicalSubperiodJointProjectedArms
import BoseEinstein.CanonicalSubperiodTerminalPhysicalSiteTests
import BoseEinstein.WholePeriodArmQualityFromFreeze

/-! # The physical short-path population in projected joint coordinates -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OAI.HardSphere OAI.HardSphere.Wiener OpenArmSubperiodFreezeData
open scoped ENNReal Classical

noncomputable section

set_option synthInstance.maxSize 512

variable (b : Box) (v : Interaction) (T : Temperature)
local notation "I" => Fin b.particles
local notation "Arm" => I × Fin 2
local notation "Path" => ConfigurationPath 1 b.side
local notation "Lift" => CanonicalSubperiodArmArray b

/-- Count projected pairs in a common marked region whose two arms
both stay below the specified diameter. -/
def canonicalSubperiodProjectedShortCount (A : Set (Torus b.side)) (R : ℝ) (g : Arm → Path) : ℕ :=
  (Finset.univ.filter fun i : I ↦ g (i, 0) 1 0 ∈ A ∧ ∀ d, g (i, d) ∉ openArmProjectedDiameterFail b.side R).card

theorem measurable_canonicalSubperiodProjectedShortCount {A : Set (Torus b.side)} (hA : MeasurableSet A)
    (R : ℝ) : Measurable (canonicalSubperiodProjectedShortCount b A R) := by
  apply measurable_openArmFinsetCount
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.ofPred_and, Set.ofPred_forall]
  have hPos : Continuous (fun γ : Path ↦ γ 1 0) :=
    (continuous_apply (0 : Fin 1)).comp (continuous_eval_const (1 : Time))
  refine ((hPos.measurable.comp (measurable_pi_apply (i, (0 : Fin 2)))) hA).inter
    (MeasurableSet.iInter fun d ↦ ?_)
  change MeasurableSet ((fun g : Arm → Path ↦ g (i, d)) ⁻¹' (openArmProjectedDiameterFail b.side R)ᶜ)
  exact (measurable_pi_apply (i, d)) (measurableSet_openArmProjectedDiameterFail b.side R).compl

theorem canonicalSubperiodProjectedShortCount_relabel (A : Set (Torus b.side)) (R : ℝ)
    (ρ : Equiv.Perm I) (g : Arm → Path) :
    canonicalSubperiodProjectedShortCount b A R (g ∘ fun j ↦ (ρ j.1, j.2)) =
      canonicalSubperiodProjectedShortCount b A R g := by
  unfold canonicalSubperiodProjectedShortCount
  refine Finset.card_bij (fun i _ ↦ ρ i) (fun i hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩) (fun _ _ _ _ h ↦ ρ.injective h) ?_
  intro i hi
  refine ⟨ρ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ρ.apply_symm_apply i⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using (Finset.mem_filter.mp hi).2

variable (l : ℝ) {r : ℝ} (hr : 0 < r) (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "project" => openArmProjectTaggedArmArray b.side r

set_option maxHeartbeats 1400000 in
/-- Before freezing, the actual lifted short-pair count is recovered
from the jointly projected arms below the torus injectivity bound. -/
theorem canonicalSubperiodShortTerminalMarks_card_eq_projected_ae
    (hRadius : 0 ≤ radius) (hSide : radius / 8 < b.side.val / 2) (A : Set (Torus b.side)) :
    ∀ᵐ p : Lift ∂canonicalSubperiodLiftedMeasure b v T l hr,
      (canonicalSubperiodShortTerminalMarks b D A p).card =
        canonicalSubperiodProjectedShortCount b A (radius / 8) (project p.2) := by
  unfold canonicalSubperiodLiftedMeasure
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro τ _
  rw [ae_finsetSum_measure_iff]
  intro σ _
  have hAC : canonicalSubperiodLiftedBranchMeasure b v l hr τ σ ≪
      (subperiodOuterRecordLaw b l) ⊗ₘ openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ) :=
    withDensity_absolutelyContinuous _ _
  filter_upwards [canonicalSubperiodRecordFits_ae b hr τ σ radius regularity clearance anchorCap visitorCap _ _ hAC]
    with p hFit
  have hProject (j : Arm) (s : Time) :
      project p.2 j s 0 = localTorusPositionProject b.side ((D).armPath (canonicalSubperiodFreezeSample b p) j s) :=
    openArmPinnedSamplePath_apply b.side r (p.2 j).2 s
  have hEndpoint (i : I) : project p.2 (i, 0) 1 0 = p.1.1.2 i := by
    rw [hProject, (D).armPath_one hFit, hFit.endpoint i 0]
    rfl
  have hShort (i : I) : (D).shortArmPair (canonicalSubperiodFreezeSample b p) i ↔
      ∀ d, project p.2 (i, d) ∉ openArmProjectedDiameterFail b.side (radius / 8) := by
    constructor
    · rintro h d ⟨s, u, hdist⟩
      rw [hProject, hProject] at hdist
      exact hdist.not_ge ((torusDistance_project_le_openArmLiftedNorm b.side _ _).trans (h d u s))
    · intro h d s u
      by_contra! hf
      obtain ⟨w, hw⟩ := exists_torusDistance_gt_of_liftedDistance_gt b.side (by positivity : 0 ≤ radius / 8)
        hSide ((D).armPath (canonicalSubperiodFreezeSample b p) (i, d)) hf
      exact h d ⟨w, u, by rw [hProject, hProject]; exact hw⟩
  unfold canonicalSubperiodProjectedShortCount
  congr 1
  ext i
  simp [canonicalSubperiodShortTerminalMarks, mem_localCellLabels, hEndpoint i, hShort i]

/-- The original short-path shortage is precisely the same measure event
on the terminal two-arm projection of the original canonical loop. -/
theorem measure_canonicalSubperiodShortage_eq_jointProjectedArms
    (hl : 0 < l) (ht : l + r = T.val⁻¹ / 2)
    (hRadius : 0 ≤ radius) (hSide : radius / 8 < b.side.val / 2)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) (quota : ℝ) :
    canonicalSubperiodLiftedMeasure b v T l hr
      {p | ((canonicalSubperiodShortTerminalMarks b D A p).card : ℝ) < quota} =
    canonicalLoopMeasure b v T
      {p | (canonicalSubperiodProjectedShortCount b A (radius / 8)
        (canonicalLoopTerminalArmArray b (T.val⁻¹ / 2) (subperiodCutTime l r hl hr) p) : ℝ) < quota} := by
  let W : Set (Arm → Path) := {g | (canonicalSubperiodProjectedShortCount b A (radius / 8) g : ℝ) < quota}
  have hW : MeasurableSet W := measurableSet_lt
    ((Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_canonicalSubperiodProjectedShortCount b hA (radius / 8))) measurable_const
  let f := W.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hW
  have hNames (ρ : Equiv.Perm I) (g : Arm → Path) : f (g ∘ fun j ↦ (ρ j.1, j.2)) = f g := by
    simp [f, W, Set.indicator_apply, canonicalSubperiodProjectedShortCount_relabel]
  have hTransport := lintegral_canonicalSubperiodLiftedMeasure_jointProjectedArms b v T hl hr ht hf hNames
  let projectLift (p : Lift) := project p.2
  let projectLoop := canonicalLoopTerminalArmArray b (T.val⁻¹ / 2) (subperiodCutTime l r hl hr)
  have hLift : Measurable projectLift := (measurable_openArmProjectTaggedArmArray b.side r).comp measurable_snd
  have hLoop := measurable_canonicalLoopTerminalArmArray b (T.val⁻¹ / 2) (subperiodCutTime l r hl hr)
  change (∫⁻ p, f (projectLift p) ∂canonicalSubperiodLiftedMeasure b v T l hr) =
    ∫⁻ p, f (projectLoop p) ∂canonicalLoopMeasure b v T at hTransport
  rw [← lintegral_map hf hLift, ← lintegral_map hf hLoop] at hTransport
  simp only [f, lintegral_indicator hW, setLIntegral_one, Measure.map_apply hLift hW,
    Measure.map_apply hLoop hW] at hTransport
  refine (measure_congr ?_).trans hTransport
  filter_upwards [canonicalSubperiodShortTerminalMarks_card_eq_projected_ae b v T l hr radius regularity clearance
    anchorCap visitorCap hRadius hSide A] with p h
  simp [W, projectLift, h]

end
end BoseEinstein



