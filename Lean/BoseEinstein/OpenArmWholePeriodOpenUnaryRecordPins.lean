import BoseEinstein.OpenArmWholePeriodOpenUnaryPinGap

/-! Endpoint support of the actual root-removed lifted record prior. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped Classical ENNReal

open private rootRemovedExteriorKernel rootRemovedFrozenKernel from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates
open private exteriorLiftOne exteriorLiftOne_apply exteriorHeat from BoseEinstein.OpenArmWholePeriodExteriorLifts
open private insertOpenRootExterior from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exposed] [Fintype s.Exterior]

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "T" => s.armDuration.val
local notation "H" => s.halfTime.val

private theorem measurableSet_labelledEndpoints_eq {A : Type*} [MeasurableSpace A]
    {f g : A → LabelledEndpoints ⟨1,b.side⟩} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {z | f z = g z} := by
  let E := {z | (f z).1 0 = (g z).1 0} ∩ {z | (f z).2 0 = (g z).2 0}
  have hm : MeasurableSet E :=
    (measurableSet_eq_fun ((measurable_pi_apply 0).comp hf.fst) ((measurable_pi_apply 0).comp hg.fst)).inter
    (measurableSet_eq_fun ((measurable_pi_apply 0).comp hf.snd) ((measurable_pi_apply 0).comp hg.snd))
  convert hm using 1
  ext z
  change f z = g z ↔ (f z).1 0 = (g z).1 0 ∧ (f z).2 0 = (g z).2 0
  constructor
  · intro h
    rw [h]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h₀,h₁⟩
    exact Prod.ext (funext fun i ↦ (Fin.eq_zero i).symm ▸ h₀) (funext fun i ↦ (Fin.eq_zero i).symm ▸ h₁)

private theorem measurable_pathPins (t₀ : ℝ) :
    Measurable (fun p : OpenArmPinnedSample ↦ (openArmPinnedSamplePath b.side t₀ p 0,
      openArmPinnedSamplePath b.side t₀ p 1)) :=
  (((continuous_eval_const (0 : Time)).measurable).comp (measurable_openArmPinnedSamplePath b.side t₀)).prodMk
    (((continuous_eval_const (1 : Time)).measurable).comp (measurable_openArmPinnedSamplePath b.side t₀))

omit [Fintype s.Exposed] [Fintype s.Exterior] in
private theorem exteriorLift_pathPins_ae (y : s.ExposedArray) (q : s.Exterior) :
    ∀ᵐ p ∂exteriorLiftOne s q y,
      (openArmPinnedSamplePath b.side H p 0, openArmPinnedSamplePath b.side H p 1) =
        s.exteriorEndpoints y q := by
  rw [exteriorLiftOne_apply]
  apply Measure.ae_smul_measure
  have hM := measurable_openArmPinnedSamplePath b.side H
  have hE : MeasurableSet {γ : ConfigurationPath 1 b.side |
      (γ 0, γ 1) = s.exteriorEndpoints y q} :=
    measurableSet_labelledEndpoints_eq ((continuous_eval_const (0 : Time)).measurable.prodMk
      (continuous_eval_const (1 : Time)).measurable) measurable_const
  apply (ae_map_iff hM.aemeasurable hE).mp
  rw [map_openArmLiftedPinnedKernel_path b.side s.halfTime.property]
  exact freePinnedPathLaw_endpoints_ae ⟨1,b.side⟩ H (s.exteriorEndpoints y q)

omit [Fintype s.Exposed] [Fintype s.Exterior] in
private theorem freezeArm_chronologicalPathPins_ae (y : s.LiftedExterior) (j : s.Active × Fin 2) :
    ∀ᵐ p ∂s.liftedFreezeArmKernel j y,
      let γ := s.chronologicalFreezeArm (s.freezeArmIndex j) p
      (γ 0, γ 1) = s.armEndpoints y.1 (s.freezeArmIndex j) := by
  let a := s.freezeArmIndex j
  have hM := s.measurable_chronologicalFreezeArm a
  have hE : MeasurableSet {γ : ConfigurationPath 1 b.side |
      (γ 0, γ 1) = s.armEndpoints y.1 a} :=
    measurableSet_labelledEndpoints_eq ((continuous_eval_const (0 : Time)).measurable.prodMk
      (continuous_eval_const (1 : Time)).measurable) measurable_const
  apply (ae_map_iff hM.aemeasurable hE).mp
  rw [liftedFreezeArmKernel, Kernel.comap_apply, s.map_freezeArmKernel_chronological]
  exact freePinnedPathLaw_endpoints_ae ⟨1,b.side⟩ T (s.armEndpoints y.1 a)

set_option maxHeartbeats 950000 in
/-- Every actually retained exterior lift has its chronological pins
even when either root endpoint is prescribed separately. -/
theorem rootRemovedExteriorMeasure_pathPins_ae (x : Torus b.side) :
    ∀ᵐ z ∂s.rootRemovedExteriorMeasure t.root, ∀ q : s.Exterior,
      (openArmPinnedSamplePath b.side H (z.2 q) 0, openArmPinnedSamplePath b.side H (z.2 q) 1) =
        s.exteriorEndpoints (insertOpenRootExterior s t.root x z).1 q := by
  unfold rootRemovedExteriorMeasure
  apply Measure.ae_compProd_of_ae_ae
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro q
    exact measurableSet_labelledEndpoints_eq ((measurable_pathPins H).comp ((measurable_pi_apply q).comp measurable_snd))
      ((s.measurable_exteriorEndpoints q).comp ((s.splitRootExposed t.root).symm.measurable.comp
        (measurable_const.prodMk measurable_fst)))
  · filter_upwards with z
    rw [ae_all_iff]
    intro q
    let y := (s.splitRootExposed t.root).symm (0,z)
    have hPins := exteriorLift_pathPins_ae s y q
    have h := (Measure.quasiMeasurePreserving_eval (fun i ↦ exteriorLiftOne s i y) q).ae hPins
    unfold rootRemovedExteriorKernel
    rw [Kernel.comap_apply]
    change ∀ᵐ p ∂Measure.pi (fun i ↦ exteriorLiftOne s i y),
      (openArmPinnedSamplePath b.side H (p q) 0, openArmPinnedSamplePath b.side H (p q) 1) =
        s.exteriorEndpoints ((s.splitRootExposed t.root).symm (x,z)) q
    rw [s.exteriorEndpoints_insertRootExposed t.root x 0 z q]
    exact h

set_option maxHeartbeats 500000 in
/-- The full frozen arm paths also retain their two chronological
endpoints in the unweighted root-removed prior. -/
theorem rootRemovedFreezeRecordMeasure_frozen_pathPins_ae (x : Torus b.side) :
    ∀ᵐ z ∂s.rootRemovedFreezeRecordMeasure F t.root, ∀ j : FrozenArm F,
      let γ := s.chronologicalFreezeArm (s.freezeArmIndex j.val) (z.2 j)
      (γ 0, γ 1) = s.armEndpoints (insertOpenRootExterior s t.root x z.1).1 (s.freezeArmIndex j.val) := by
  unfold rootRemovedFreezeRecordMeasure
  apply Measure.ae_compProd_of_ae_ae
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    let a := s.freezeArmIndex j.val
    have hPath : Measurable (fun z : Z ↦ s.chronologicalFreezeArm a (z.2 j)) :=
      (s.measurable_chronologicalFreezeArm a).comp ((measurable_pi_apply j).comp measurable_snd)
    have hEval : Measurable (fun γ : ConfigurationPath 1 b.side ↦ (γ 0, γ 1)) :=
      (continuous_eval_const (0 : Time)).measurable.prodMk (continuous_eval_const (1 : Time)).measurable
    exact measurableSet_labelledEndpoints_eq (hEval.comp hPath)
      ((s.measurable_armEndpoints a).comp ((s.splitRootExposed t.root).symm.measurable.comp
        (measurable_const.prodMk measurable_fst.fst)))
  · filter_upwards with z
    rw [ae_all_iff]
    intro j
    let a := s.freezeArmIndex j.val
    let y := (s.splitRootLiftedExterior t.root).symm (z,0)
    have hz : a.1 ≠ t.root := fun h ↦ t.root_unfrozen (h ▸ j.property)
    have hMap : ((rootRemovedFrozenKernel s F t.root) z).map
        (fun p : FrozenArm F → s.FreezeArm ↦ p j) = s.liftedFreezeArmKernel j.val y := by
      rw [rootRemovedFrozenKernel, Kernel.comap_apply]
      exact openArmProductKernel_map_eval (fun q : FrozenArm F ↦ s.liftedFreezeArmKernel q.val) y j
    have hEqPins : s.freezePins a ((s.splitRootExposed t.root).symm (x,z.1)) =
        s.freezePins a ((s.splitRootExposed t.root).symm (0,z.1)) := by
      rw [s.freezePins_insertRootExposed, s.freezePins_insertRootExposed, dite_eq_right hz, dite_eq_right hz]
    have hEq : s.armEndpoints ((s.splitRootExposed t.root).symm (x,z.1)) a = s.armEndpoints y.1 a := by
      change _ = s.armEndpoints ((s.splitRootExposed t.root).symm (0,z.1)) a
      by_cases ha : a.2 = true
      · simpa only [freezePins, ha, ite_true] using hEqPins
      · simp only [freezePins, ha] at hEqPins
        exact Prod.swap_injective hEqPins
    have hVis : MeasurableSet {p : s.FreezeArm |
        let γ := s.chronologicalFreezeArm a p
        (γ 0, γ 1) = s.armEndpoints y.1 a} := by
      apply measurableSet_labelledEndpoints_eq _ measurable_const
      exact ((continuous_eval_const (0 : Time)).measurable.prodMk
        (continuous_eval_const (1 : Time)).measurable).comp (s.measurable_chronologicalFreezeArm a)
    have hAEMap : ∀ᵐ p ∂((rootRemovedFrozenKernel s F t.root) z).map
        (fun p : FrozenArm F → s.FreezeArm ↦ p j),
        (s.chronologicalFreezeArm a p 0, s.chronologicalFreezeArm a p 1) = s.armEndpoints y.1 a := by
      rw [hMap]
      exact freezeArm_chronologicalPathPins_ae s y j.val
    have hAE := (ae_map_iff (measurable_pi_apply j :
      Measurable (fun p : FrozenArm F → s.FreezeArm ↦ p j)).aemeasurable hVis).mp hAEMap
    have hEq' : s.armEndpoints (insertOpenRootExterior s t.root x z).1 (s.freezeArmIndex j.val) =
        s.armEndpoints y.1 a := hEq
    rw [hEq']
    exact hAE

end
end BoseEinstein.OpenArmWholePeriodStitch
