import BoseEinstein.OpenArmCanonicalPinnedKernel
import BoseEinstein.OpenArmPhysicalFreezeTests
import BoseEinstein.DeletionTransportArmWindingComparison
import Mathlib.Probability.Kernel.Composition.Prod

/-! # Canonical windings and lifted pinned arm samples -/

namespace BoseEinstein

open Filter MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1000000 in
private theorem measurable_openArmPinnedWindingDisplacement (b : Box) :
    Measurable (fun q : LabelledEndpoints b × LoopBranch b ↦ windingDisplacement b q.1 q.2.1) := by
  let f (q : LabelledEndpoints b × (Direction b → ℤ)) := windingDisplacement b q.1 q.2
  have hf : Measurable f := measurable_from_prod_countable_left (fun n ↦ measurable_windingDisplacement b n)
  have hm : Measurable (fun q : LabelledEndpoints b × LoopBranch b ↦ (q.1, q.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  exact hf.comp hm

private theorem measurable_openArmPinnedWindingDensity (b : Box) (t : ℝ) :
    Measurable (Function.uncurry fun (e : LabelledEndpoints b) (r : LoopBranch b) ↦
      (bridgeEndpointKernel b t (fun _ ↦ 1) e)⁻¹ * freeLoopBranchWeight b t e r) :=
  ((measurable_bridgeEndpointKernel b t measurable_const).inv.comp measurable_fst).mul
    ((measurable_displacementPDF b t).comp (measurable_openArmPinnedWindingDisplacement b))

/-- The free endpoint law on the canonical winding and centered noise,
before forgetting the lift. -/
def openArmPinnedWindingKernel (b : Box) (t : ℝ) : Kernel (LabelledEndpoints b) (LoopBranch b) :=
  (Kernel.const (LabelledEndpoints b) (loopBranchReference b)).withDensity
    (fun e r ↦ (bridgeEndpointKernel b t (fun _ ↦ 1) e)⁻¹ * freeLoopBranchWeight b t e r)

theorem openArmPinnedWindingKernel_apply (b : Box) (t : ℝ) (e : LabelledEndpoints b) :
    openArmPinnedWindingKernel b t e =
      (bridgeEndpointKernel b t (fun _ ↦ 1) e)⁻¹ •
        (loopBranchReference b).withDensity (freeLoopBranchWeight b t e) := by
  rw [openArmPinnedWindingKernel, Kernel.withDensity_apply _ (measurable_openArmPinnedWindingDensity b t),
    Kernel.const_apply]
  exact withDensity_smul _ ((measurable_displacementPDF b t).comp
    ((measurable_openArmPinnedWindingDisplacement b).comp measurable_prodMk_left))

theorem map_openArmPinnedWindingKernel_loopBranchPath (b : Box) (t : ℝ) (e : LabelledEndpoints b) :
    (openArmPinnedWindingKernel b t e).map (loopBranchPath b t e) = freePinnedPathLaw b t e := by
  rw [openArmPinnedWindingKernel_apply, Measure.map_smul _
    (measurable_loopBranchPath_fixedEndpoints b t e).aemeasurable]
  rfl

theorem openArmPinnedWindingKernel_isMarkov (b : Box) {t : ℝ} (ht : 0 < t) :
    IsMarkovKernel (openArmPinnedWindingKernel b t) where
  isProbabilityMeasure e := by
    apply (Measure.isProbabilityMeasure_map_iff (measurable_loopBranchPath_fixedEndpoints b t e).aemeasurable).mp
    rw [map_openArmPinnedWindingKernel_loopBranchPath]
    exact isProbabilityMeasure_freePinnedPathLaw b ht e

/-- Choose the start in the half-open fundamental cube. The end in that
same lift is determined by the actual winding of the branch. -/
def openArmLiftedPinnedSample (L : SideLength) (e : LabelledEndpoints ⟨1, L⟩)
    (r : LoopBranch ⟨1, L⟩) : OpenArmPinnedSample :=
  let a := localTorusPositionLift L (e.1 0)
  (a, a + fun j ↦ windingDisplacement ⟨1, L⟩ e r.1 (0, j), fun j ↦ r.2 (0, j))

theorem measurable_openArmLiftedPinnedSample (L : SideLength) :
    Measurable (Function.uncurry (openArmLiftedPinnedSample L)) := by
  let S := LabelledEndpoints ⟨1, L⟩ × LoopBranch ⟨1, L⟩
  have ha : Measurable (fun q : S ↦ localTorusPositionLift L (q.1.1 0)) :=
    (measurePreserving_localTorusPositionLift L).measurable.comp ((measurable_pi_apply 0).comp measurable_fst.fst)
  have hd : Measurable (fun q : S ↦ fun j : Fin 3 ↦ windingDisplacement ⟨1, L⟩ q.1 q.2.1 (0, j)) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (0, j)).comp
      (measurable_openArmPinnedWindingDisplacement ⟨1, L⟩)
  have hβ : Measurable (fun q : S ↦ fun j : Fin 3 ↦ q.2.2 (0, j)) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (0, j)).comp measurable_snd.snd
  exact ha.prodMk ((ha.add hd).prodMk hβ)

theorem measurable_openArmLiftedPinnedSample_at (L : SideLength) (e : LabelledEndpoints ⟨1, L⟩) :
    Measurable (openArmLiftedPinnedSample L e) :=
  (measurable_openArmLiftedPinnedSample L).comp measurable_prodMk_left

@[simp] theorem openArmLiftedPinnedSample_start (L : SideLength) (e : LabelledEndpoints ⟨1, L⟩)
    (r : LoopBranch ⟨1, L⟩) : localTorusPositionProject L (openArmLiftedPinnedSample L e r).1 = e.1 0 :=
  localTorusPositionProject_lift L (e.1 0)

@[simp] theorem openArmLiftedPinnedSample_end (L : SideLength) (e : LabelledEndpoints ⟨1, L⟩)
    (r : LoopBranch ⟨1, L⟩) : localTorusPositionProject L (openArmLiftedPinnedSample L e r).2.1 = e.2 0 := by
  have h := congrFun (displaceConfiguration_windingDisplacement ⟨1, L⟩ e r.1) (0 : Fin 1)
  change localTorusPositionProject L (localTorusPositionLift L (e.1 0) +
    fun j ↦ windingDisplacement ⟨1, L⟩ e r.1 (0, j)) = _
  rw [localTorusPositionProject_add, localTorusPositionProject_lift]
  exact h

/-- Project the actual pinned leg and keep its normalized time. -/
def openArmPinnedSamplePath (L : SideLength) (t : ℝ) (p : OpenArmPinnedSample) : ConfigurationPath 1 L :=
  deletionArmProjectedLift L t p.1 p.2.1 true p.2.2

theorem openArmPinnedSamplePath_apply (L : SideLength) (t : ℝ) (p : OpenArmPinnedSample) (s : Time) :
    openArmPinnedSamplePath L t p s 0 = localTorusPositionProject L (leg t p.1 p.2.1 p.2.2 s) :=
  funext (deletionArmProjectedLift_apply L t p.1 p.2.1 true p.2.2 s 0)

theorem measurable_openArmPinnedSamplePath (L : SideLength) (t : ℝ) :
    Measurable (openArmPinnedSamplePath L t) := by
  have hz : Measurable (fun p : OpenArmPinnedSample ↦ fun i : Fin 1 × Fin 3 ↦ p.2.1 i.2 - p.1 i.2) :=
    measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i.2).comp measurable_snd.fst).sub
      ((measurable_pi_apply i.2).comp measurable_fst)
  have hn : Measurable (fun p : OpenArmPinnedSample ↦ fun i : Fin 1 × Fin 3 ↦ p.2.2 i.2) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.2).comp measurable_snd.snd
  have ha : Measurable (fun p : OpenArmPinnedSample ↦ fun _ : Fin 1 ↦ localTorusPositionProject L p.1) :=
    measurable_pi_iff.mpr fun _ ↦ (continuous_localTorusPositionProject L).measurable.comp measurable_fst
  exact (continuous_bridgeTrajectory ⟨1, L⟩ t).measurable.comp ((hz.prodMk hn).prodMk ha)

/-- The actual projected leg is the original canonical branch path at
each winding and each noise, even before integrating the branch law. -/
theorem openArmPinnedSamplePath_liftedPinnedSample (L : SideLength) (t : ℝ)
    (e : LabelledEndpoints ⟨1, L⟩) (r : LoopBranch ⟨1, L⟩) :
    openArmPinnedSamplePath L t (openArmLiftedPinnedSample L e r) = loopBranchPath ⟨1, L⟩ t e r := by
  ext s i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change (openArmPinnedSamplePath L t (openArmLiftedPinnedSample L e r) s 0) j = _
  rw [openArmPinnedSamplePath_apply]
  let a := localTorusPositionLift L (e.1 0)
  let d := windingDisplacement ⟨1, L⟩ e r.1
  change ((mean a (a + fun j ↦ d (0, j)) s j + Real.sqrt (2 * t) * r.2 (0, j) s : ℝ) : AddCircle L.val) =
    e.1 0 j + ((((s : ℝ) * d (0, j) + Real.sqrt (2 * t) * r.2 (0, j) s) : ℝ) : AddCircle L.val)
  have h : (mean a (a + fun j ↦ d (0, j)) s j + Real.sqrt (2 * t) * r.2 (0, j) s) =
      a j + ((s : ℝ) * d (0, j) + Real.sqrt (2 * t) * r.2 (0, j) s) := by
    unfold mean
    rw [Pi.add_apply]
    ring
  rw [h, AddCircle.coe_add, show (a j : AddCircle L.val) = e.1 0 j from project_liftedCoordinate L _]

/-- The normalized lifted arm prior at pinned torus endpoints. -/
def openArmLiftedPinnedKernel (L : SideLength) {t : ℝ} (ht : 0 < t) :
    Kernel (LabelledEndpoints ⟨1, L⟩) OpenArmPinnedSample :=
  have := openArmPinnedWindingKernel_isMarkov ⟨1, L⟩ ht
  (Kernel.id ×ₖ openArmPinnedWindingKernel ⟨1, L⟩ t).map (Function.uncurry (openArmLiftedPinnedSample L))

instance openArmLiftedPinnedKernel_isMarkov (L : SideLength) {t : ℝ} (ht : 0 < t) :
    IsMarkovKernel (openArmLiftedPinnedKernel L ht) := by
  have := openArmPinnedWindingKernel_isMarkov ⟨1, L⟩ ht
  exact Kernel.IsMarkovKernel.map _ (measurable_openArmLiftedPinnedSample L)

theorem openArmLiftedPinnedKernel_apply (L : SideLength) {t : ℝ} (ht : 0 < t)
    (e : LabelledEndpoints ⟨1, L⟩) : openArmLiftedPinnedKernel L ht e =
      (openArmPinnedWindingKernel ⟨1, L⟩ t e).map (openArmLiftedPinnedSample L e) := by
  have := openArmPinnedWindingKernel_isMarkov ⟨1, L⟩ ht
  rw [openArmLiftedPinnedKernel, Kernel.map_apply _ (measurable_openArmLiftedPinnedSample L), Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod, Measure.map_map (measurable_openArmLiftedPinnedSample L) measurable_prodMk_left]
  rfl

/-- Projecting the lifted prior gives exactly the normalized canonical
pinned bridge law, with every winding included. -/
theorem map_openArmLiftedPinnedKernel_path (L : SideLength) {t : ℝ} (ht : 0 < t)
    (e : LabelledEndpoints ⟨1, L⟩) :
    (openArmLiftedPinnedKernel L ht e).map (openArmPinnedSamplePath L t) = freePinnedPathLaw ⟨1, L⟩ t e := by
  rw [openArmLiftedPinnedKernel_apply, Measure.map_map (measurable_openArmPinnedSamplePath L t)
    (measurable_openArmLiftedPinnedSample_at L e)]
  exact (congrArg (fun f ↦ (openArmPinnedWindingKernel ⟨1, L⟩ t e).map f)
    (funext (openArmPinnedSamplePath_liftedPinnedSample L t e))).trans
      (map_openArmPinnedWindingKernel_loopBranchPath ⟨1, L⟩ t e)

theorem openArmLiftedPinnedKernel_map_path (L : SideLength) {t : ℝ} (ht : 0 < t) :
    (openArmLiftedPinnedKernel L ht).map (openArmPinnedSamplePath L t) = freePinnedPathKernel ⟨1, L⟩ t := by
  ext e : 1
  rw [Kernel.map_apply _ (measurable_openArmPinnedSamplePath L t)]
  exact map_openArmLiftedPinnedKernel_path L ht e

/-- The sampled lift retains the two original pins after projection. -/
theorem openArmLiftedPinnedKernel_pins_ae (L : SideLength) {t : ℝ} (ht : 0 < t)
    (e : LabelledEndpoints ⟨1, L⟩) : ∀ᵐ p ∂openArmLiftedPinnedKernel L ht e,
      localTorusPositionProject L p.1 = e.1 0 ∧ localTorusPositionProject L p.2.1 = e.2 0 := by
  rw [openArmLiftedPinnedKernel_apply]
  have hMeas := measurable_openArmLiftedPinnedSample_at L e
  have hSet : MeasurableSet {p : OpenArmPinnedSample | localTorusPositionProject L p.1 = e.1 0 ∧
      localTorusPositionProject L p.2.1 = e.2 0} :=
    (measurableSet_eq_fun ((continuous_localTorusPositionProject L).measurable.comp measurable_fst) measurable_const).inter
      (measurableSet_eq_fun ((continuous_localTorusPositionProject L).measurable.comp measurable_snd.fst) measurable_const)
  exact (ae_map_iff hMeas.aemeasurable hSet).mpr (ae_of_all _ fun r ↦
    ⟨openArmLiftedPinnedSample_start L e r, openArmLiftedPinnedSample_end L e r⟩)

/-- The three noise coordinates remain centered at both endpoints under
the normalized winding law. -/
theorem openArmLiftedPinnedKernel_noise_endpoints_ae (L : SideLength) {t : ℝ} (ht : 0 < t)
    (e : LabelledEndpoints ⟨1, L⟩) : ∀ᵐ p ∂openArmLiftedPinnedKernel L ht e,
      ∀ j : Fin 3, p.2.2 j 0 = 0 ∧ p.2.2 j 1 = 0 := by
  let b : Box := ⟨1, L⟩
  have hNoise : ∀ᵐ β : CoordinatePaths 1 ∂coordinateBridge 1,
      ∀ j : Fin 3, β (0, j) 0 = 0 ∧ β (0, j) 1 = 0 :=
    (coordinateBridge_endpoints 1).mono (fun _ h j ↦ h (0, j))
  have hBranch : ∀ᵐ r : LoopBranch b ∂loopBranchReference b,
      ∀ j : Fin 3, r.2 (0, j) 0 = 0 ∧ r.2 (0, j) 1 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := (Measure.count : Measure (Direction b → ℤ)))
      (ν := coordinateBridge 1)).ae hNoise
  have hAC : openArmPinnedWindingKernel b t e ≪ loopBranchReference b := by
    rw [openArmPinnedWindingKernel_apply]
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  rw [openArmLiftedPinnedKernel_apply]
  have hMeas := measurable_openArmLiftedPinnedSample_at L e
  have hSet : MeasurableSet {p : OpenArmPinnedSample | ∀ j : Fin 3, p.2.2 j 0 = 0 ∧ p.2.2 j 1 = 0} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    have hEval (s : Time) : Measurable (fun p : OpenArmPinnedSample ↦ p.2.2 j s) :=
      (continuous_eval_const s).measurable.comp ((measurable_pi_apply j).comp measurable_snd.snd)
    exact (measurableSet_eq_fun (hEval 0) measurable_const).inter
      (measurableSet_eq_fun (hEval 1) measurable_const)
  exact (ae_map_iff hMeas.aemeasurable hSet).mpr (hAC.ae_le hBranch)

/-- Attach a fixed arm tag to the physical sample used by the freezing
rules. The tag has no effect on the projected path. -/
def openArmTaggedLiftedPinnedKernel {B : Type*} [MeasurableSpace B] (tag : B)
    (L : SideLength) {t : ℝ} (ht : 0 < t) :
    Kernel (LabelledEndpoints ⟨1, L⟩) (OpenArmPhysicalArm B) :=
  (openArmLiftedPinnedKernel L ht).map (Prod.mk tag)

instance openArmTaggedLiftedPinnedKernel_isMarkov {B : Type*} [MeasurableSpace B] (tag : B)
    (L : SideLength) {t : ℝ} (ht : 0 < t) : IsMarkovKernel (openArmTaggedLiftedPinnedKernel tag L ht) :=
  Kernel.IsMarkovKernel.map _ measurable_prodMk_left

theorem openArmTaggedLiftedPinnedKernel_map_path {B : Type*} [MeasurableSpace B] (tag : B)
    (L : SideLength) {t : ℝ} (ht : 0 < t) :
    (openArmTaggedLiftedPinnedKernel tag L ht).map (openArmPinnedSamplePath L t ∘ Prod.snd) =
      freePinnedPathKernel ⟨1, L⟩ t := by
  ext e : 1
  have hm : Measurable (openArmPinnedSamplePath L t ∘ (Prod.snd : OpenArmPhysicalArm B → OpenArmPinnedSample)) :=
    (measurable_openArmPinnedSamplePath L t).comp measurable_snd
  rw [openArmTaggedLiftedPinnedKernel, Kernel.map_apply _ hm, Kernel.map_apply _ measurable_prodMk_left,
    Measure.map_map hm measurable_prodMk_left]
  exact map_openArmLiftedPinnedKernel_path L ht e

end
end BoseEinstein
