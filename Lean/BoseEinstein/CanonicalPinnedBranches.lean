import BoseEinstein.FreePinnedPathLaw
import BoseEinstein.HalfPeriodBranchMarginal
import BoseEinstein.SingletonInteraction

/-!
# Canonical weights on pinned branches at fixed cuts
-/

namespace BoseEinstein

open Set MeasureTheory
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The interaction-weighted pinned bridge has its free normalization. -/
def interactionPinnedBranchMeasure (b : Box) (v : Interaction) (t : ℝ) (e : LabelledEndpoints b) :
    Measure (ConfigurationPath b.particles b.side) :=
  (freePinnedPathLaw b t e).withDensity (interactionPathWeight b v t)

theorem interactionPinnedBranchMeasure_hardSphere (b : Box) (a : {a : ℝ // 0 < a})
    (t : ℝ) (e : LabelledEndpoints b) :
    interactionPinnedBranchMeasure b (.hardSphere a) t e =
      (freePinnedPathLaw b t e).restrict (staysAllowed b.particles b.side a.val) :=
  withDensity_indicator_one (staysAllowed_open b.particles b.side a.val).measurableSet

private theorem isFiniteMeasure_interactionPinnedBranchMeasure (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (e : LabelledEndpoints b) : IsFiniteMeasure (interactionPinnedBranchMeasure b v t e) := by
  let μ := freePinnedPathLaw b t e
  let _ := isProbabilityMeasure_freePinnedPathLaw b ht e
  apply isFiniteMeasure_of_le μ
  calc
    _ ≤ μ.withDensity (fun _ ↦ 1) :=
      withDensity_mono (Filter.Eventually.of_forall (interactionPathWeight_le_one b v ht.le))
    _ = μ := by rw [withDensity_const, one_smul]

private theorem isFiniteMeasure_weightedLoopBranch (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (e : LabelledEndpoints b) :
    IsFiniteMeasure ((loopBranchReference b).withDensity (loopBranchWeight b v t e)) := by
  obtain ⟨C, hC, h⟩ := bridgeEndpointKernel_bounded b ht (interactionPathWeight_le_one b v ht.le)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_loopBranchWeight]
  exact (h e).trans_lt hC.lt_top

set_option maxHeartbeats 950000 in
/-- The winding and noise measure of one interacting branch pushes forward
to the weighted pinned path law times the free endpoint density. -/
theorem map_loopBranchWeight_eq_pinnedBranchMeasure (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (e : LabelledEndpoints b) :
    ((loopBranchReference b).withDensity (loopBranchWeight b v t e)).map (loopBranchPath b t e) =
      bridgeEndpointKernel b t (fun _ ↦ 1) e • interactionPinnedBranchMeasure b v t e := by
  let P := loopBranchPath b t e
  let d := freeLoopBranchWeight b t e
  let w := interactionPathWeight b v t
  let K := bridgeEndpointKernel b t (fun _ ↦ 1) e
  let μ := (loopBranchReference b).withDensity d
  have hP := measurable_loopBranchPath_fixedEndpoints b t e
  have hD : Measurable d :=
    (measurable_of_countable (fun n ↦ displacementPDF b t (windingDisplacement b e n))).comp measurable_fst
  have hw : Measurable w := measurable_interactionPathWeight b v t
  have hMap : MeasurePreserving P μ (μ.map P) := ⟨hP, rfl⟩
  obtain ⟨hPos, hTop⟩ := freeEndpointKernel_pos_ne_top b ht e
  have hScale : μ.map P = K • freePinnedPathLaw b t e := by
    change μ.map P = K • (K⁻¹ • μ.map P)
    rw [smul_smul, ENNReal.mul_inv_cancel (show K ≠ 0 from hPos.ne') (show K ≠ ∞ from hTop), one_smul]
  change ((loopBranchReference b).withDensity (d * (w ∘ P))).map P = _
  rw [withDensity_mul _ hD (hw.comp hP), map_withDensity_comp_of_preserving hMap hw, hScale,
    withDensity_smul_measure]
  rfl

set_option maxHeartbeats 950000 in
/-- Given the endpoints on each branch, the weighted path law has the
product of the two pinned factors. -/
theorem map_loopBranchPairWeight_eq_pinnedBranchMeasures (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (e₁ e₂ : LabelledEndpoints b) :
    (((loopBranchReference b).prod (loopBranchReference b)).withDensity
      (fun r ↦ loopBranchWeight b v t e₁ r.1 * loopBranchWeight b v t e₂ r.2)).map
      (Prod.map (loopBranchPath b t e₁) (loopBranchPath b t e₂)) =
      (bridgeEndpointKernel b t (fun _ ↦ 1) e₁ * bridgeEndpointKernel b t (fun _ ↦ 1) e₂) •
        (interactionPinnedBranchMeasure b v t e₁).prod (interactionPinnedBranchMeasure b v t e₂) := by
  let _ := isFiniteMeasure_weightedLoopBranch b v ht e₁
  let _ := isFiniteMeasure_weightedLoopBranch b v ht e₂
  let _ := isFiniteMeasure_interactionPinnedBranchMeasure b v ht e₂
  have h₁ := measurable_loopBranchPath_fixedEndpoints b t e₁
  have h₂ := measurable_loopBranchPath_fixedEndpoints b t e₂
  rw [← prod_withDensity (measurable_loopBranchWeight_at b v t e₁) (measurable_loopBranchWeight_at b v t e₂),
    ← Measure.map_prod_map _ _ h₁ h₂, map_loopBranchWeight_eq_pinnedBranchMeasure b v ht e₁,
    map_loopBranchWeight_eq_pinnedBranchMeasure b v ht e₂, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul]

set_option maxHeartbeats 1250000 in
/-- The canonical loop integral first integrates over the endpoints and
then uses the two interaction-weighted pinned branches. -/
theorem lintegral_fixedPermutationLoopMeasure_pinnedBranches (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (σ : Equiv.Perm (Fin b.particles))
    {f : LabelledEndpoints b × (ConfigurationPath b.particles b.side ×
      ConfigurationPath b.particles b.side) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f (p.1, singletonBathBranches b t (σ, p)) ∂fixedPermutationLoopMeasure b v t σ) =
      ∫⁻ e, let e' := (e.1, relabelConfiguration b σ e.2)
        (bridgeEndpointKernel b t (fun _ ↦ 1) e * bridgeEndpointKernel b t (fun _ ↦ 1) e') *
          ∫⁻ ω, f (e, ω) ∂(interactionPinnedBranchMeasure b v t e).prod (interactionPinnedBranchMeasure b v t e')
        ∂EndpointVolume b := by
  let F (p : LoopPathSample b) := f (p.1, singletonBathBranches b t (σ, p))
  have hF : Measurable F := hf.comp (measurable_fst.prodMk
    ((measurable_singletonBathBranches b t).comp (measurable_const.prodMk measurable_id)))
  let H (p : LoopPathSample b) := loopSampleWeight b v t σ p * F p
  have hH : Measurable H := (measurable_loopSampleWeight b v t σ).mul hF
  change (∫⁻ p, F p ∂fixedPermutationLoopMeasure b v t σ) = _
  rw [fixedPermutationLoopMeasure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_loopSampleWeight b v t σ) hF]
  change (∫⁻ p, H p ∂(EndpointVolume b).prod ((loopBranchReference b).prod (loopBranchReference b))) = _
  rw [lintegral_prod H hH.aemeasurable]
  apply lintegral_congr
  intro e
  let e' := (e.1, relabelConfiguration b σ e.2)
  let P := Prod.map (loopBranchPath b t e) (loopBranchPath b t e')
  let W (r : LoopBranch b × LoopBranch b) := loopBranchWeight b v t e r.1 * loopBranchWeight b v t e' r.2
  let μ := (loopBranchReference b).prod (loopBranchReference b)
  have hP : Measurable P := (measurable_loopBranchPath_fixedEndpoints b t e).prodMap
    (measurable_loopBranchPath_fixedEndpoints b t e')
  have hW : Measurable W := ((measurable_loopBranchWeight_at b v t e).comp measurable_fst).mul
    ((measurable_loopBranchWeight_at b v t e').comp measurable_snd)
  have hfE : Measurable (fun ω ↦ f (e, ω)) := hf.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ r, f (e, P r) ∂μ.withDensity W := by
      symm
      exact lintegral_withDensity_eq_lintegral_mul _ hW (hfE.comp hP)
    _ = ∫⁻ ω, f (e, ω) ∂(μ.withDensity W).map P := (lintegral_map hfE hP).symm
    _ = _ := by
      rw [map_loopBranchPairWeight_eq_pinnedBranchMeasures b v ht e e', lintegral_smul_measure]
      rfl

end
end BoseEinstein
