import BoseEinstein.StaticProbeSubperiodLifted
import BoseEinstein.OpenArmCanonicalSubperiodEndpointFactors

/-! The fixed-exterior conditional integrals for moving one root in the tilted cold law. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory OAI.HardSphere OAI.HardSphere.Wiener OpenArmFreezeContext
open scoped ENNReal

noncomputable section

abbrev SubperiodFrozenMarkSample (b : Box) (F : Finset (Fin b.particles)) :=
  (SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F) × (RemainingArm F → CanonicalSubperiodLift b)

/-- Keep the exterior and the frozen arms separate from the variable marks and their arms. -/
def splitTiltedSubperiodArms (b : Box) (F : Finset (Fin b.particles)) :
    CanonicalSubperiodArmArray b ≃ᵐ SubperiodFrozenMarkSample b F :=
  (exposeFrozenArmArray F).trans ((splitCanonicalSubperiodFrozenMarks b F).prodCongr (MeasurableEquiv.refl _))

/-- The conditional independent arm draws given the frozen record and the new mark positions. -/
def staticProbeRemainingArmKernel (b : Box) {r : ℝ} (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (F : Finset (Fin b.particles)) :
    Kernel (SubperiodFrozenMarkExterior b F × UnfrozenMarkPositions b F) (RemainingArm F → CanonicalSubperiodLift b) :=
  (openArmProductKernel (fun j : RemainingArm F ↦ canonicalSubperiodLiftKernel b hr τ σ j.val)).comap
    (Prod.fst ∘ (splitCanonicalSubperiodFrozenMarks b F).symm)
    (measurable_fst.comp (splitCanonicalSubperiodFrozenMarks b F).symm.measurable)

instance (b : Box) {r : ℝ} (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    (F : Finset (Fin b.particles)) : IsMarkovKernel (staticProbeRemainingArmKernel b hr τ σ F) := by
  unfold staticProbeRemainingArmKernel
  infer_instance

/-- The full interaction and source weights read from the original paths. -/
def staticProbeSubperiodPathWeight (b : Box) (v : Interaction) (l r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) (w : Torus b.side → ℝ) (p : CanonicalSubperiodArmArray b) : ℝ≥0∞ :=
  subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
      (fun _ _ (a : CanonicalSubperiodLift b) ↦ openArmPinnedSamplePath b.side r a.2)
      (subperiodOuterExterior b) v l r p *
    staticProbeSubperiodArrayFieldWeight b l r τ σ w (Prod.map id (openArmProjectTaggedArmArray b.side r) p)

theorem measurable_staticProbeSubperiodPathWeight (b : Box) (v : Interaction) (l r : ℝ)
    (τ σ : Equiv.Perm (Fin b.particles)) {w : Torus b.side → ℝ} (hw : Measurable w) :
    Measurable (staticProbeSubperiodPathWeight b v l r τ σ w) :=
  (measurable_subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
      (fun _ _ (a : CanonicalSubperiodLift b) ↦ openArmPinnedSamplePath b.side r a.2)
      (subperiodOuterExterior b) v l r
      (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)
      (measurable_subperiodOuterExterior b)).mul
    ((measurable_staticProbeSubperiodArrayFieldWeight b l r τ σ hw).comp
      (measurable_id.prodMap (measurable_openArmProjectTaggedArmArray b.side r)))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1500000 in
/-- Conditioning on the frozen record leaves ordinary mark volume and only the remaining pinned arms.
The frozen exterior heat factor is independent of the moved marks. -/
theorem lintegral_staticProbeSubperiodLiftedBranch_frozen (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
    {w : Torus b.side → ℝ} (hw : Measurable w)
    {G : SubperiodFrozenMarkSample b F → ℝ≥0∞} (hG : Measurable G) :
    let E := splitTiltedSubperiodArms b F
    let J := staticProbeRemainingArmKernel b hr τ σ F
    (∫⁻ p, G (E p) ∂staticProbeSubperiodLiftedBranch b v l hr τ σ w) =
      ∫⁻ e, ∫⁻ u, ∫⁻ a, canonicalSubperiodFrozenHeat b l r τ σ F e.1 *
          (∏ j : RemainingArm F, canonicalSubperiodArmHeat b r τ σ e.1.1 j.val
            (u ⟨j.val.1, j.property⟩)) *
          staticProbeSubperiodPathWeight b v l r τ σ w (E.symm ((e, u), a)) * G ((e, u), a)
        ∂J (e, u) ∂volume ∂canonicalSubperiodFrozenMarkPrior b l hr τ σ F := by
  intro E J
  let ν := subperiodOuterRecordLaw b l
  let κ := canonicalSubperiodLiftKernel b hr τ σ
  let μ := ν ⊗ₘ openArmProductKernel κ
  let ρ := (canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod (volume : Measure (UnfrozenMarkPositions b F))
  let W := staticProbeSubperiodPathWeight b v l r τ σ w
  let H := (subperiodOuterHeat b l r τ σ ∘ Prod.fst) * W
  have hν : IsFiniteMeasure ν := subperiodOuterRecordLaw_isFinite b hl
  have hκ (j : Fin b.particles × Fin 2) : IsMarkovKernel (κ j) := inferInstanceAs
    (IsMarkovKernel (canonicalSubperiodLiftKernel b hr τ σ j))
  have hρ : IsFiniteMeasure (canonicalSubperiodFrozenMarkPrior b l hr τ σ F) := by
    have := subperiodMarkExteriorPrior_isFinite b hl
    unfold canonicalSubperiodFrozenMarkPrior
    infer_instance
  have hJ : IsMarkovKernel J := inferInstanceAs (IsMarkovKernel (staticProbeRemainingArmKernel b hr τ σ F))
  have hH : Measurable H := ((measurable_subperiodOuterHeat b l r τ σ).comp measurable_fst).mul
    (measurable_staticProbeSubperiodPathWeight b v l r τ σ hw)
  have hm : MeasurePreserving E μ (ρ ⊗ₘ J) := by
    refine ⟨E.measurable, ?_⟩
    let E₀ := splitCanonicalSubperiodFrozenMarks b F
    let K : Kernel (SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b))
        (RemainingArm F → CanonicalSubperiodLift b) := (openArmProductKernel (fun j : RemainingArm F ↦ κ j.val)).comap Prod.fst measurable_fst
    let μ₀ := ν ⊗ₘ openArmProductKernel (fun j : FrozenArm F ↦ κ j.val)
    change μ.map ((E₀.prodCongr (MeasurableEquiv.refl _)) ∘ exposeFrozenArmArray F) = _
    rw [← Measure.map_map (E₀.prodCongr (MeasurableEquiv.refl _)).measurable
      (exposeFrozenArmArray F).measurable, map_compProd_exposeFrozenArmArray]
    change (μ₀ ⊗ₘ K).map _ = _
    rw [map_compProd_baseEquiv, (measurePreserving_splitCanonicalSubperiodFrozenMarks b hl hr τ σ F).map_eq]
    congr 1
  have hLaw : staticProbeSubperiodLiftedBranch b v l hr τ σ w = μ.withDensity H := by
    unfold staticProbeSubperiodLiftedBranch canonicalSubperiodLiftedBranchMeasure
    rw [← withDensity_mul]
    · congr 1
      funext p
      dsimp only [H, W, staticProbeSubperiodPathWeight, Pi.mul_apply, Function.comp_apply]
      exact mul_assoc _ _ _
    · exact ((measurable_subperiodOuterHeat b l r τ σ).comp measurable_fst).mul
        (measurable_subperiodFreezeWeight (subperiodCanonicalAssignment τ σ)
          (fun _ _ (a : CanonicalSubperiodLift b) ↦ openArmPinnedSamplePath b.side r a.2)
          (subperiodOuterExterior b) v l r
          (fun _ ↦ (measurable_openArmPinnedSamplePath b.side r).comp measurable_snd.snd)
          (measurable_subperiodOuterExterior b))
    · exact (measurable_staticProbeSubperiodArrayFieldWeight b l r τ σ hw).comp
        (measurable_id.prodMap (measurable_openArmProjectTaggedArmArray b.side r))
  change (∫⁻ p, (G ∘ E) p ∂_) = _
  rw [hLaw, lintegral_withDensity_eq_lintegral_mul _ hH (hG.comp E.measurable)]
  let f (p : SubperiodFrozenMarkSample b F) := H (E.symm p) * G p
  have hf : Measurable f := (hH.comp E.symm.measurable).mul hG
  have hf' : ∀ p, H p * G (E p) = f (E p) := fun p ↦ by simp [f]
  rw [show H * (G ∘ E) = f ∘ E from funext hf']
  change (∫⁻ p, f (E p) ∂μ) = _
  rw [← lintegral_map hf E.measurable, hm.map_eq, Measure.lintegral_compProd hf]
  change (∫⁻ p, (∫⁻ a, f (p, a) ∂J p) ∂ρ) = _
  rw [show ρ = (canonicalSubperiodFrozenMarkPrior b l hr τ σ F).prod (volume : Measure (UnfrozenMarkPositions b F)) from rfl,
    lintegral_prod _ (hf.lintegral_kernel_prod_right' (κ := J)).aemeasurable]
  apply lintegral_congr
  intro e
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro a
  change subperiodOuterHeat b l r τ σ (E.symm ((e, u), a)).1 *
    W (E.symm ((e, u), a)) * G ((e, u), a) = _
  have hOuter : (E.symm ((e, u), a)).1 = (splitSubperiodMarkExterior b F).symm (e.1, u) := rfl
  rw [hOuter, subperiodOuterHeat_eq_frozen_mul_arms]

end
end BoseEinstein
