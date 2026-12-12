import BoseEinstein.OpenArmSubperiodPinnedPrior
import BoseEinstein.OpenArmSubperiodFreezeLaw

/-! # Subperiod law with distinct endpoints at the open root -/
namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal
open private interactionPathWeight_subperiodSplit from BoseEinstein.OpenArmCanonicalTwoCutFactors
open private heatScaledFreePinned_isFinite from BoseEinstein.OpenArmSubperiodPinnedPrior
open private isFiniteMeasure_interactionPinnedBranchMeasure from BoseEinstein.CanonicalPinnedBranches

noncomputable section

/-- The interacting pair of subperiod cuts has the same recorded density for
arbitrary outer pins, allowing the two endpoint arrays to differ at a root. -/
theorem map_weightedLoopBranchPair_subperiodTwoHalfCut (b : Box) (v : Interaction)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (e₁ e₂ : LabelledEndpoints b) :
    let t := l + r
    let W (p : LoopBranch b × LoopBranch b) := loopBranchWeight b v t e₁ p.1 * loopBranchWeight b v t e₂ p.2
    (((loopBranchReference b).prod (loopBranchReference b)).withDensity W).map
      (subperiodTwoHalfCut b hl hr ∘ Prod.map (loopBranchPath b t e₁) (loopBranchPath b t e₂)) =
      ((subperiodTwoHalfRecordLaw b l r e₁ e₂) ⊗ₘ subperiodTwoHalfArmKernel b r e₁ e₂).withDensity
        (subperiodTwoHalfWeight b v l r) := by
  intro t W
  let armCut := subperiodTwoHalfCut b hl hr
  let paths := Prod.map (loopBranchPath b t e₁) (loopBranchPath b t e₂)
  let K (e : LabelledEndpoints b) := bridgeEndpointKernel b t (fun _ ↦ 1) e
  let μ (e : LabelledEndpoints b) := K e • freePinnedPathLaw b t e
  let η := (subperiodTwoHalfRecordLaw b l r e₁ e₂) ⊗ₘ subperiodTwoHalfArmKernel b r e₁ e₂
  let G := subperiodTwoHalfWeight b v l r
  let H (p : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) :=
    interactionPathWeight b v t p.1 * interactionPathWeight b v t p.2
  have hPaths : Measurable paths :=
    (measurable_loopBranchPath_fixedEndpoints b t e₁).prodMap (measurable_loopBranchPath_fixedEndpoints b t e₂)
  have hCut : Measurable armCut := measurable_subperiodTwoHalfCut b hl hr
  have hμ₁ : IsFiniteMeasure (μ e₁) := heatScaledFreePinned_isFinite b (add_pos hl hr) e₁
  have hμ₂ : IsFiniteMeasure (μ e₂) := heatScaledFreePinned_isFinite b (add_pos hl hr) e₂
  have hMeasure : MeasurePreserving armCut ((μ e₁).prod (μ e₂)) η :=
    ⟨hCut, map_heatScaledFreePinned_subperiodTwoHalfCut b hl hr e₁ e₂⟩
  have hWeight : H = G ∘ armCut := by
    funext p
    let x := subperiodCutPaths b (subperiodCutTime l r hl hr) p.1
    let y := subperiodCutPaths b (subperiodCutTime l r hl hr) p.2
    have hLeft : interactionPathWeight b v t p.1 =
        interactionPathWeight b v l x.2.1 * interactionPathWeight b v r x.2.2 :=
      interactionPathWeight_subperiodSplit b v hl hr p.1
    have hRight : interactionPathWeight b v t p.2 =
        interactionPathWeight b v l y.2.1 * interactionPathWeight b v r y.2.2 :=
      interactionPathWeight_subperiodSplit b v hl hr p.2
    change (interactionPathWeight b v t p.1 * interactionPathWeight b v t p.2) =
      (interactionPathWeight b v l x.2.1 * interactionPathWeight b v l y.2.1) *
        (interactionPathWeight b v r x.2.2 * interactionPathWeight b v r y.2.2)
    rw [hLeft, hRight, mul_mul_mul_comm]
  rw [← Measure.map_map hCut hPaths, map_loopBranchPairWeight_eq_pinnedBranchMeasures b v (add_pos hl hr) e₁ e₂]
  have hD : Measurable (interactionPathWeight b v t) := measurable_interactionPathWeight b v t
  have hFinite₂ := isFiniteMeasure_interactionPinnedBranchMeasure b v (add_pos hl hr) e₂
  have hDensity : (K e₁ * K e₂) •
      (interactionPinnedBranchMeasure b v t e₁).prod (interactionPinnedBranchMeasure b v t e₂) =
      ((μ e₁).prod (μ e₂)).withDensity H := by
    change _ = ((μ e₁).prod (μ e₂)).withDensity (fun p ↦
      interactionPathWeight b v t p.1 * interactionPathWeight b v t p.2)
    rw [← prod_withDensity hD hD]
    simp only [μ, withDensity_smul_measure]
    change _ = (K e₁ • interactionPinnedBranchMeasure b v t e₁).prod
      (K e₂ • interactionPinnedBranchMeasure b v t e₂)
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  change (((K e₁ * K e₂) •
    (interactionPinnedBranchMeasure b v t e₁).prod (interactionPinnedBranchMeasure b v t e₂)).map armCut) =
      η.withDensity G
  rw [hDensity, hWeight]
  exact map_withDensity_comp_of_preserving hMeasure (measurable_subperiodTwoHalfWeight b v l r)

/-- The open contribution is the mass of the same cut density with its two
root endpoints fixed separately. The bath endpoint array appears only once. -/
theorem openRootDensityTwoCuts_eq_subperiodTwoHalfMass (b : Box) (v : Interaction)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (root : Fin b.particles)
    (τ σ : Equiv.Perm (Fin b.particles)) (x y : Torus b.side) :
    openRootDensityTwoCuts b v (l + r) root τ σ x y =
      ∫⁻ z : Configuration b, ∫⁻ U : BathConfiguration b root,
        let e₁ := (z, relabelConfiguration b τ ((splitRootConfiguration b root).symm (x, U)))
        let e₂ := (z, relabelConfiguration b σ ((splitRootConfiguration b root).symm (y, U)))
        ∫⁻ q, subperiodTwoHalfWeight b v l r q
          ∂subperiodTwoHalfRecordLaw b l r e₁ e₂ ⊗ₘ subperiodTwoHalfArmKernel b r e₁ e₂ := by
  unfold openRootDensityTwoCuts
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro U
  let e₁ : LabelledEndpoints b := (z, relabelConfiguration b τ ((splitRootConfiguration b root).symm (x, U)))
  let e₂ : LabelledEndpoints b := (z, relabelConfiguration b σ ((splitRootConfiguration b root).symm (y, U)))
  let t := l + r
  let W (p : LoopBranch b × LoopBranch b) := loopBranchWeight b v t e₁ p.1 * loopBranchWeight b v t e₂ p.2
  let μ := (loopBranchReference b).prod (loopBranchReference b)
  let cut := subperiodTwoHalfCut b hl hr ∘ Prod.map (loopBranchPath b t e₁) (loopBranchPath b t e₂)
  let ν := subperiodTwoHalfRecordLaw b l r e₁ e₂ ⊗ₘ subperiodTwoHalfArmKernel b r e₁ e₂
  have hcut : Measurable cut := (measurable_subperiodTwoHalfCut b hl hr).comp
    ((measurable_loopBranchPath_fixedEndpoints b t e₁).prodMap (measurable_loopBranchPath_fixedEndpoints b t e₂))
  change ENNReal.ofReal (interactionKernel b v t e₁ * interactionKernel b v t e₂) =
    ∫⁻ q, subperiodTwoHalfWeight b v l r q ∂ν
  rw [ENNReal.ofReal_mul (interactionKernel_nonneg b v t e₁),
    ofReal_interactionKernel b v (add_pos hl hr) e₁, ofReal_interactionKernel b v (add_pos hl hr) e₂,
    ← lintegral_loopBranchWeight b v t e₁, ← lintegral_loopBranchWeight b v t e₂,
    ← lintegral_prod_mul (measurable_loopBranchWeight_at b v t e₁).aemeasurable
      (measurable_loopBranchWeight_at b v t e₂).aemeasurable]
  change (∫⁻ p, W p ∂μ) = _
  calc
    _ = (μ.withDensity W) univ := by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ = ((μ.withDensity W).map cut) univ := by
      rw [Measure.map_apply hcut MeasurableSet.univ, preimage_univ]
    _ = _ := by
      rw [map_weightedLoopBranchPair_subperiodTwoHalfCut b v hl hr e₁ e₂,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

end
end BoseEinstein
