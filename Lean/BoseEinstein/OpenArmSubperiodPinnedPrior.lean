import BoseEinstein.SubperiodTorusCut
import BoseEinstein.OpenArmCanonicalPinnedKernel
import BoseEinstein.OpenArmBranchProductDisintegration
import BoseEinstein.OpenArmCanonicalTwoCutChainArray

/-! # The pinned prior of one subperiod half-branch -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The cut configuration and the exterior trajectory of one half-branch. -/
abbrev SubperiodHalfRecord (b : Box) := Configuration b × ConfigurationPath b.particles b.side

private def subperiodHalfExteriorKernel (b : Box) (l : ℝ) (e : LabelledEndpoints b) :
    Kernel (Configuration b) (ConfigurationPath b.particles b.side) :=
  (freePinnedPathKernel b l).comap (fun Y ↦ (e.1, Y)) (measurable_const.prodMk measurable_id)

/-- Draw the joint position from volume and then draw the exterior bridge
from the outer endpoint to that joint. -/
def subperiodHalfRecordLaw (b : Box) (l : ℝ) (e : LabelledEndpoints b) : Measure (SubperiodHalfRecord b) :=
  (volume : Measure (Configuration b)) ⊗ₘ subperiodHalfExteriorKernel b l e

/-- The remaining arm is pinned from the recorded joint to the mark. -/
def subperiodHalfArmKernel (b : Box) (r : ℝ) (e : LabelledEndpoints b) :
    Kernel (SubperiodHalfRecord b) (ConfigurationPath b.particles b.side) :=
  (freePinnedPathKernel b r).comap (fun z ↦ (z.1, e.2)) (measurable_fst.prodMk measurable_const)

theorem subperiodHalfRecordLaw_isFinite (b : Box) {l : ℝ} (hl : 0 < l) (e : LabelledEndpoints b) :
    IsFiniteMeasure (subperiodHalfRecordLaw b l e) := by
  have : IsMarkovKernel (freePinnedPathKernel b l) := freePinnedPathKernel_isMarkov b hl
  unfold subperiodHalfRecordLaw subperiodHalfExteriorKernel
  infer_instance

theorem subperiodHalfArmKernel_isMarkov (b : Box) {r : ℝ} (hr : 0 < r) (e : LabelledEndpoints b) :
    IsMarkovKernel (subperiodHalfArmKernel b r e) := by
  have : IsMarkovKernel (freePinnedPathKernel b r) := freePinnedPathKernel_isMarkov b hr
  unfold subperiodHalfArmKernel
  infer_instance

/-- Both free heat factors depend on the record through its joint position. -/
def subperiodHalfHeat (b : Box) (l r : ℝ) (e : LabelledEndpoints b) (z : SubperiodHalfRecord b) : ℝ≥0∞ :=
  bridgeEndpointKernel b l (fun _ ↦ 1) (e.1, z.1) * bridgeEndpointKernel b r (fun _ ↦ 1) (z.1, e.2)

theorem measurable_subperiodHalfHeat (b : Box) (l r : ℝ) (e : LabelledEndpoints b) :
    Measurable (subperiodHalfHeat b l r e) :=
  ((measurable_bridgeEndpointKernel b l measurable_const).comp (measurable_const.prodMk measurable_fst)).mul
    ((measurable_bridgeEndpointKernel b r measurable_const).comp (measurable_fst.prodMk measurable_const))

/-- Keep the exterior path with the joint and leave the arm as the second coordinate. -/
def subperiodHalfCut (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ω : ConfigurationPath b.particles b.side) : SubperiodHalfRecord b × ConfigurationPath b.particles b.side :=
  MeasurableEquiv.prodAssoc.symm (subperiodCutPaths b (subperiodCutTime l r hl hr) ω)

theorem measurable_subperiodHalfCut (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    Measurable (subperiodHalfCut b hl hr) :=
  MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_subperiodCutPaths b (subperiodCutTime l r hl hr))

/-- After the cut, the record carries the full heat density and the
remaining arm has its normalized pinned kernel at the recorded joint. -/
theorem map_freePinnedPathLaw_subperiodHalfCut (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (e : LabelledEndpoints b) :
    (bridgeEndpointKernel b (l + r) (fun _ ↦ 1) e • freePinnedPathLaw b (l + r) e).map
      (subperiodHalfCut b hl hr) =
    ((subperiodHalfRecordLaw b l e).withDensity (subperiodHalfHeat b l r e)) ⊗ₘ subperiodHalfArmKernel b r e := by
  let Path := ConfigurationPath b.particles b.side
  let K (t : ℝ) := bridgeEndpointKernel b t (fun _ ↦ 1)
  let κ := subperiodHalfExteriorKernel b l e
  let η := subperiodHalfArmKernel b r e
  have : IsMarkovKernel (freePinnedPathKernel b l) := freePinnedPathKernel_isMarkov b hl
  have : IsMarkovKernel κ := by unfold κ subperiodHalfExteriorKernel; infer_instance
  have : IsMarkovKernel η := subperiodHalfArmKernel_isMarkov b hr e
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  let g (p : SubperiodCutPaths b) := f (MeasurableEquiv.prodAssoc.symm p)
  have hg : Measurable g := hf.comp MeasurableEquiv.prodAssoc.symm.measurable
  have hRight : Measurable (fun z : SubperiodHalfRecord b ↦ ∫⁻ a, f (z, a) ∂η z) :=
    hf.lintegral_kernel_prod_right'
  have hHeat := measurable_subperiodHalfHeat b l r e
  rw [lintegral_map hf (measurable_subperiodHalfCut b hl hr), lintegral_smul_measure, smul_eq_mul]
  change K (l + r) e * (∫⁻ ω, g (subperiodCutPaths b (subperiodCutTime l r hl hr) ω)
      ∂freePinnedPathLaw b (l + r) e) =
    ∫⁻ p, f p ∂(((volume : Measure (Configuration b)) ⊗ₘ κ).withDensity (subperiodHalfHeat b l r e)) ⊗ₘ η
  rw [freePinnedPathLaw_subperiodCut b hl hr e hg, Measure.lintegral_compProd hf,
    lintegral_withDensity_eq_lintegral_mul _ hHeat hRight, Measure.lintegral_compProd (hHeat.mul hRight)]
  apply lintegral_congr
  intro Y
  let F (p : Path × Path) := f ((Y, p.1), p.2)
  have hF : Measurable F := hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have : IsProbabilityMeasure (freePinnedPathLaw b r (Y, e.2)) :=
    isProbabilityMeasure_freePinnedPathLaw b hr (Y, e.2)
  change (K l (e.1, Y) * K r (Y, e.2)) *
      (∫⁻ p, F p ∂(freePinnedPathLaw b l (e.1, Y)).prod (freePinnedPathLaw b r (Y, e.2))) =
    ∫⁻ w, (K l (e.1, Y) * K r (Y, e.2)) *
      (∫⁻ a, F (w, a) ∂freePinnedPathLaw b r (Y, e.2)) ∂freePinnedPathLaw b l (e.1, Y)
  rw [lintegral_prod F hF.aemeasurable, lintegral_const_mul _ hF.lintegral_prod_right']

abbrev SubperiodTwoHalfRecord (b : Box) := SubperiodHalfRecord b × SubperiodHalfRecord b

abbrev SubperiodTwoHalfSample (b : Box) :=
  SubperiodTwoHalfRecord b × (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side)

/-- The two recorded joints and exterior paths carry both heat factors of each half. -/
def subperiodTwoHalfRecordLaw (b : Box) (l r : ℝ) (e₁ e₂ : LabelledEndpoints b) :
    Measure (SubperiodTwoHalfRecord b) :=
  ((subperiodHalfRecordLaw b l e₁).withDensity (subperiodHalfHeat b l r e₁)).prod
    ((subperiodHalfRecordLaw b l e₂).withDensity (subperiodHalfHeat b l r e₂))

/-- The two arms are independent when the two records are fixed. -/
def subperiodTwoHalfArmKernel (b : Box) (r : ℝ) (e₁ e₂ : LabelledEndpoints b) :
    Kernel (SubperiodTwoHalfRecord b) (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) :=
  subperiodHalfArmKernel b r e₁ ∥ₖ subperiodHalfArmKernel b r e₂

/-- Cut the two half-branches and put both records before both arm paths. -/
def subperiodTwoHalfCut (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (p : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side) : SubperiodTwoHalfSample b :=
  interleaveProducts (subperiodHalfCut b hl hr p.1, subperiodHalfCut b hl hr p.2)

theorem measurable_subperiodTwoHalfCut (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    Measurable (subperiodTwoHalfCut b hl hr) :=
  interleaveProducts.measurable.comp
    ((measurable_subperiodHalfCut b hl hr).prodMap (measurable_subperiodHalfCut b hl hr))

private theorem heatScaledFreePinned_isFinite (b : Box) {t : ℝ} (ht : 0 < t) (e : LabelledEndpoints b) :
    IsFiniteMeasure (bridgeEndpointKernel b t (fun _ ↦ 1) e • freePinnedPathLaw b t e) := by
  have : IsProbabilityMeasure (freePinnedPathLaw b t e) := isProbabilityMeasure_freePinnedPathLaw b ht e
  constructor
  rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact (freeEndpointKernel_pos_ne_top b ht e).2.lt_top

/-- Rearrange both independent heat-scaled pinned halves into a single record prior
and a conditional product of the two arm kernels. -/
theorem map_heatScaledFreePinned_subperiodTwoHalfCut (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (e₁ e₂ : LabelledEndpoints b) :
    ((bridgeEndpointKernel b (l + r) (fun _ ↦ 1) e₁ • freePinnedPathLaw b (l + r) e₁).prod
      (bridgeEndpointKernel b (l + r) (fun _ ↦ 1) e₂ • freePinnedPathLaw b (l + r) e₂)).map
      (subperiodTwoHalfCut b hl hr) =
    subperiodTwoHalfRecordLaw b l r e₁ e₂ ⊗ₘ subperiodTwoHalfArmKernel b r e₁ e₂ := by
  let A := subperiodHalfCut b hl hr
  have hA := measurable_subperiodHalfCut b hl hr
  have hμ₁ := heatScaledFreePinned_isFinite b (add_pos hl hr) e₁
  have hμ₂ := heatScaledFreePinned_isFinite b (add_pos hl hr) e₂
  have hρ₁ := subperiodHalfRecordLaw_isFinite b hl e₁
  have hρ₂ := subperiodHalfRecordLaw_isFinite b hl e₂
  have hη₁ := subperiodHalfArmKernel_isMarkov b hr e₁
  have hη₂ := subperiodHalfArmKernel_isMarkov b hr e₂
  change (_ : Measure (_ × _)).map (interleaveProducts ∘ Prod.map A A) = _
  rw [← Measure.map_map interleaveProducts.measurable (hA.prodMap hA), ← Measure.map_prod_map _ _ hA hA]
  rw [map_freePinnedPathLaw_subperiodHalfCut b hl hr e₁, map_freePinnedPathLaw_subperiodHalfCut b hl hr e₂]
  exact map_prod_compProd_interleaveProducts _ _ _ _

/-- The physical weight on the two exterior trajectories and the two arms. -/
def subperiodTwoHalfWeight (b : Box) (v : Interaction) (l r : ℝ) (q : SubperiodTwoHalfSample b) : ℝ≥0∞ :=
  (interactionPathWeight b v l q.1.1.2 * interactionPathWeight b v l q.1.2.2) *
    (interactionPathWeight b v r q.2.1 * interactionPathWeight b v r q.2.2)

theorem measurable_subperiodTwoHalfWeight (b : Box) (v : Interaction) (l r : ℝ) :
    Measurable (subperiodTwoHalfWeight b v l r) :=
  (((measurable_interactionPathWeight b v l).comp measurable_fst.fst.snd).mul
    ((measurable_interactionPathWeight b v l).comp measurable_fst.snd.snd)).mul
    (((measurable_interactionPathWeight b v r).comp measurable_snd.fst).mul
    ((measurable_interactionPathWeight b v r).comp measurable_snd.snd))

/-- Keep the original endpoint data and cut the actual two midpoint-oriented branches. -/
def fixedTwoCutSubperiodHalfCut (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) (p : LoopPathSample b) : LabelledEndpoints b × SubperiodTwoHalfSample b :=
  (p.1, subperiodTwoHalfCut b hl hr (fixedTwoCutBranchPaths b (l + r) τ σ p))

theorem measurable_fixedTwoCutSubperiodHalfCut (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (τ σ : Equiv.Perm (Fin b.particles)) : Measurable (fixedTwoCutSubperiodHalfCut b hl hr τ σ) :=
  measurable_fst.prodMk
    ((measurable_subperiodTwoHalfCut b hl hr).comp (measurable_fixedTwoCutBranchPaths b (l + r) τ σ))

private def subperiodJoinSingletonHalf (b : Box) (x : OpenArmSingletonChainArray b 1) :
    SubperiodHalfRecord b × ConfigurationPath b.particles b.side :=
  MeasurableEquiv.prodAssoc.symm (openArmJoinChainArray b 1 x)

private theorem subperiodJoinSingletonHalf_cut (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (ω : ConfigurationPath b.particles b.side) :
    subperiodJoinSingletonHalf b (openArmSingletonChainCut b ⟨r, hr⟩ [⟨l, hl⟩] ω) = subperiodHalfCut b hl hr ω := by
  exact congrArg (fun q : OpenArmChainSample b 1 ↦
    (MeasurableEquiv.prodAssoc.symm (show SubperiodCutPaths b from q) :
      SubperiodHalfRecord b × ConfigurationPath b.particles b.side))
    (openArmJoinChainArray_cut b ⟨r, hr⟩ [⟨l, hl⟩] ω)

private theorem measurable_subperiodJoinSingletonHalf (b : Box) : Measurable (subperiodJoinSingletonHalf b) :=
  MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_openArmJoinChainArray b 1)

private theorem map_subperiodJoinSingletonHalves (b : Box) {l r : ℝ} (hl : 0 < l) (hr : 0 < r)
    (e₁ e₂ : LabelledEndpoints b) :
    ((openArmBranchChainArrayMeasure b ⟨r, hr⟩ [⟨l, hl⟩] e₁).prod
      (openArmBranchChainArrayMeasure b ⟨r, hr⟩ [⟨l, hl⟩] e₂)).map
      (fun p ↦ interleaveProducts (subperiodJoinSingletonHalf b p.1, subperiodJoinSingletonHalf b p.2)) =
    subperiodTwoHalfRecordLaw b l r e₁ e₂ ⊗ₘ subperiodTwoHalfArmKernel b r e₁ e₂ := by
  let C := openArmSingletonChainCut b ⟨r, hr⟩ [⟨l, hl⟩]
  let E (p : OpenArmSingletonChainArray b 1 × OpenArmSingletonChainArray b 1) : SubperiodTwoHalfSample b :=
    interleaveProducts (subperiodJoinSingletonHalf b p.1, subperiodJoinSingletonHalf b p.2)
  let μ (e : LabelledEndpoints b) := bridgeEndpointKernel b (l + r) (fun _ ↦ 1) e • freePinnedPathLaw b (l + r) e
  have hC := measurable_openArmSingletonChainCut b ⟨r, hr⟩ [⟨l, hl⟩]
  have hE : Measurable E := interleaveProducts.measurable.comp
    ((measurable_subperiodJoinSingletonHalf b).prodMap (measurable_subperiodJoinSingletonHalf b))
  have hμ₁ : IsFiniteMeasure (μ e₁) := heatScaledFreePinned_isFinite b (add_pos hl hr) e₁
  have hμ₂ : IsFiniteMeasure (μ e₂) := heatScaledFreePinned_isFinite b (add_pos hl hr) e₂
  have hMap (e : LabelledEndpoints b) : (μ e).map C = openArmBranchChainArrayMeasure b ⟨r, hr⟩ [⟨l, hl⟩] e :=
    map_openArmSingletonChains b ⟨r, hr⟩ [⟨l, hl⟩] e
  have hCompose : E ∘ Prod.map C C = subperiodTwoHalfCut b hl hr := by
    funext p
    change interleaveProducts (subperiodJoinSingletonHalf b (C p.1), subperiodJoinSingletonHalf b (C p.2)) = _
    rw [subperiodJoinSingletonHalf_cut b hl hr, subperiodJoinSingletonHalf_cut b hl hr]
    rfl
  change (_ : Measure _).map E = _
  rw [← hMap e₁, ← hMap e₂, Measure.map_prod_map _ _ hC hC, Measure.map_map hE (hC.prodMap hC), hCompose]
  exact map_heatScaledFreePinned_subperiodTwoHalfCut b hl hr e₁ e₂

/-- The fixed two-cut canonical law, evaluated on the actual subperiod records
and arm paths, has the physical interaction density under the pinned prior. -/
theorem lintegral_fixedTwoCutLoopMeasure_subperiodHalves (b : Box) (v : Interaction) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) (τ σ : Equiv.Perm (Fin b.particles))
    {f : LabelledEndpoints b × SubperiodTwoHalfSample b → ℝ≥0∞} (hf : Measurable f) :
    let e₁ (e : LabelledEndpoints b) := (e.1, relabelConfiguration b τ e.2)
    let e₂ (e : LabelledEndpoints b) := (e.1, relabelConfiguration b σ e.2)
    (∫⁻ p, f (fixedTwoCutSubperiodHalfCut b hl hr τ σ p) ∂fixedTwoCutLoopMeasure b v (l + r) τ σ) =
      ∫⁻ e, ∫⁻ q, subperiodTwoHalfWeight b v l r q * f (e, q)
        ∂subperiodTwoHalfRecordLaw b l r (e₁ e) (e₂ e) ⊗ₘ subperiodTwoHalfArmKernel b r (e₁ e) (e₂ e)
        ∂EndpointVolume b := by
  intro e₁ e₂
  let d : {t : ℝ // 0 < t} := ⟨r, hr⟩
  let lengths : List {t : ℝ // 0 < t} := [⟨l, hl⟩]
  let E (p : OpenArmSingletonChainArray b 1 × OpenArmSingletonChainArray b 1) : SubperiodTwoHalfSample b :=
    interleaveProducts (subperiodJoinSingletonHalf b p.1, subperiodJoinSingletonHalf b p.2)
  let g (p : LabelledEndpoints b × (OpenArmSingletonChainArray b 1 × OpenArmSingletonChainArray b 1)) :=
    f (p.1, E p.2)
  have hE : Measurable E := interleaveProducts.measurable.comp
    ((measurable_subperiodJoinSingletonHalf b).prodMap (measurable_subperiodJoinSingletonHalf b))
  have hg : Measurable g := hf.comp (measurable_fst.prodMk (hE.comp measurable_snd))
  have hChain := lintegral_fixedTwoCutLoopMeasure_chainArrays b v d lengths τ σ hg
  have hRead (p : LoopPathSample b) : g (fixedTwoCutChainArrays b d lengths τ σ p) =
      f (fixedTwoCutSubperiodHalfCut b hl hr τ σ p) := by
    let u := fixedTwoCutBranchPaths b (l + r) τ σ p
    change f (p.1, interleaveProducts
      (subperiodJoinSingletonHalf b (openArmSingletonChainCut b ⟨r, hr⟩ [⟨l, hl⟩] u.1),
       subperiodJoinSingletonHalf b (openArmSingletonChainCut b ⟨r, hr⟩ [⟨l, hl⟩] u.2))) =
      f (p.1, interleaveProducts (subperiodHalfCut b hl hr u.1, subperiodHalfCut b hl hr u.2))
    rw [subperiodJoinSingletonHalf_cut b hl hr, subperiodJoinSingletonHalf_cut b hl hr]
  simp_rw [hRead] at hChain
  refine hChain.trans ?_
  apply lintegral_congr
  intro e
  let ρ := (openArmBranchChainArrayMeasure b d lengths (e₁ e)).prod
    (openArmBranchChainArrayMeasure b d lengths (e₂ e))
  let U (q : SubperiodTwoHalfSample b) := subperiodTwoHalfWeight b v l r q * f (e, q)
  have hU : Measurable U := (measurable_subperiodTwoHalfWeight b v l r).mul (hf.comp measurable_prodMk_left)
  have hMap : ρ.map E = subperiodTwoHalfRecordLaw b l r (e₁ e) (e₂ e) ⊗ₘ
      subperiodTwoHalfArmKernel b r (e₁ e) (e₂ e) := map_subperiodJoinSingletonHalves b hl hr _ _
  change _ = ∫⁻ q, U q ∂subperiodTwoHalfRecordLaw b l r (e₁ e) (e₂ e) ⊗ₘ
    subperiodTwoHalfArmKernel b r (e₁ e) (e₂ e)
  rw [← hMap, lintegral_map hU hE]
  apply lintegral_congr
  intro a
  change (interactionPathWeight b v l (subperiodJoinSingletonHalf b a.1).1.2 *
      interactionPathWeight b v r (subperiodJoinSingletonHalf b a.1).2) *
    (interactionPathWeight b v l (subperiodJoinSingletonHalf b a.2).1.2 *
      interactionPathWeight b v r (subperiodJoinSingletonHalf b a.2).2) * f (e, E a) = U (E a)
  unfold U subperiodTwoHalfWeight E
  change _ = (interactionPathWeight b v l (subperiodJoinSingletonHalf b a.1).1.2 *
      interactionPathWeight b v l (subperiodJoinSingletonHalf b a.2).1.2) *
    (interactionPathWeight b v r (subperiodJoinSingletonHalf b a.1).2 *
      interactionPathWeight b v r (subperiodJoinSingletonHalf b a.2).2) * f (e, E a)
  ac_rfl

end
end BoseEinstein
