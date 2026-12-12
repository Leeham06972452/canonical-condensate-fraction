import BoseEinstein.SparseProbeBathContact
import BoseEinstein.SparseFieldColdCenteredCut

/-! # The tilted canonical path law on an observed bath arc -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

open private isFiniteMeasure_staticFieldReference from BoseEinstein.SparseFieldPressureMarginal
open private measurable_staticInteractionWeight measurable_wholePeriodInteractingFieldKernel
  bridgeEndpointKernel_weighted_interaction measurePreserving_swapCanonicalLoopBranches_tilted
  from BoseEinstein.SparseFieldTiltedStationarity

noncomputable section

/-- Average the complementary arc over all physical closing permutations. -/
def sparseProbeTiltedClosingKernel (b : Box) (v : Interaction) (w : Torus b.side → ℝ)
    (t : ℝ) (e : LabelledEndpoints b) : ℝ≥0∞ :=
  ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin b.particles),
      wholePeriodInteractingFieldKernel b v t w (e.1, relabelConfiguration b σ e.2)

theorem measurable_sparseProbeTiltedClosingKernel (b : Box) (v : Interaction)
    {w : Torus b.side → ℝ} (hw : Measurable w) (t : ℝ) :
    Measurable (sparseProbeTiltedClosingKernel b v w t) := by
  apply (Finset.measurable_fun_sum _ _).const_mul
  intro σ _
  exact (measurable_wholePeriodInteractingFieldKernel b v hw t).comp
    (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd))

set_option maxHeartbeats 1200000 in
private theorem lintegral_staticFieldLoopMeasure_halfPath (b : Box) (v : Interaction) (T : Temperature)
    {w : Torus b.side → ℝ} (hw : Measurable w)
    {g : ConfigurationPath b.particles b.side → ℝ≥0∞} (hg : Measurable g) :
    let t := T.val⁻¹ / 2
    (∫⁻ p, g (canonicalLoopHalfPath b T false p) ∂canonicalStaticFieldLoopMeasure b v T w (-1)) =
      ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ e,
          bridgeEndpointKernel b t (fun ω ↦ staticInteractionWeight b v w t ω * g ω) e *
            wholePeriodInteractingFieldKernel b v t w (e.1, relabelConfiguration b σ e.2)
          ∂EndpointVolume b := by
  intro t
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  let W := wholePeriodFieldWeight b t w
  let G (ω : ConfigurationPath b.particles b.side) := W ω * g ω
  let F (q : LabelledEndpoints b × (ConfigurationPath b.particles b.side ×
      ConfigurationPath b.particles b.side)) := G q.2.1 * W q.2.2
  have hW : Measurable W := measurable_staticFieldHalfWeight b hw (-t)
  have hG : Measurable G := hW.mul hg
  have hF : Measurable F := (hG.comp measurable_snd.fst).mul (hW.comp measurable_snd.snd)
  have hField := ((measurable_canonicalStaticFieldOccupation b T hw).const_mul
    ((-1 : ℝ) / T.val)).exp.ennreal_ofReal
  have hTest : Measurable (fun p ↦ g (canonicalLoopHalfPath b T false p)) :=
    hg.comp (measurable_canonicalLoopHalfPath b T false)
  rw [canonicalStaticFieldLoopMeasure, lintegral_withDensity_eq_lintegral_mul _ hField hTest]
  have hWeight (p : CanonicalLoopSample b) :
      ENNReal.ofReal (Real.exp (((-1 : ℝ) / T.val) * canonicalStaticFieldOccupation b T w p)) *
        g (canonicalLoopHalfPath b T false p) = F (canonicalLoopCutPaths b T p) := by
    unfold F G canonicalLoopCutPaths W wholePeriodFieldWeight staticFieldHalfWeight
      canonicalStaticFieldOccupation
    rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    simp only [t, div_eq_mul_inv]
    ring
  change (∫⁻ p : CanonicalLoopSample b,
    ENNReal.ofReal (Real.exp (((-1 : ℝ) / T.val) * canonicalStaticFieldOccupation b T w p)) *
      g (canonicalLoopHalfPath b T false p) ∂permutationLoopMeasure b v t) = _
  simp_rw [hWeight]
  rw [permutationLoopMeasure, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hObs : Measurable (fun p ↦ F (canonicalLoopCutPaths b T p)) :=
    hF.comp (measurable_canonicalLoopCutPaths b T)
  have hσ : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  rw [lintegral_map hObs hσ]
  change (∫⁻ p, F (p.1, singletonBathBranches b t (σ, p)) ∂fixedPermutationLoopMeasure b v t σ) = _
  rw [lintegral_fixedPermutationLoopMeasure_pinnedBranches b v ht σ hF]
  apply lintegral_congr
  intro e
  let e' := (e.1, relabelConfiguration b σ e.2)
  let μ := interactionPinnedBranchMeasure b v t e
  let ν := interactionPinnedBranchMeasure b v t e'
  let _ : IsFiniteMeasure ν := isFiniteMeasure_staticFieldReference b v ht e'
  let K₀ := bridgeEndpointKernel b t (fun _ ↦ 1)
  have hWeight' : (fun ω ↦ staticInteractionWeight b v w t ω * g ω) =
      fun ω ↦ interactionPathWeight b v t ω * G ω := by
    funext ω
    exact mul_assoc _ _ _
  rw [hWeight', bridgeEndpointKernel_weighted_interaction b v ht hG]
  change K₀ e * K₀ e' *
      (∫⁻ q : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side,
        G q.1 * W q.2 ∂μ.prod ν) =
      (K₀ e * ∫⁻ ω, G ω ∂μ) *
        bridgeEndpointKernel b t (fun ω ↦ interactionPathWeight b v t ω * W ω) e'
  rw [bridgeEndpointKernel_weighted_interaction b v ht hW,
    lintegral_prod_mul hG.aemeasurable hW.aemeasurable]
  ac_rfl

/-- Density of either physical half of the tilted canonical loop, retaining
the full interaction on both the observed half and the complementary half. -/
def sparseProbeTiltedHalfDensity (b : Box) (v : Interaction) (T : Temperature)
    (w : Torus b.side → ℝ) (ω : ConfigurationPath b.particles b.side) : ℝ≥0∞ :=
  let t := T.val⁻¹ / 2
  (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹ *
    staticInteractionWeight b v w t ω *
    sparseProbeTiltedClosingKernel b v w t (pathEndpoints b ω)

set_option maxHeartbeats 1000000 in
theorem map_canonicalStaticFieldTiltedLaw_halfPath_eq_density (b : Box) (v : Interaction)
    (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (hZ : 0 < interactionPartitionFunction b v T) (branch : Bool) :
    (canonicalStaticFieldTiltedLaw b v T w (-1)).map (canonicalLoopHalfPath b T branch) =
      (freePathLaw b.particles b.side (T.val⁻¹ / 2)).withDensity (sparseProbeTiltedHalfDensity b v T w) := by
  let t := T.val⁻¹ / 2
  let μ := canonicalStaticFieldTiltedLaw b v T w (-1)
  let z := (canonicalStaticFieldLoopMeasure b v T w (-1) univ)⁻¹
  let c := ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹)
  let W := staticInteractionWeight b v w t
  let K := wholePeriodInteractingFieldKernel b v t w
  let J (σ : Equiv.Perm (Fin b.particles)) (e : LabelledEndpoints b) :=
    K (e.1, relabelConfiguration b σ e.2)
  have hW : Measurable W := measurable_staticInteractionWeight b v hw t
  have hJ (σ : Equiv.Perm (Fin b.particles)) : Measurable (J σ) :=
    (measurable_wholePeriodInteractingFieldKernel b v hw t).comp
      (measurable_fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_snd))
  have hD : Measurable (sparseProbeTiltedHalfDensity b v T w) :=
    (hW.const_mul z).mul ((measurable_sparseProbeTiltedClosingKernel b v hw t).comp (measurable_pathEndpoints b))
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  have hBranch : μ.map (canonicalLoopHalfPath b T branch) = μ.map (canonicalLoopHalfPath b T false) := by
    cases branch
    · rfl
    · have hS := measurePreserving_swapCanonicalLoopBranches_tilted b v T hw (-1)
      change μ.map (canonicalLoopHalfPath b T false ∘ swapCanonicalLoopBranches b) = _
      rw [← Measure.map_map (measurable_canonicalLoopHalfPath b T false) hS.measurable, hS.map_eq]
  change μ.map (canonicalLoopHalfPath b T branch) = _
  rw [hBranch]
  refine Measure.ext_of_lintegral _ (fun g hg ↦ ?_)
  dsimp only [μ]
  rw [lintegral_map hg (measurable_canonicalLoopHalfPath b T false),
    canonicalStaticFieldTiltedLaw_eq_normalize b v T hw hC hZ, lintegral_smul_measure, smul_eq_mul,
    lintegral_staticFieldLoopMeasure_halfPath b v T hw hg,
    lintegral_withDensity_eq_lintegral_mul _ hD hg]
  have hF (σ : Equiv.Perm (Fin b.particles)) :
      Measurable (fun ω ↦ (W ω * g ω) * J σ (pathEndpoints b ω)) :=
    (hW.mul hg).mul ((hJ σ).comp (measurable_pathEndpoints b))
  calc
    _ = (z * c) * ∑ σ, ∫⁻ ω, (W ω * g ω) * J σ (pathEndpoints b ω) ∂freePathLaw b.particles b.side t := by
      rw [mul_assoc]
      congr 2
      exact Finset.sum_congr rfl fun σ _ ↦ (lintegral_freePath_weightedEndpoints b ht (hW.mul hg) (hJ σ)).symm
    _ = _ := by
      rw [← lintegral_finsetSum _ (fun σ _ ↦ hF σ)]
      rw [← lintegral_const_mul (z * c) (Finset.measurable_fun_sum _ (fun σ _ ↦ hF σ))]
      apply lintegral_congr
      intro ω
      simp only [Pi.mul_apply, sparseProbeTiltedHalfDensity, sparseProbeTiltedClosingKernel, ← Finset.mul_sum]
      change (z * c) * ((W ω * g ω) * ∑ σ, J σ (pathEndpoints b ω)) =
        (z * W ω) * (c * ∑ σ, J σ (pathEndpoints b ω)) * g ω
      ac_rfl

end
end BoseEinstein
