import BoseEinstein.HalfPeriodSymmetrizedKernel

/-!
# Marginal of the first branch of a canonical loop

Integrating out the second bridge and summing over its closing
permutation leaves the symmetrized endpoint heat kernel.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Push a pulled-back density through a measure-preserving map. -/
theorem map_withDensity_comp_of_preserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hf.measurable hs), ← lintegral_indicator hs]
  rw [← hf.lintegral_comp (hg.indicator hs)]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s <;> simp [hx]

/-- The density of the first coordinate of a weighted product measure. -/
theorem map_fst_withDensity_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {g : α × β → ℝ≥0∞}
    (hg : Measurable g) :
    ((μ.prod ν).withDensity g).map Prod.fst =
      μ.withDensity (fun x ↦ ∫⁻ y, g (x, y) ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs,
    lintegral_prod _ (hg.indicator (measurable_fst hs)).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s <;> simp [hx]

/-- The endpoints and winding/noise data of the first bridge. -/
abbrev BranchedEndpoints (b : Box) := LabelledEndpoints b × LoopBranch b

abbrev branchedEndpointVolume (b : Box) : Measure (BranchedEndpoints b) :=
  (EndpointVolume b).prod (loopBranchReference b)

def firstBranch (b : Box) (p : CanonicalLoopSample b) : BranchedEndpoints b :=
  (p.2.1, p.2.2.1)

theorem measurable_firstBranch (b : Box) : Measurable (firstBranch b) :=
  measurable_snd.fst.prodMk measurable_snd.snd.fst

theorem ofReal_interactionKernel (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    (p : LabelledEndpoints b) :
    ENNReal.ofReal (interactionKernel b v t p) = bridgeEndpointKernel b t (interactionPathWeight b v t) p := by
  obtain ⟨C, hC, hB⟩ := bridgeEndpointKernel_bounded b ht (interactionPathWeight_le_one b v ht.le)
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top hC (hB p))

private def fixedFirstBranchDensity (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) (p : BranchedEndpoints b) : ℝ≥0∞ :=
  loopBranchWeight b v t p.1 p.2 *
    ENNReal.ofReal (interactionKernel b v t (p.1.1, relabelConfiguration b σ p.1.2))

private theorem measurable_fixedFirstBranchDensity (b : Box) (v : Interaction) (t : ℝ)
    (σ : Equiv.Perm (Fin b.particles)) : Measurable (fixedFirstBranchDensity b v t σ) :=
  (measurable_loopBranchWeight b v t).mul <| (measurable_interactionKernel b v t).ennreal_ofReal.comp
    (measurable_fst.fst.prodMk ((relabelConfiguration b σ).measurable.comp measurable_fst.snd))

set_option maxHeartbeats 400000 in
private theorem map_fixedPermutationLoopMeasure_firstBranch (b : Box) (v : Interaction)
    {t : ℝ} (ht : 0 < t) (σ : Equiv.Perm (Fin b.particles)) :
    (fixedPermutationLoopMeasure b v t σ).map (fun p ↦ (p.1, p.2.1)) =
      (branchedEndpointVolume b).withDensity (fixedFirstBranchDensity b v t σ) := by
  let F : BranchedEndpoints b × LoopBranch b ≃ᵐ LoopPathSample b := MeasurableEquiv.prodAssoc
  have hF := measurePreserving_prodAssoc (EndpointVolume b) (loopBranchReference b) (loopBranchReference b)
  have hW := measurable_loopSampleWeight b v t σ
  have hP := map_withDensity_comp_of_preserving hF hW
  change (((branchedEndpointVolume b).prod (loopBranchReference b)).withDensity _).map F =
    fixedPermutationLoopMeasure b v t σ at hP
  have hFirst : Measurable (fun p : LoopPathSample b ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  rw [← hP, Measure.map_map hFirst F.measurable, show (fun p : LoopPathSample b ↦ (p.1, p.2.1)) ∘ F =
    (Prod.fst : BranchedEndpoints b × LoopBranch b → BranchedEndpoints b) from rfl,
    map_fst_withDensity_prod (hW.comp F.measurable)]
  apply withDensity_congr_ae
  refine Eventually.of_forall (fun p ↦ ?_)
  let q := (p.1.1, relabelConfiguration b σ p.1.2)
  change (∫⁻ r, loopBranchWeight b v t p.1 p.2 * loopBranchWeight b v t q r ∂loopBranchReference b) =
    loopBranchWeight b v t p.1 p.2 * ENNReal.ofReal (interactionKernel b v t q)
  rw [lintegral_const_mul _ (measurable_loopBranchWeight_at b v t q), lintegral_loopBranchWeight,
    ofReal_interactionKernel b v ht]

/-- First branch density in torus endpoint, winding, and bridge coordinates. -/
def firstBranchDensity (b : Box) (v : Interaction) (T : Temperature)
    (p : BranchedEndpoints b) : ℝ≥0∞ :=
  (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
    (loopBranchWeight b v (T.val⁻¹ / 2) p.1 p.2 *
      ENNReal.ofReal (symmetrizedHeatKernel b v (T.val⁻¹ / 2) p.1))

theorem measurable_firstBranchDensity (b : Box) (v : Interaction) (T : Temperature) :
    Measurable (firstBranchDensity b v T) :=
  ((measurable_loopBranchWeight b v _).mul
    ((measurable_symmetrizedHeatKernel b v _).ennreal_ofReal.comp measurable_fst)).const_mul _

set_option maxHeartbeats 450000 in
theorem map_canonicalLoopMeasure_firstBranch (b : Box) (v : Interaction) (T : Temperature) :
    (canonicalLoopMeasure b v T).map (firstBranch b) =
      (branchedEndpointVolume b).withDensity (firstBranchDensity b v T) := by
  let t := T.val⁻¹ / 2
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by positivity)
  have h := measurable_firstBranch b
  rw [canonicalLoopMeasure, permutationLoopMeasure, Measure.map_smul _ h.aemeasurable, Measure.map_smul _ h.aemeasurable,
    ← Measure.sum_fintype, Measure.map_sum h.aemeasurable]
  have hMap (σ : Equiv.Perm (Fin b.particles)) :
      ((fixedPermutationLoopMeasure b v t σ).map (fun p ↦ (σ, p))).map (firstBranch b) =
        (branchedEndpointVolume b).withDensity (fixedFirstBranchDensity b v t σ) := by
    have hi : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
    rw [Measure.map_map h hi]
    exact map_fixedPermutationLoopMeasure_firstBranch b v ht σ
  rw [congrArg Measure.sum (funext hMap)]
  have hM : Measurable (∑' σ : Equiv.Perm (Fin b.particles), fixedFirstBranchDensity b v t σ) := by
    change Measurable (fun p ↦ (∑' σ : Equiv.Perm (Fin b.particles), fixedFirstBranchDensity b v t σ) p)
    simp_rw [Pi.tsum_apply (Pi.summable.2 fun _ ↦ ENNReal.summable)]
    exact Measurable.tsum (measurable_fixedFirstBranchDensity b v t)
  rw [← withDensity_tsum (measurable_fixedFirstBranchDensity b v t),
    ← withDensity_smul _ hM, ← withDensity_smul _ (hM.const_smul _)]
  apply withDensity_congr_ae
  refine Eventually.of_forall (fun p ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, firstBranchDensity, Pi.tsum_apply (Pi.summable.2 fun _ ↦ ENNReal.summable)]
  rw [tsum_fintype]
  unfold symmetrizedHeatKernel
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ interactionKernel_nonneg b v t _)]
  simp only [fixedFirstBranchDensity, ← Finset.mul_sum]
  congr 1
  rw [mul_left_comm]

end
end BoseEinstein
