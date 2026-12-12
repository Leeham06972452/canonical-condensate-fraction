import BoseEinstein.SparseProbeWarmOppositeCutRemoval
import BoseEinstein.SparseProbeWholePeriodField

/-! Exact normalized endpoint tests on the physical warm tilted law. -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting MarkedSegment OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

open private bridgeEndpointKernel_weighted_interaction from BoseEinstein.SparseFieldTiltedStationarity
open private isFiniteMeasure_staticFieldReference from BoseEinstein.SparseFieldPressureMarginal

noncomputable section

set_option maxHeartbeats 1300000 in
/-- For any nonnegative endpoint test, keeping the branch permutation gives
the product of the two actual field-and-interaction kernels. -/
theorem lintegral_sparseProbeWarmTilted_endpoints (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {w : Torus b.side → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C)
    {F : Equiv.Perm (Fin b.particles) → LabelledEndpoints b → ℝ≥0∞}
    (hF : ∀ σ, Measurable (F σ)) :
    let t := T.val⁻¹ / 2
    let Z := canonicalStaticFieldLoopMeasure b v T w (-1) univ
    (∫⁻ p, F p.1 p.2.1 ∂canonicalStaticFieldTiltedLaw b v T w (-1)) =
      (Z⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹) *
        ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ e,
          wholePeriodInteractingFieldKernel b v t w e *
            wholePeriodInteractingFieldKernel b v t w (e.1, relabelConfiguration b σ e.2) *
            F σ e ∂EndpointVolume b := by
  intro t Z
  let W := wholePeriodFieldWeight b t w
  let K := wholePeriodInteractingFieldKernel b v t w
  let J (p : CanonicalLoopSample b) := F p.1 p.2.1
  let Jσ (σ : Equiv.Perm (Fin b.particles))
      (p : LabelledEndpoints b × (ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side)) :=
    W p.2.1 * W p.2.2 * F σ p.1
  have hJ : Measurable J := measurable_from_prod_countable_right fun σ ↦ (hF σ).comp measurable_fst
  have hW : Measurable W := measurable_staticFieldHalfWeight b hw (-t)
  have hJσ (σ : Equiv.Perm (Fin b.particles)) : Measurable (Jσ σ) :=
    ((hW.comp measurable_snd.fst).mul (hW.comp measurable_snd.snd)).mul ((hF σ).comp measurable_fst)
  have hField := ((measurable_canonicalStaticFieldOccupation b T hw).const_mul
    ((-1 : ℝ) / T.val)).exp.ennreal_ofReal
  rw [canonicalStaticFieldTiltedLaw_eq_normalize b v T hw hC hZ, lintegral_smul_measure, smul_eq_mul,
    canonicalStaticFieldLoopMeasure, lintegral_withDensity_eq_lintegral_mul _ hField hJ]
  have hWeight (p : CanonicalLoopSample b) :
      ENNReal.ofReal (Real.exp (((-1 : ℝ) / T.val) * canonicalStaticFieldOccupation b T w p)) * J p =
        Jσ p.1 (canonicalLoopCutPaths b T p) := by
    unfold J Jσ canonicalLoopCutPaths W wholePeriodFieldWeight staticFieldHalfWeight canonicalStaticFieldOccupation
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    simp only [t, div_eq_mul_inv]
    ring
  change Z⁻¹ * (∫⁻ p, ENNReal.ofReal (Real.exp (((-1 : ℝ) / T.val) *
    canonicalStaticFieldOccupation b T w p)) * J p ∂permutationLoopMeasure b v t) = _
  simp_rw [hWeight]
  rw [permutationLoopMeasure, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.ofReal_inv_of_pos (by positivity : 0 < (b.particles.factorial : ℝ)), ENNReal.ofReal_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hObs : Measurable (fun p : CanonicalLoopSample b ↦ Jσ p.1 (canonicalLoopCutPaths b T p)) :=
    measurable_from_prod_countable_right fun σ ↦ ((hJσ σ).comp (measurable_canonicalLoopCutPaths b T)).comp
      (measurable_const.prodMk measurable_id)
  have hσ : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  rw [lintegral_map hObs hσ]
  change (∫⁻ p, Jσ σ (p.1, singletonBathBranches b t (σ, p)) ∂fixedPermutationLoopMeasure b v t σ) = _
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  rw [lintegral_fixedPermutationLoopMeasure_pinnedBranches b v ht σ (hJσ σ)]
  apply lintegral_congr
  intro e
  let e' := (e.1, relabelConfiguration b σ e.2)
  let η := interactionPinnedBranchMeasure b v t e
  let ν := interactionPinnedBranchMeasure b v t e'
  let _ : IsFiniteMeasure ν := isFiniteMeasure_staticFieldReference b v ht e'
  let K₀ := bridgeEndpointKernel b t (fun _ ↦ 1)
  have hProd : Measurable (fun q : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side ↦
      W q.1 * W q.2) := (hW.comp measurable_fst).mul (hW.comp measurable_snd)
  change K₀ e * K₀ e' * (∫⁻ q, (W q.1 * W q.2) * F σ e ∂η.prod ν) = K e * K e' * F σ e
  rw [lintegral_mul_const _ hProd, lintegral_prod_mul hW.aemeasurable hW.aemeasurable]
  have hK (z : LabelledEndpoints b) : K z = K₀ z * ∫⁻ ω, W ω ∂interactionPinnedBranchMeasure b v t z :=
    bridgeEndpointKernel_weighted_interaction b v ht hW z
  rw [hK e, hK e']
  ac_rfl

set_option maxHeartbeats 800000 in
/-- The simultaneous half-period recut preserves each branch's product
of physical kernels, with the original closing permutation. -/
theorem lintegral_sparseProbeWarmKernelPair_halfReroot (b : Box) (v : Interaction) (t : ℝ)
    {w : Torus b.side → ℝ} (hw : Measurable w) (σ : Equiv.Perm (Fin b.particles))
    (F : LabelledEndpoints b → ℝ≥0∞) :
    let K := wholePeriodInteractingFieldKernel b v t w
    (∫⁻ e, K e * K (e.1, relabelConfiguration b σ e.2) * F (wholePeriodHalfRerootEndpoints b σ e)
      ∂EndpointVolume b) =
      ∫⁻ e, K e * K (e.1, relabelConfiguration b σ e.2) * F e ∂EndpointVolume b := by
  intro K
  let R := wholePeriodHalfRerootEndpoints b σ
  let G (e : LabelledEndpoints b) := K e * K (e.1, relabelConfiguration b σ e.2) * F e
  have hPres : MeasurePreserving R (EndpointVolume b) (EndpointVolume b) := by
    change MeasurePreserving (Prod.map (relabelConfiguration b σ) id ∘ Prod.swap) _ _
    exact ((measurePreserving_relabelConfiguration b σ).prod (MeasurePreserving.id _)).comp
      Measure.measurePreserving_swap
  refine Eq.trans (lintegral_congr fun e ↦ ?_) (hPres.lintegral_comp_emb R.measurableEmbedding G)
  have h₁ : K (R e) = K (e.1, relabelConfiguration b σ e.2) :=
    (wholePeriodInteractingFieldKernel_symm b v t hw (e.1, relabelConfiguration b σ e.2)).symm
  have h₂ : K ((R e).1, relabelConfiguration b σ (R e).2) = K e :=
    (wholePeriodInteractingFieldKernel_relabel b v t w σ e.2 e.1).trans
      (wholePeriodInteractingFieldKernel_symm b v t hw (e.2, e.1))
  simp only [G, h₁, h₂, R]
  ac_rfl

end
end BoseEinstein
