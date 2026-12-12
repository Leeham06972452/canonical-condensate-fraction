import BoseEinstein.SparseFieldPressureCanonical
import BoseEinstein.CanonicalPinnedLoopTests

/-!
# Cut marginal in a static external field

Conditioning the tilted loop law on its cuts factors the field into the
two pinned half bridges while retaining the interaction on each bridge.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal

noncomputable section

/-- The static field's multiplicative weight on one half bridge. -/
def staticFieldHalfWeight (b : Box) (f : Torus b.side → ℝ) (a : ℝ)
    (ω : ConfigurationPath b.particles b.side) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a * staticFieldHalfOccupation b f ω))

theorem measurable_staticFieldHalfWeight (b : Box) {f : Torus b.side → ℝ}
    (hf : Measurable f) (a : ℝ) : Measurable (staticFieldHalfWeight b f a) :=
  ((measurable_staticFieldHalfOccupation b hf).const_mul a).exp.ennreal_ofReal

/-- The interacting endpoint kernel with the field kept on the bridge. -/
def staticFieldEndpointKernel (b : Box) (v : Interaction) (t : ℝ)
    (f : Torus b.side → ℝ) (a : ℝ) (e : LabelledEndpoints b) : ℝ≥0∞ :=
  bridgeEndpointKernel b t (fun ω ↦ interactionPathWeight b v t ω * staticFieldHalfWeight b f a ω) e

theorem staticFieldEndpointKernel_eq_pinned (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
    {f : Torus b.side → ℝ} (hf : Measurable f) (a : ℝ) (e : LabelledEndpoints b) :
    staticFieldEndpointKernel b v t f a e =
      bridgeEndpointKernel b t (fun _ ↦ 1) e *
        ∫⁻ ω, staticFieldHalfWeight b f a ω ∂interactionPinnedBranchMeasure b v t e := by
  let K := bridgeEndpointKernel b t (fun _ ↦ 1) e
  obtain ⟨hK, hKt⟩ := freeEndpointKernel_pos_ne_top b ht e
  rw [interactionPinnedBranchMeasure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_interactionPathWeight b v t) (measurable_staticFieldHalfWeight b hf a),
    lintegral_freePinnedPathLaw b t e ((measurable_interactionPathWeight b v t).mul
      (measurable_staticFieldHalfWeight b hf a))]
  change _ = K * (staticFieldEndpointKernel b v t f a e / K)
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hK.ne' hKt, one_mul]

private theorem isFiniteMeasure_staticFieldReference (b : Box) (v : Interaction) {t : ℝ}
    (ht : 0 < t) (e : LabelledEndpoints b) : IsFiniteMeasure (interactionPinnedBranchMeasure b v t e) := by
  let μ := freePinnedPathLaw b t e
  let _ := isProbabilityMeasure_freePinnedPathLaw b ht e
  apply isFiniteMeasure_of_le μ
  calc
    _ ≤ μ.withDensity (fun _ ↦ 1) :=
      withDensity_mono (Eventually.of_forall (interactionPathWeight_le_one b v ht.le))
    _ = μ := by rw [withDensity_const, one_smul]

set_option maxHeartbeats 1150000 in
/-- The two cut positions under the unnormalized static-field law have the
product of the two field-weighted heat kernels, summed over closing
permutations with canonical factorial normalization. -/
theorem lintegral_canonicalStaticFieldLoopMeasure_cut (b : Box) (v : Interaction) (T : Temperature)
    {f : Torus b.side → ℝ} (hf : Measurable f) (s : ℝ)
    {g : LabelledEndpoints b → ℝ≥0∞} (hg : Measurable g) :
    let t := T.val⁻¹ / 2
    let a := s / T.val / 2
    (∫⁻ p, g p.2.1 ∂canonicalStaticFieldLoopMeasure b v T f s) =
      ENNReal.ofReal ((b.particles.factorial : ℝ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin b.particles), ∫⁻ e,
          g e * staticFieldEndpointKernel b v t f a e *
            staticFieldEndpointKernel b v t f a (e.1, relabelConfiguration b σ e.2)
          ∂EndpointVolume b := by
  intro t a
  have ht : 0 < t := div_pos (inv_pos.mpr T.property) (by norm_num)
  let W := staticFieldHalfWeight b f a
  let G (q : LabelledEndpoints b × (ConfigurationPath b.particles b.side ×
      ConfigurationPath b.particles b.side)) := (W q.2.1 * W q.2.2) * g q.1
  have hW : Measurable W := measurable_staticFieldHalfWeight b hf a
  have hG : Measurable G := ((hW.comp measurable_snd.fst).mul (hW.comp measurable_snd.snd)).mul
    (hg.comp measurable_fst)
  have hf' : Measurable (fun p : CanonicalLoopSample b ↦
      ENNReal.ofReal (Real.exp ((s / T.val) * canonicalStaticFieldOccupation b T f p))) :=
    ((measurable_canonicalStaticFieldOccupation b T hf).const_mul _).exp.ennreal_ofReal
  have hg' : Measurable (fun p : CanonicalLoopSample b ↦ g p.2.1) := hg.comp measurable_snd.fst
  rw [canonicalStaticFieldLoopMeasure, lintegral_withDensity_eq_lintegral_mul _ hf' hg']
  have hWeight (p : CanonicalLoopSample b) :
      ENNReal.ofReal (Real.exp ((s / T.val) * canonicalStaticFieldOccupation b T f p)) * g p.2.1 =
        G (canonicalLoopCutPaths b T p) := by
    unfold G W staticFieldHalfWeight canonicalLoopCutPaths canonicalStaticFieldOccupation
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  change (∫⁻ p : CanonicalLoopSample b,
    ENNReal.ofReal (Real.exp ((s / T.val) * canonicalStaticFieldOccupation b T f p)) * g p.2.1
    ∂permutationLoopMeasure b v t) = _
  simp_rw [hWeight]
  rw [permutationLoopMeasure, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have hObs : Measurable (fun p ↦ G (canonicalLoopCutPaths b T p)) :=
    hG.comp (measurable_canonicalLoopCutPaths b T)
  have hσ : Measurable (fun p : LoopPathSample b ↦ (σ, p)) := measurable_const.prodMk measurable_id
  rw [lintegral_map hObs hσ]
  have h := lintegral_fixedPermutationLoopMeasure_pinnedBranches b v ht σ hG
  change (∫⁻ p, G (p.1, singletonBathBranches b t (σ, p)) ∂fixedPermutationLoopMeasure b v t σ) = _
  rw [h]
  apply lintegral_congr
  intro e
  let e' := (e.1, relabelConfiguration b σ e.2)
  let μ := interactionPinnedBranchMeasure b v t e
  let ν := interactionPinnedBranchMeasure b v t e'
  let _ : IsFiniteMeasure ν := isFiniteMeasure_staticFieldReference b v ht e'
  let K (x : LabelledEndpoints b) := bridgeEndpointKernel b t (fun _ ↦ 1) x
  simp only [staticFieldEndpointKernel_eq_pinned b v ht hf a]
  change K e * K e' * (∫⁻ ω : ConfigurationPath b.particles b.side × ConfigurationPath b.particles b.side,
      (W ω.1 * W ω.2) * g e ∂μ.prod ν) =
    g e * (K e * ∫⁻ ω, W ω ∂μ) * (K e' * ∫⁻ ω, W ω ∂ν)
  have hWW : Measurable (fun ω : ConfigurationPath b.particles b.side ×
      ConfigurationPath b.particles b.side ↦ W ω.1 * W ω.2) :=
    (hW.comp measurable_fst).mul (hW.comp measurable_snd)
  rw [lintegral_mul_const _ hWW, lintegral_prod_mul hW.aemeasurable hW.aemeasurable]
  ac_rfl

end
end BoseEinstein
