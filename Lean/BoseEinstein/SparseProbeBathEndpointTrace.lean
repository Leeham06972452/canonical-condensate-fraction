import BoseEinstein.SparseProbeBathEndpointPairing
import BoseEinstein.SparseFieldColdRawSingletonProduct

/-! # The bath endpoint test in the physical singleton trace coordinates -/

namespace BoseEinstein

open MeasureTheory Set Filter
open OAI.HardSphere
open scoped ENNReal ComplexConjugate

open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity
open private staticFieldEndpointKernel_attractive_ne_top from BoseEinstein.SparseFieldColdRawSingletonProduct
open private exists_bound_attractiveKernel from BoseEinstein.SparseFieldColdSingletonPairing

noncomputable section

set_option maxHeartbeats 2200000 in
/-- The full/bath endpoint pairing for an arbitrary bounded nonnegative
packet is the real singleton trace used in the thermal interpolation. -/
theorem sparseProbeTiltedArcRankOneTest_eq_attractiveTrace (b : Box) (m : ℕ) (v : Interaction)
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hfC : ∀ x, f x ≤ C)
    {g : Torus b.side → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) {M : ℝ} (hgM : ∀ x, g x ≤ M) :
    let B := b.withParticles (m + 1)
    let e : Fin m ⊕ Fin 1 ≃ Fin B.particles := finSumFinEquiv
    sparseProbeTiltedArcRankOneTest B m e v (fun x ↦ -f x) s h (fun x ↦ ENNReal.ofReal (g x)) =
      ENNReal.ofReal ((∫ p : LabelledEndpoints B,
        (symmetrizedAttractiveKernel B v h f p : ℂ) *
          coldAttractiveSingletonKernelTest b m v s f (fun x ↦ (g x : ℂ)) p ∂EndpointVolume B).re) := by
  intro B e
  let A := b.withParticles m
  let E := splitLoopEndpoints B e
  let j := e (.inr 0)
  let K := staticFieldEndpointKernel A v s f s
  let U := symmetrizedAttractiveKernel B v h f
  let W (p : LabelledEndpoints B) := U p * ((K (E p).1).toReal * (g (p.1 j) * g (p.2 j)))
  have hK : Measurable K := by
    change Measurable (staticFieldEndpointKernel A v s f s)
    rw [← wholePeriodInteractingFieldKernel_neg_eq_attractive]
    exact measurable_wholePeriodInteractingFieldKernel A v hf.neg s
  have hU : Measurable U := measurable_symmetrizedAttractiveKernel B v h hf hf₀ hfC
  have hU₀ (p : LabelledEndpoints B) : 0 ≤ U p := symmetrizedAttractiveKernel_nonneg B v h f p
  have hW₀ (p : LabelledEndpoints B) : 0 ≤ W p :=
    mul_nonneg (hU₀ p) (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (hg₀ _) (hg₀ _)))
  have hW : Measurable W := hU.mul (((hK.comp E.measurable.fst).ennreal_toReal).mul
    ((hg.comp ((measurable_pi_apply j).comp measurable_fst)).mul
      (hg.comp ((measurable_pi_apply j).comp measurable_snd))))
  obtain ⟨c, hc, hUc⟩ := symmetrizedAttractiveKernel_bounded B v hh hf hf₀ hfC
  obtain ⟨k, hk, hKk⟩ := exists_bound_attractiveKernel A v hs hf hf₀ hfC
  have hM₀ : 0 ≤ M := (hg₀ 0).trans (hgM 0)
  have hInt : Integrable W (EndpointVolume B) := by
    apply Integrable.of_bound hW.aestronglyMeasurable (c * (k * (M * M)))
    exact Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (hW₀ p)]
      have hK' : (K (E p).1).toReal ≤ k := by
        simpa only [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg] using hKk (E p).1
      have hg' := mul_le_mul (hgM (p.1 j)) (hgM (p.2 j)) (hg₀ _) hM₀
      have hKg := mul_le_mul hK' hg' (mul_nonneg (hg₀ _) (hg₀ _)) hk
      exact mul_le_mul (hUc p) hKg (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (hg₀ _) (hg₀ _))) hc
  have hCoords (p : LabelledEndpoints B) : (E p).2.1 0 = p.1 j ∧ (E p).2.2 0 = p.2 j := by
    change (splitCycleConfiguration B e p.1).2 0 = p.1 j ∧ (splitCycleConfiguration B e p.2).2 0 = p.2 j
    simp only [splitCycleConfiguration_snd, restrictConfiguration, j, Function.comp_apply, and_self]
  have hComplex (p : LabelledEndpoints B) :
      (U p : ℂ) * coldAttractiveSingletonKernelTest b m v s f (fun x ↦ (g x : ℂ)) p = (W p : ℂ) := by
    change (U p : ℂ) * (((K (E p).1).toReal : ℂ) *
      ((g ((E p).2.1 0) : ℂ) * conj (g ((E p).2.2 0) : ℂ))) = _
    rw [(hCoords p).1, (hCoords p).2]
    simp only [W, Complex.conj_ofReal, Complex.ofReal_mul]
  have hClose (p : LabelledEndpoints B) :
      ENNReal.ofReal (U p) = sparseProbeTiltedClosingKernel B v (fun x ↦ -f x) h p := by
    unfold U symmetrizedAttractiveKernel sparseProbeTiltedClosingKernel
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [ENNReal.ofReal_toReal (staticFieldEndpointKernel_attractive_ne_top B v hh hf hf₀ hfC _),
      wholePeriodInteractingFieldKernel_neg_eq_attractive]
  change sparseProbeTiltedArcRankOneTest B m e v (fun x ↦ -f x) s h (fun x ↦ ENNReal.ofReal (g x)) =
    ENNReal.ofReal ((∫ p : LabelledEndpoints B, (U p : ℂ) *
      coldAttractiveSingletonKernelTest b m v s f (fun x ↦ (g x : ℂ)) p ∂EndpointVolume B).re)
  simp_rw [hComplex]
  rw [integral_complex_ofReal, Complex.ofReal_re,
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hW₀)]
  unfold sparseProbeTiltedArcRankOneTest
  apply lintegral_congr
  intro p
  symm
  unfold W
  rw [ENNReal.ofReal_mul (hU₀ p), hClose, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (staticFieldEndpointKernel_attractive_ne_top A v hs hf hf₀ hfC _),
    ENNReal.ofReal_mul (hg₀ _)]
  rw [wholePeriodInteractingFieldKernel_neg_eq_attractive]
  change _ = K (E p).1 * sparseProbeTiltedClosingKernel B v (fun x ↦ -f x) h p *
    ENNReal.ofReal (g (p.1 j)) * ENNReal.ofReal (g (p.2 j))
  unfold K
  ac_rfl

end
end BoseEinstein
