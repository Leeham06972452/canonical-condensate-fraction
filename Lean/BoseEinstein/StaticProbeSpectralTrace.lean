import BoseEinstein.StaticProbeSpectralResolution
import BoseEinstein.SparseFieldTimeCutTrace

/-! The repulsive Gibbs spectral trace with an insertion at the physical cut. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal InnerProductSpace ComplexConjugate

open private measurable_wholePeriodInteractingFieldKernel from BoseEinstein.SparseFieldTiltedStationarity
open private occupationTrace_cut_eq_weightedEigenTrace from BoseEinstein.SparseFieldTimeCutTrace

noncomputable section

set_option maxHeartbeats 1100000 in
private theorem lintegral_staticProbeCut_eq_occupationTrace
    (b : Box) (v : Interaction) (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hw₀ : ∀ x, 0 ≤ w x) {g : Configuration b → ℝ} (hg : Measurable g) (hg₀ : ∀ X, 0 ≤ g X)
    {L : ℝ} (hL : ∀ X, g X ≤ L) (hLp : MemLp (fun X ↦ (g X : ℂ)) ∞ volume) :
    let ht := half_pos (inv_pos.mpr T.property)
    let M := boundedRealMultiplication g hLp
    (∫⁻ p, ENNReal.ofReal (g p.2.1.1 ^ 2) ∂canonicalStaticFieldLoopMeasure b v T w (-1)) =
      ∑' n : Occupation b.particles, ENNReal.ofReal
        (‖M (staticProbePathOperator b v hw hw₀ ht ((occupationBasis b) n).val)‖ ^ 2) := by
  intro ht M
  let t := T.val⁻¹ / 2
  let K := wholePeriodInteractingFieldKernel b v t w
  obtain ⟨G, hG, hB⟩ := exists_wholePeriodInteractingFieldKernel_bound_of_repulsive b v ht hw₀
  let Q (p : LabelledEndpoints b) := ENNReal.ofReal (g p.1) * K p
  let B := ENNReal.ofReal L * G
  let A := M.comp (staticProbePathOperator b v hw hw₀ ht)
  have hQ : Measurable Q := ((hg.comp measurable_fst).ennreal_ofReal).mul
    (measurable_wholePeriodInteractingFieldKernel b v hw t)
  have hTop : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG
  have hQBound (p : LabelledEndpoints b) : Q p ≤ B := mul_le_mul' (ENNReal.ofReal_le_ofReal (hL p.1)) (hB p)
  have hRow (X : Configuration b) : boundedEndpointKernelRow b hQ hTop hQBound X =
      (g X : ℂ) • staticProbeKernelRow b v hw hw₀ ht X := by
    apply Lp.ext
    filter_upwards [boundedEndpointKernelRow_ae b hQ hTop hQBound X, staticProbeKernelRow_ae b v hw hw₀ ht X,
      Lp.coeFn_smul (g X : ℂ) (staticProbeKernelRow b v hw hw₀ ht X)] with Y hL hR hS
    rw [hL, hS, Pi.smul_apply, smul_eq_mul, hR]
    simp only [Q, K, t, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg₀ X), Complex.ofReal_mul]
  have hA (n : Occupation b.particles) : A ((occupationBasis b) n).val =ᵐ[volume]
      fun X ↦ ⟪boundedEndpointKernelRow b hQ hTop hQBound X, ((occupationBasis b) n).val⟫_ℂ := by
    let f := ((occupationBasis b) n).val
    filter_upwards [boundedRealMultiplication_ae g hLp (staticProbePathOperator b v hw hw₀ ht f),
      staticProbePathOperator_ae_row b v hw hw₀ ht f] with X hM hR
    change M (staticProbePathOperator b v hw hw₀ ht f) X = _ at hM
    change M (staticProbePathOperator b v hw hw₀ ht f) X = _
    rw [hM, hR, hRow, inner_smul_left, Complex.conj_ofReal]
  change _ = ∑' n : Occupation b.particles, ENNReal.ofReal (‖A ((occupationBasis b) n).val‖ ^ 2)
  let F (p : LabelledEndpoints b) := ENNReal.ofReal (g p.1 ^ 2)
  have hF : Measurable F := ((hg.comp measurable_fst).pow_const 2).ennreal_ofReal
  have hLoop := lintegral_canonicalStaticFieldLoopMeasure_cut b v T hw (-1) hF
  have hTime : (-1 : ℝ) / T.val / 2 = -t := by rw [neg_div, neg_div, one_div]
  rw [hTime] at hLoop
  change (∫⁻ p, F p.2.1 ∂canonicalStaticFieldLoopMeasure b v T w (-1)) = _
  rw [hLoop, occupationTrace_eq_boundedEndpointKernel b hQ hTop hQBound A hA]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply lintegral_congr
  intro p
  change ENNReal.ofReal (g p.1 ^ 2) * K p * K (p.1, relabelConfiguration b σ p.2) =
    Q p * Q (p.1, relabelConfiguration b σ p.2)
  rw [ENNReal.ofReal_pow (hg₀ p.1), pow_two]
  unfold Q
  ac_rfl

/-- The actual weighted cut agrees with the diagonal of the spectral Gibbs
operator for every bounded nonnegative symmetric squared multiplier. -/
theorem lintegral_staticProbeCut_eq_weightedSpectralTrace
    (b : Box) (a : {a : ℝ // 0 < a}) (T : Temperature) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hw₀ : ∀ x, 0 ≤ w x) {g : Configuration b → ℝ} (hg : Measurable g) (hg₀ : ∀ X, 0 ≤ g X)
    {L : ℝ} (hL : ∀ X, g X ≤ L) (hLp : MemLp (fun X ↦ (g X : ℂ)) ∞ volume)
    (hSym : ∀ (σ : Equiv.Perm (Fin b.particles)) X, g (relabelConfiguration b σ X) = g X) :
    let ht := half_pos (inv_pos.mpr T.property)
    ∀ {I : Type} (B : HilbertBasis I ℂ (HardSphereL2 b a.val)) (E : I → ℝ),
    (∀ i, staticProbeHardSphereHeat b a hw hw₀ ht (B i) = (Real.exp (-(T.val⁻¹ / 2) * E i) : ℂ) • B i) →
    (∫⁻ p, ENNReal.ofReal (g p.2.1.1 ^ 2) ∂canonicalStaticFieldLoopMeasure b (.hardSphere a) T w (-1)) =
      ∑' i, ENNReal.ofReal (boltzmannWeight E T i * ∫ X, g X ^ 2 * ‖(B i).val.val X‖ ^ 2) := by
  intro ht I B E hEigen
  let A := staticProbePathOperator b (.hardSphere a) hw hw₀ ht
  let M := boundedRealMultiplication g hLp
  let J : HardSphereL2 b a.val →ₗᵢ[ℂ] BosonicL2 b := (hardSphereSubmodule b a.val).subtypeₗᵢ
  have hR (y : BosonicL2 b) : ∃ x, (J x).val = A y.val :=
    ⟨⟨⟨A y.val, staticProbePathOperator_mem_bosonic b (.hardSphere a) hw hw₀ ht y⟩,
      staticProbePathOperator_mem_hardSphere b a hw hw₀ ht y⟩, rfl⟩
  have hE (i : I) : A (J (B i)).val = (Real.exp (-(T.val⁻¹ / 2) * E i) : ℂ) • (J (B i)).val := by
    exact congrArg (fun z : HardSphereL2 b a.val ↦ z.val.val) (hEigen i)
  rw [lintegral_staticProbeCut_eq_occupationTrace b (.hardSphere a) T hw hw₀ hg hg₀ hL hLp]
  rw [occupationTrace_cut_eq_weightedEigenTrace b T B J A M
    (isSelfAdjoint_staticProbePathOperator b (.hardSphere a) hw hw₀ ht)
    (isSelfAdjoint_boundedRealMultiplication g hLp) E hR (bosonic_boundedRealMultiplication b g hLp hSym) hE]
  apply tsum_congr
  intro i
  rw [norm_sq_boundedRealMultiplication_eq_integral]
  rfl

end
end BoseEinstein
