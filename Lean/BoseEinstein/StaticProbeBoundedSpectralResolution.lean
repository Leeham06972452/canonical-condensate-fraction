import BoseEinstein.StaticProbeBoundedSpectrum
import BoseEinstein.StaticProbeSpectralResolution
import BoseEinstein.SoftPathDifference
import BoseEinstein.CuttingCanonicalEigenjets

/-! Exact form energy of the bounded-interaction static probe heat spectrum. -/
namespace BoseEinstein

open Filter Set MeasureTheory
open OAI.HardSphere
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

open private dyadicTime_pos tendsto_dyadicTime from BoseEinstein.StaticProbeHardSphereEigen
open private tendsto_dyadicRepulsiveSlope from BoseEinstein.StaticProbeHardSphereForm
open private tendsto_repulsiveExpSlope abs_repulsiveExpSlope_le from BoseEinstein.StaticProbeHardSphereDerivative
open private boundedGradientJet boundedGradientJet_mem_formDomain from BoseEinstein.CuttingCanonicalEigenjets

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1400000 in
/-- The kinetic spectral expectation of a tilted heat eigenvector is finite.
It is controlled by its effective energy and the uniform field bound. -/
theorem summable_freeEnergy_of_boundedTiltedEigenvector (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : BosonicL2 b) {E : ℝ}
    (hx : staticProbeBoundedHeat b v hw hw₀ ht x = (Real.exp (-t * E) : ℂ) • x) :
    Summable (fun i ↦ occupationKineticEnergy b.side i * ‖(occupationBasis b).repr x i‖ ^ 2) := by
  let B := occupationBasis b
  let e : Occupation b.particles → ℝ := occupationKineticEnergy b.side
  let P (i : Occupation b.particles) := ‖B.repr x i‖ ^ 2
  let s (n : ℕ) := t * (1 / 2 : ℝ) ^ n
  obtain ⟨D, hD, hV⟩ := (Interaction.bounded v).pairEnergy_bounded b
  let M := b.particles * C + D
  have hs (n : ℕ) : 0 < s n := dyadicTime_pos ht n
  have hP : HasSum P (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map] using
      (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr x))
  refine summable_of_sum_le (c := (E + M) * ‖x‖ ^ 2)
    (fun i ↦ mul_nonneg (occupationKineticEnergy_nonneg b.side i) (sq_nonneg _)) ?_
  intro A
  let L (n : ℕ) := ∑ i ∈ A, ((1 - Real.exp (-(s n) * e i)) / s n) * P i
  let R (n : ℕ) := (((1 - Real.exp (-(s n) * E)) / s n) + M) * ‖x‖ ^ 2
  have hR : Tendsto R atTop (𝓝 ((E + M) * ‖x‖ ^ 2)) :=
    ((tendsto_dyadicRepulsiveSlope t E ht).add_const M).mul_const (‖x‖ ^ 2)
  have hL : Tendsto L atTop (𝓝 (∑ i ∈ A, e i * P i)) :=
    tendsto_finsetSum _ (fun i _ ↦ (tendsto_dyadicRepulsiveSlope t (e i) ht).mul_const (P i))
  refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall (fun n ↦ ?_))
  let f := (⟪x, bosonicFreeHeat b (s n) x⟫_ℂ).re
  have hU := bosonicFreeHeat_diagonal_hasSum b (hs n).le x
  have hSlope : HasSum (fun i ↦ ((1 - Real.exp (-(s n) * e i)) / s n) * P i) ((‖x‖ ^ 2 - f) / s n) := by
    refine ((hP.sub hU).div_const (s n)).congr_fun (fun i ↦ ?_)
    change ((1 - Real.exp (-(s n) * e i)) / s n) * P i = (P i - Real.exp (-(s n) * e i) * P i) / s n
    ring
  have hFirst : L n ≤ (‖x‖ ^ 2 - f) / s n := by
    rw [← hSlope.tsum_eq]
    apply hSlope.summable.sum_le_tsum
    intro i _
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hs n).le) (occupationKineticEnergy_nonneg b.side i))))
      (hs n).le) (sq_nonneg _)
  refine hFirst.trans ((div_le_iff₀ (hs n)).mpr ?_)
  have hDiag := abs_freeDiagonal_sub_boundedProbeDiagonal_le b v hw hw₀ hwC hD hV (hs n) x
  have hTilt : (⟪x, staticProbeBoundedHeat b v hw hw₀ (hs n) x⟫_ℂ).re =
      Real.exp (-(s n) * E) * ‖x‖ ^ 2 := by
    rw [staticProbeBoundedHeat_dyadic_apply_of_apply b v hw hw₀ hwC ht x hx n,
      inner_smul_right (𝕜 := ℂ) x x, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x]
    change ((Real.exp (-(s n) * E) : ℂ) * (‖x‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hTilt] at hDiag
  have hComp := (neg_le_abs (f - Real.exp (-(s n) * E) * ‖x‖ ^ 2)).trans hDiag
  have hEq : R n * s n = (1 - Real.exp (-(s n) * E) + s n * M) * ‖x‖ ^ 2 := by
    dsimp only [R]
    field_simp [(hs n).ne']
  rw [hEq]
  change -(f - Real.exp (-(s n) * E) * ‖x‖ ^ 2) ≤ s n * M * ‖x‖ ^ 2 at hComp
  linarith only [hComp]

theorem staticProbeBoundedHeat_eigenvector_mem_formRange (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : BosonicL2 b) {E : ℝ}
    (hx : staticProbeBoundedHeat b v hw hw₀ ht x = (Real.exp (-t * E) : ℂ) • x) :
    x ∈ Set.range (formEmbedding b (.bounded v)) := by
  have hS := summable_freeEnergy_of_boundedTiltedEigenvector b v hw hw₀ hwC ht x hx
  let G := boundedGradientJet b x hS
  let u : hilbertFormDomain b (.bounded v) :=
    ⟨(hilbertJetEquiv b).symm G, (mem_hilbertFormDomain b (.bounded v) _).2
      (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using boundedGradientJet_mem_formDomain b v x hS)⟩
  refine ⟨u, Subtype.ext ?_⟩
  rw [formEmbedding_val, show hilbertJetEquiv b u.val = G from (hilbertJetEquiv b).apply_symm_apply _]
  rfl

private theorem tendsto_bosonicFreeHeat_formSlope (b : Box) (x : BosonicL2 b) {Q : ℝ}
    (hE : HasSum (fun i ↦ occupationKineticEnergy b.side i * ‖(occupationBasis b).repr x i‖ ^ 2) Q) :
    Tendsto (fun t : ℝ ↦ ((⟪x, bosonicFreeHeat b t x⟫_ℂ).re - ‖x‖ ^ 2) / t)
      (𝓝[>] 0) (𝓝 (-Q)) := by
  let B := occupationBasis b
  let E : Occupation b.particles → ℝ := occupationKineticEnergy b.side
  let P (i : Occupation b.particles) := ‖B.repr x i‖ ^ 2
  have hP : HasSum P (‖x‖ ^ 2) := by
    simpa only [P, ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr x)
  have hLimit := tendsto_tsum_of_dominated_convergence hE.summable
    (fun i ↦ (tendsto_repulsiveExpSlope (E i)).mul_const (P i))
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, ‖((Real.exp (-t * E i) - 1) / t) * P i‖ ≤ E i * P i by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht i
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (abs_repulsiveExpSlope_le (occupationKineticEnergy_nonneg _ _) ht)
        (sq_nonneg _))
  have hLimit' : Tendsto (fun t : ℝ ↦ ∑' i, ((Real.exp (-t * E i) - 1) / t) * P i)
      (𝓝[>] 0) (𝓝 (-Q)) := by
    have hQ : (∑' i, E i * P i) = Q := hE.tsum_eq
    have heq : (∑' i, -E i * P i) = -Q := by simp only [neg_mul, tsum_neg, hQ]
    rwa [heq] at hLimit
  refine hLimit'.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  change 0 < t at ht
  have hQuot := ((bosonicFreeHeat_diagonal_hasSum b ht.le x).sub hP).div_const t
  refine (hQuot.congr_fun (fun i ↦ ?_)).tsum_eq
  change ((Real.exp (-t * E i) - 1) / t) * P i = (Real.exp (-t * E i) * P i - P i) / t
  ring

private theorem tendsto_softPathDiagonal_differenceQuotient (b : Box) (v : BoundedRepulsion)
    (x : BosonicL2 b) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      ((⟪x.val, labelledHeat b (.bounded v) t ht x.val⟫_ℂ).re -
        (⟪x, bosonicFreeHeat b t x⟫_ℂ).re) / t else 0)
      (𝓝[>] 0) (𝓝 (-(⟪x, bosonicPairOperator b (.bounded v) x⟫_ℂ).re)) := by
  let L : ConfigurationL2 b →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ x.val).restrictScalars ℝ)
  have h := (L.continuous.tendsto _).comp (tendsto_softPathDifferenceQuotient b v x.val)
  have hL : L (-(pairInteractionOperator b (.bounded v) x.val)) =
      -(⟪x, bosonicPairOperator b (.bounded v) x⟫_ℂ).re := by
    change (⟪x.val, -(pairInteractionOperator b (.bounded v) x.val)⟫_ℂ).re = _
    rw [inner_neg_right, Complex.neg_re]
    rfl
  rw [hL] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  change 0 < t at ht
  rw [dite_eq_left ht]
  change L (softPathDifferenceQuotient b v t x.val) = _
  rw [softPathDifferenceQuotient_of_nonneg b v ht.le]
  have hFree := DFunLike.congr_fun (freeTransition_subtypeL b ht.le) x
  change freeTransition b.particles b.side t x.val = (bosonicFreeHeat b t x).val at hFree
  change (⟪x.val, (t : ℂ)⁻¹ •
      (labelledHeat b (.bounded v) t ht x.val - freeTransition b.particles b.side t x.val)⟫_ℂ).re = _
  rw [hFree, inner_smul_right, inner_sub_right]
  simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_re]
  change t⁻¹ * (_ - (⟪x, bosonicFreeHeat b t x⟫_ℂ).re) = _
  ring

/-- At a form-domain state the tilted right slope reads the full bounded
pair energy and the exact one-body field occupation. -/
theorem tendsto_staticProbeBoundedHeat_formSlope (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hCont : ∀ᵐ x ∂volume, ContinuousAt w x)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C) (u : hilbertFormDomain b (.bounded v)) :
    let x := formEmbedding b (.bounded v) u
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      ((⟪x, staticProbeBoundedHeat b v hw hw₀ ht x⟫_ℂ).re - ‖x‖ ^ 2) / t else 0) (𝓝[>] 0)
        (𝓝 (-(quadraticEnergy b (.bounded v) (hilbertJetEquiv b u.val) +
          ∫ X, cutFieldSum b w X * ‖x.val X‖ ^ 2))) := by
  intro x
  let G := ∑ p : Direction b, ‖(hilbertJetEquiv b u.val).2 p‖ ^ 2
  let V := (⟪x, bosonicPairOperator b (.bounded v) x⟫_ℂ).re
  let P := ∫ X, cutFieldSum b w X * ‖x.val X‖ ^ 2
  have hForm : quadraticEnergy b (.bounded v) (hilbertJetEquiv b u.val) = G + V := by
    rw [quadraticEnergy_eq_fourier_pairing, (formEmbedding_kinetic_hasSum b (.bounded v) u).tsum_eq]
  rw [hForm, neg_add, neg_add]
  have hK := tendsto_bosonicFreeHeat_formSlope b x (formEmbedding_kinetic_hasSum b (.bounded v) u)
  have hV := tendsto_softPathDiagonal_differenceQuotient b v x
  have hW := tendsto_staticProbePathOperator_sub_boundedLabelledHeat_formSlope b v hw hCont hw₀ hwC x.val
  refine ((hK.add hV).add hW).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  change 0 < t at ht
  simp only [dite_eq_left ht]
  let e := (⟪x, bosonicFreeHeat b t x⟫_ℂ).re
  let f := (⟪x.val, labelledHeat b (.bounded v) t ht x.val⟫_ℂ).re
  let q := (⟪x.val, staticProbePathOperator b (.bounded v) hw hw₀ ht x.val⟫_ℂ).re
  change (e - ‖x‖ ^ 2) / t + (f - e) / t + (q - f) / t = (q - ‖x‖ ^ 2) / t
  ring

/-- The eigenvalue of the physical tilted semigroup is the total form energy. -/
theorem quadraticEnergy_add_staticField_eq_of_boundedTiltedEigenform
    (b : Box) (v : BoundedRepulsion) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hCont : ∀ᵐ x ∂volume, ContinuousAt w x) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (u : hilbertFormDomain b (.bounded v)) {E : ℝ} :
    let x := formEmbedding b (.bounded v) u
    staticProbeBoundedHeat b v hw hw₀ ht x = (Real.exp (-t * E) : ℂ) • x →
    quadraticEnergy b (.bounded v) (hilbertJetEquiv b u.val) +
      (∫ X, cutFieldSum b w X * ‖x.val X‖ ^ 2) = E * ‖x‖ ^ 2 := by
  intro x hx
  let s (n : ℕ) := t * (1 / 2 : ℝ) ^ n
  have hS : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_dyadicTime t, Eventually.of_forall (dyadicTime_pos ht)⟩
  have hD := (tendsto_staticProbeBoundedHeat_formSlope b v hw hCont hw₀ hwC u).comp hS
  have hE := ((tendsto_repulsiveExpSlope E).comp hS).mul_const (‖x‖ ^ 2)
  apply neg_injective
  have h : (fun n ↦ if hs : 0 < s n then
      ((⟪x, staticProbeBoundedHeat b v hw hw₀ hs x⟫_ℂ).re - ‖x‖ ^ 2) / (s n) else 0) =
      fun n ↦ ((Real.exp (-s n * E) - 1) / s n) * ‖x‖ ^ 2 := by
    funext n
    rw [dite_eq_left (dyadicTime_pos ht n), staticProbeBoundedHeat_dyadic_apply_of_apply b v hw hw₀ hwC ht x hx n,
      inner_smul_right (𝕜 := ℂ) x x, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x]
    change (((Real.exp (-s n * E) : ℂ) * (‖x‖ : ℂ) ^ 2).re - ‖x‖ ^ 2) / (s n) = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  change Tendsto _ atTop _ at hE
  have hD' : Tendsto (fun n ↦ if hs : 0 < s n then
      ((⟪x, staticProbeBoundedHeat b v hw hw₀ hs x⟫_ℂ).re - ‖x‖ ^ 2) / (s n) else 0) atTop
      (𝓝 (-(quadraticEnergy b (.bounded v) (hilbertJetEquiv b u.val) +
          ∫ X, cutFieldSum b w X * ‖x.val X‖ ^ 2))) := hD
  rw [h] at hD'
  exact (tendsto_nhds_unique hD' hE).trans (neg_mul _ _)

/-- A positive-time resolution consists of the actual physical heat
eigenvectors, represented in the bounded-interaction Dirichlet form. -/
structure StaticProbeBoundedSpectralResolution (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t) where
  Index : Type
  basis : HilbertBasis Index ℂ (BosonicL2 b)
  energy : Index → ℝ
  energy_nonneg : ∀ i, 0 ≤ energy i
  form : Index → hilbertFormDomain b (.bounded v)
  form_wave : ∀ i, formEmbedding b (.bounded v) (form i) = basis i
  heat_eigen : ∀ i, staticProbeBoundedHeat b v hw hw₀ ht (basis i) = (Real.exp (-t * energy i) : ℂ) • basis i
  energy_eq : ∀ i, quadraticEnergy b (.bounded v) (hilbertJetEquiv b (form i).val) +
    ∫ X, cutFieldSum b w X * ‖(basis i).val X‖ ^ 2 = energy i

set_option maxHeartbeats 1150000 in
/-- The physical repulsive bounded-interaction heat has a spectral resolution
with exact form energies for bounded probes continuous almost everywhere. -/
def staticProbeBoundedSpectralResolution (b : Box) (v : BoundedRepulsion)
    {w : Torus b.side → ℝ} (hw : Measurable w) (hCont : ∀ᵐ x ∂volume, ContinuousAt w x)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C) {t : ℝ} (ht : 0 < t) :
    StaticProbeBoundedSpectralResolution b v hw hw₀ ht := by
  let _ : CompleteSpace (BosonicL2 b) := (isClosed_bosonicSubmodule b).isComplete.completeSpace_coe
  let A := staticProbeBoundedHeat b v hw hw₀ ht
  let hc := isCompactOperator_staticProbeBoundedHeat b v hw hw₀ hwC ht
  let hi := injective_staticProbeBoundedHeat b v hw hw₀ hwC ht
  let hs := isSelfAdjoint_staticProbeBoundedHeat b v hw hw₀ ht
  let B := compactEigenbasis A hc hi hs
  let Λ (i : CompactEigenIndex A) := i.1.re
  have hEigen (i : CompactEigenIndex A) : A (B i) = (Λ i : ℂ) • B i := compactEigenbasis_apply A hc hi hs i
  have hΛ (i : CompactEigenIndex A) : 0 < Λ i ∧ Λ i ≤ 1 := by
    have hPos := (isPositive_staticProbeBoundedHeat b v hw hw₀ hwC ht).re_inner_nonneg_right (B i)
    change 0 ≤ RCLike.re ⟪B i, A (B i)⟫_ℂ at hPos
    have hNorm := B.orthonormal.norm_eq_one i
    rw [hEigen, inner_smul_right (𝕜 := ℂ) (B i) (B i),
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (B i), hNorm] at hPos
    have hlo : 0 ≤ Λ i := by
      change 0 ≤ ((Λ i : ℂ) * ((1 : ℝ) : ℂ) ^ 2).re at hPos
      simpa only [one_pow, mul_one, Complex.ofReal_one, Complex.ofReal_re] using hPos
    have hUpper := (A.le_opNorm (B i)).trans
      (mul_le_mul_of_nonneg_right (norm_staticProbeBoundedHeat_le_one b v hw hw₀ ht) (norm_nonneg _))
    rw [hEigen, norm_smul, hNorm, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hlo] at hUpper
    exact ⟨lt_of_le_of_ne hlo (Ne.symm (compactEigenvalue_re_ne_zero A hc hi hs i)), hUpper⟩
  let E (i : CompactEigenIndex A) := -Real.log (Λ i) / t
  have hE (i : CompactEigenIndex A) : 0 ≤ E i :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hΛ i).1.le (hΛ i).2)) ht.le
  have hHeat (i : CompactEigenIndex A) : A (B i) = (Real.exp (-t * E i) : ℂ) • B i := by
    rw [hEigen]
    have hExp : -t * E i = Real.log (Λ i) := by unfold E; field_simp [ht.ne']
    rw [hExp, Real.exp_log (hΛ i).1]
  have hRange (i : CompactEigenIndex A) := staticProbeBoundedHeat_eigenvector_mem_formRange b v hw hw₀ hwC ht (B i) (hHeat i)
  let U (i : CompactEigenIndex A) := (hRange i).choose
  have hU (i : CompactEigenIndex A) : formEmbedding b (.bounded v) (U i) = B i := (hRange i).choose_spec
  refine ⟨CompactEigenIndex A, B, E, hE, U, hU, hHeat, fun i ↦ ?_⟩
  have h := quadraticEnergy_add_staticField_eq_of_boundedTiltedEigenform b v hw hCont hw₀ hwC ht (U i)
    (E := E i) (by rw [hU]; exact hHeat i)
  rwa [hU, B.orthonormal.norm_eq_one i, one_pow, mul_one] at h


end
end BoseEinstein

