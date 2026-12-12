import BoseEinstein.StaticProbeHardSphereForm
import BoseEinstein.StaticProbeQuarterField

/-! Form-energy identification of the physical tilted Gibbs spectrum. -/

namespace BoseEinstein

open Filter Set MeasureTheory
open OAI.HardSphere
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

open private dyadicTime_pos tendsto_dyadicTime from BoseEinstein.StaticProbeHardSphereEigen
open private tendsto_dyadicRepulsiveSlope from BoseEinstein.StaticProbeHardSphereForm

noncomputable section

set_option maxHeartbeats 1100000 in
/-- The Boltzmann energy of a tilted eigenvector agrees with the kinetic
Dirichlet form and the actual one-body field expectation. -/
theorem quadraticEnergy_add_staticField_eq_of_tiltedEigenform
    (b : Box) (a : {a : ℝ // 0 < a}) {w : Torus b.side → ℝ} (hw : Measurable w)
    (hCont : ∀ᵐ x ∂volume, ContinuousAt w x) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (u : hilbertFormDomain b (.hardSphere a)) {E : ℝ} :
    let x := hardSphereFormEmbedding b a u
    staticProbeHardSphereHeat b a hw hw₀ ht x = (Real.exp (-t * E) : ℂ) • x →
    quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val) + ∫ X, cutFieldSum b w X * ‖x.val.val X‖ ^ 2 =
      E * ‖x‖ ^ 2 := by
  intro x hx
  let ψ := formEmbedding b (.hardSphere a) u
  let F := staticProbePathDiagonal b (.hardSphere a) hw hw₀ ψ
  let s (n : ℕ) := t * (1 / 2 : ℝ) ^ n
  let Q := quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b u.val)
  let P := ∫ X, cutFieldSum b w X * ‖x.val.val X‖ ^ 2
  have hS : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_dyadicTime t, Eventually.of_forall (dyadicTime_pos ht)⟩
  have hInterval : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext t
    change 0 ≤ t ∧ t ≠ 0 ↔ 0 < t
    exact ⟨fun h ↦ lt_of_le_of_ne h.1 h.2.symm, fun h ↦ ⟨h.le, h.ne'⟩⟩
  have hD : HasDerivWithinAt F (-(Q + P)) (Ici 0) 0 :=
    hasDerivWithinAt_staticProbePathDiagonal_hardSphere_of_aeContinuousAt b a hw hCont hw₀ hwC u
  rw [hasDerivWithinAt_iff_tendsto_slope, hInterval] at hD
  have hD' := hD.comp hS
  have hZero : F 0 = ‖x‖ ^ 2 := by simp only [F, staticProbePathDiagonal, lt_irrefl, dite_false]; rfl
  have hPos (n : ℕ) : F (s n) = Real.exp (-(s n) * E) * ‖x‖ ^ 2 := by
    have htN : 0 < s n := dyadicTime_pos ht n
    have he := staticProbeHardSphereHeat_dyadic_apply_of_apply b a hw hw₀ hwC ht x hx n
    change staticProbeHardSphereHeat b a hw hw₀ htN x = _ at he
    change staticProbePathDiagonal b (.hardSphere a) hw hw₀ ψ (s n) = _
    rw [staticProbePathDiagonal_eq_inner b (.hardSphere a) hw hw₀ hwC ψ htN]
    change (⟪x, staticProbeHardSphereHeat b a hw hw₀ htN x⟫_ℂ).re = _
    rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ((Real.exp (-(s n) * E) : ℂ) * (‖x‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hLimit : Tendsto (fun n ↦ slope F 0 (s n)) atTop (𝓝 (-(E * ‖x‖ ^ 2))) := by
    refine (((tendsto_dyadicRepulsiveSlope t E ht).mul_const (‖x‖ ^ 2)).neg).congr (fun n ↦ ?_)
    rw [slope_def_module, sub_zero, smul_eq_mul, hZero, hPos]
    change -((1 - Real.exp (-(s n) * E)) / s n * ‖x‖ ^ 2) = _
    ring
  have hEq : -(Q + P) = -(E * ‖x‖ ^ 2) := tendsto_nhds_unique hD' hLimit
  exact neg_injective hEq

/-- A positive-time resolution consists of the actual physical heat
eigenvectors, represented in the hard-sphere Dirichlet form. -/
structure StaticProbeSpectralResolution (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t) where
  Index : Type
  basis : HilbertBasis Index ℂ (HardSphereL2 b a.val)
  energy : Index → ℝ
  energy_nonneg : ∀ i, 0 ≤ energy i
  form : Index → hilbertFormDomain b (.hardSphere a)
  form_wave : ∀ i, hardSphereFormEmbedding b a (form i) = basis i
  heat_eigen : ∀ i, staticProbeHardSphereHeat b a hw hw₀ ht (basis i) = (Real.exp (-t * energy i) : ℂ) • basis i
  energy_eq : ∀ i, quadraticEnergy b (.hardSphere a) (hilbertJetEquiv b (form i).val) +
    ∫ X, cutFieldSum b w X * ‖(basis i).val.val X‖ ^ 2 = energy i

set_option maxHeartbeats 1150000 in
/-- The physical repulsive hard-sphere heat has a spectral resolution
with exact form energies for bounded probes continuous almost everywhere. -/
def staticProbeSpectralResolution (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hCont : ∀ᵐ x ∂volume, ContinuousAt w x)
    (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C) {t : ℝ} (ht : 0 < t) :
    StaticProbeSpectralResolution b a hw hw₀ ht := by
  let A := staticProbeHardSphereHeat b a hw hw₀ ht
  let hc := isCompactOperator_staticProbeHardSphereHeat b a hw hw₀ hwC ht
  let hi := injective_staticProbeHardSphereHeat b a hw hw₀ hwC ht
  let hs := isSelfAdjoint_staticProbeHardSphereHeat b a hw hw₀ ht
  let B := compactEigenbasis A hc hi hs
  let Λ (i : CompactEigenIndex A) := i.1.re
  have hEigen (i : CompactEigenIndex A) : A (B i) = (Λ i : ℂ) • B i := compactEigenbasis_apply A hc hi hs i
  have hΛ (i : CompactEigenIndex A) : 0 < Λ i ∧ Λ i ≤ 1 := by
    have hPos := (isPositive_staticProbeHardSphereHeat b a hw hw₀ hwC ht).re_inner_nonneg_right (B i)
    change 0 ≤ RCLike.re ⟪B i, A (B i)⟫_ℂ at hPos
    have hNorm := B.orthonormal.norm_eq_one i
    rw [hEigen, inner_smul_right, inner_self_eq_norm_sq_to_K, hNorm] at hPos
    have hlo : 0 ≤ Λ i := by
      change 0 ≤ ((Λ i : ℂ) * ((1 : ℝ) : ℂ) ^ 2).re at hPos
      simpa only [one_pow, mul_one, Complex.ofReal_one, Complex.ofReal_re] using hPos
    have hUpper := (A.le_opNorm (B i)).trans
      (mul_le_mul_of_nonneg_right (norm_staticProbeHardSphereHeat_le_one b a hw hw₀ ht) (norm_nonneg _))
    rw [hEigen, norm_smul, hNorm, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hlo] at hUpper
    exact ⟨lt_of_le_of_ne hlo (Ne.symm (compactEigenvalue_re_ne_zero A hc hi hs i)), hUpper⟩
  let E (i : CompactEigenIndex A) := -Real.log (Λ i) / t
  have hE (i : CompactEigenIndex A) : 0 ≤ E i :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hΛ i).1.le (hΛ i).2)) ht.le
  have hHeat (i : CompactEigenIndex A) : A (B i) = (Real.exp (-t * E i) : ℂ) • B i := by
    rw [hEigen]
    have hExp : -t * E i = Real.log (Λ i) := by unfold E; field_simp [ht.ne']
    rw [hExp, Real.exp_log (hΛ i).1]
  have hRange (i : CompactEigenIndex A) := staticProbeHardSphereHeat_eigenvector_mem_formRange b a hw hw₀ hwC ht (B i) (hHeat i)
  let U (i : CompactEigenIndex A) := (hRange i).choose
  have hU (i : CompactEigenIndex A) : hardSphereFormEmbedding b a (U i) = B i := (hRange i).choose_spec
  refine ⟨CompactEigenIndex A, B, E, hE, U, hU, hHeat, fun i ↦ ?_⟩
  have h := quadraticEnergy_add_staticField_eq_of_tiltedEigenform b a hw hCont hw₀ hwC ht (U i)
    (E := E i) (by rw [hU]; exact hHeat i)
  rwa [hU, B.orthonormal.norm_eq_one i, one_pow, mul_one] at h

end
end BoseEinstein
