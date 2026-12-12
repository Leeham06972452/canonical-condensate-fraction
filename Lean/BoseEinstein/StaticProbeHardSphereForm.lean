import BoseEinstein.StaticProbeHardSphereEigen

/-! The positive-time tilted heat eigenvectors lie in the physical form domain. -/

namespace BoseEinstein

open Filter Set
open OAI.HardSphere
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

open private compactFormDomainBasis compactFormUnitVector inner_compactFormUnitVector from BoseEinstein.CompactFormSpectrum
open private dyadicTime_pos tendsto_dyadicTime abs_hardSphereDiagonal_sub_tiltedDiagonal_le from BoseEinstein.StaticProbeHardSphereEigen
open private tendsto_repulsiveExpSlope from BoseEinstein.StaticProbeHardSphereDerivative

noncomputable section

private theorem mem_range_compactFormEmbedding_of_summable_energy {U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : U →L[ℂ] H) (hc : IsCompactOperator J) (hd : DenseRange J) (hi : Function.Injective J) (x : H)
    (hE : Summable (fun i ↦ compactFormEnergy J i * ‖(compactFormBasis J hc hd).repr x i‖ ^ 2)) :
    x ∈ Set.range J := by
  let B := compactFormBasis J hc hd
  let F := compactFormDomainBasis J hc hd hi
  let α (i : CompactFormIndex J) : ℂ := (Real.sqrt i.1.re : ℂ)⁻¹ * B.repr x i
  have hWave : Summable (fun i ↦ ‖B.repr x i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr x)).summable
  have hNorm (i : CompactFormIndex J) : ‖α i‖ ^ 2 = i.1.re⁻¹ * ‖B.repr x i‖ ^ 2 := by
    simp only [α, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (compactFormEigenvalue_pos J hc hd i).le]
  have hα : Memℓp α 2 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, hNorm]
    refine (hE.add hWave).congr (fun i ↦ ?_)
    change compactFormEnergy J i * ‖B.repr x i‖ ^ 2 + ‖B.repr x i‖ ^ 2 = _
    unfold compactFormEnergy
    ring
  let u := F.repr.symm ⟨α, hα⟩
  refine ⟨u, B.repr.injective ?_⟩
  ext i
  have hEq : F.repr u i = (Real.sqrt i.1.re : ℂ)⁻¹ * B.repr (J u) i := by
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
    have h := inner_compactFormUnitVector J hc hd i u
    simpa only [F, compactFormDomainBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, B] using h
  have hEq' : (Real.sqrt i.1.re : ℂ)⁻¹ * B.repr x i =
      (Real.sqrt i.1.re : ℂ)⁻¹ * B.repr (J u) i := by
    change F.repr (F.repr.symm ⟨α, hα⟩) i = _ at hEq
    rw [F.repr.apply_symm_apply] at hEq
    exact hEq
  have hCancel := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (compactFormEigenvalue_pos J hc hd i)).ne')
  exact (mul_left_cancel₀ hCancel hEq').symm

private theorem tendsto_dyadicRepulsiveSlope (t E : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ (1 - Real.exp (-(t * (1 / 2 : ℝ) ^ n) * E)) / (t * (1 / 2 : ℝ) ^ n))
      atTop (𝓝 E) := by
  let s (n : ℕ) := t * (1 / 2 : ℝ) ^ n
  have hS : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_dyadicTime t, Eventually.of_forall (dyadicTime_pos ht)⟩
  have h := ((tendsto_repulsiveExpSlope E).comp hS).neg
  rw [neg_neg] at h
  refine h.congr (fun n ↦ ?_)
  simp only [Function.comp_def, ← neg_div, neg_sub, s]

set_option maxHeartbeats 1400000 in
/-- The kinetic spectral expectation of a tilted heat eigenvector is finite.
It is controlled by its effective energy and the uniform field bound. -/
theorem hasSum_hardSphereEnergy_of_tilted_eigenvector (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : HardSphereL2 b a.val) {E : ℝ}
    (hx : staticProbeHardSphereHeat b a hw hw₀ ht x = (Real.exp (-t * E) : ℂ) • x) :
    Summable (fun i ↦ hardSphereEigenenergy b a i * ‖(hardSphereEigenbasis b a).repr x i‖ ^ 2) := by
  let B := hardSphereEigenbasis b a
  let e := hardSphereEigenenergy b a
  let P (i : HardSphereEigenIndex b a) := ‖B.repr x i‖ ^ 2
  let s (n : ℕ) := t * (1 / 2 : ℝ) ^ n
  let M := b.particles * C
  have hs (n : ℕ) : 0 < s n := dyadicTime_pos ht n
  have hP : HasSum P (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, B.repr.norm_map] using
      (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr x))
  refine summable_of_sum_le (c := (E + M) * ‖x‖ ^ 2)
    (fun i ↦ mul_nonneg (hardSphereEigenenergy_nonneg b a i) (sq_nonneg _)) ?_
  intro A
  let L (n : ℕ) := ∑ i ∈ A, ((1 - Real.exp (-(s n) * e i)) / s n) * P i
  let R (n : ℕ) := (((1 - Real.exp (-(s n) * E)) / s n) + M) * ‖x‖ ^ 2
  have hR : Tendsto R atTop (𝓝 ((E + M) * ‖x‖ ^ 2)) :=
    ((tendsto_dyadicRepulsiveSlope t E ht).add_const M).mul_const (‖x‖ ^ 2)
  have hL : Tendsto L atTop (𝓝 (∑ i ∈ A, e i * P i)) :=
    tendsto_finsetSum _ (fun i _ ↦ (tendsto_dyadicRepulsiveSlope t (e i) ht).mul_const (P i))
  refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall (fun n ↦ ?_))
  let f := (⟪x, hardSphereHeat b a (s n) (hs n).le x⟫_ℂ).re
  have hU := hardSphereHeat_diagonal_hasSum b a (hs n).le x
  have hSlope : HasSum (fun i ↦ ((1 - Real.exp (-(s n) * e i)) / s n) * P i) ((‖x‖ ^ 2 - f) / s n) := by
    refine ((hP.sub hU).div_const (s n)).congr_fun (fun i ↦ ?_)
    change ((1 - Real.exp (-(s n) * e i)) / s n) * P i = (P i - Real.exp (-(s n) * e i) * P i) / s n
    ring
  have hFirst : L n ≤ (‖x‖ ^ 2 - f) / s n := by
    rw [← hSlope.tsum_eq]
    apply hSlope.summable.sum_le_tsum
    intro i _
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hs n).le) (hardSphereEigenenergy_nonneg b a i))))
      (hs n).le) (sq_nonneg _)
  refine hFirst.trans ((div_le_iff₀ (hs n)).mpr ?_)
  have hDiag := abs_hardSphereDiagonal_sub_tiltedDiagonal_le b a hw hw₀ hwC (hs n) x
  have hTilt : (⟪x, staticProbeHardSphereHeat b a hw hw₀ (hs n) x⟫_ℂ).re =
      Real.exp (-(s n) * E) * ‖x‖ ^ 2 := by
    rw [staticProbeHardSphereHeat_dyadic_apply_of_apply b a hw hw₀ hwC ht x hx n,
      inner_smul_right, inner_self_eq_norm_sq_to_K]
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

/-- Positive-time eigenvectors of the actual tilted semigroup have physical
Dirichlet form representatives. -/
theorem staticProbeHardSphereHeat_eigenvector_mem_formRange (b : Box) (a : {a : ℝ // 0 < a})
    {w : Torus b.side → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) {C : ℝ} (hwC : ∀ x, |w x| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : HardSphereL2 b a.val) {E : ℝ}
    (hx : staticProbeHardSphereHeat b a hw hw₀ ht x = (Real.exp (-t * E) : ℂ) • x) :
    x ∈ Set.range (hardSphereFormEmbedding b a) :=
  mem_range_compactFormEmbedding_of_summable_energy (hardSphereFormEmbedding b a)
    (isCompactOperator_hardSphereFormEmbedding b a) (denseRange_hardSphereFormEmbedding b a)
    (hardSphereFormEmbedding_injective b a) x (hasSum_hardSphereEnergy_of_tilted_eigenvector b a hw hw₀ hwC ht x hx)

end
end BoseEinstein
