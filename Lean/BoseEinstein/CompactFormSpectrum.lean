import BoseEinstein.CompactSpectrum
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Spectral decomposition of a compactly embedded form

A compact injective dense form embedding produces a basis of the wave
space from its resolvent. The pulled-back normalized eigenvectors give
Parseval in the form norm as well.
-/

namespace BoseEinstein

open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

variable {U H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The shifted resolvent of a densely embedded Hilbert form. -/
def compactFormResolvent (J : U →L[ℂ] H) : H →L[ℂ] H := J.comp J.adjoint

private theorem isCompactOperator_compactFormResolvent (J : U →L[ℂ] H)
    (hc : IsCompactOperator J) : IsCompactOperator (compactFormResolvent J) :=
  hc.comp_clm _

private theorem isSelfAdjoint_compactFormResolvent (J : U →L[ℂ] H) :
    IsSelfAdjoint (compactFormResolvent J) := by
  have h := J.adjoint.isPositive_adjoint_comp_self
  simpa only [compactFormResolvent, ContinuousLinearMap.adjoint_adjoint] using h.isSelfAdjoint

private theorem compactFormResolvent_injective (J : U →L[ℂ] H) (hd : DenseRange J) :
    Function.Injective (compactFormResolvent J) := by
  apply (J.self_comp_adjoint_injective_iff).2
  intro x y hxy
  apply ext_inner_right ℂ
  intro z
  exact hd.induction_on z (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)) fun u ↦ by
      rw [← J.adjoint_inner_left, ← J.adjoint_inner_left, hxy]

abbrev CompactFormIndex (J : U →L[ℂ] H) := CompactEigenIndex (compactFormResolvent J)

/-- A basis of the wave space diagonalizing the closed form. -/
def compactFormBasis (J : U →L[ℂ] H) (hc : IsCompactOperator J) (hd : DenseRange J) :
    HilbertBasis (CompactFormIndex J) ℂ H :=
  compactEigenbasis _ (isCompactOperator_compactFormResolvent J hc)
    (compactFormResolvent_injective J hd) (isSelfAdjoint_compactFormResolvent J)

/-- The energy read from an eigenvalue of the shifted resolvent. -/
def compactFormEnergy (J : U →L[ℂ] H) (i : CompactFormIndex J) : ℝ := i.1.re⁻¹ - 1

variable (J : U →L[ℂ] H) (hc : IsCompactOperator J) (hd : DenseRange J)

private theorem compactFormResolvent_apply (i : CompactFormIndex J) :
    J (J.adjoint (compactFormBasis J hc hd i)) =
      (i.1.re : ℂ) • compactFormBasis J hc hd i :=
  compactEigenbasis_apply _ _ _ _ i

private theorem compactFormEigenvalue_eq_norm_sq (i : CompactFormIndex J) :
    i.1.re = ‖J.adjoint (compactFormBasis J hc hd i)‖ ^ 2 := by
  let B := compactFormBasis J hc hd
  have h : ⟪J.adjoint (B i), J.adjoint (B i)⟫_ℂ = (i.1.re : ℂ) := by
    rw [J.adjoint_inner_left, compactFormResolvent_apply J hc hd, inner_smul_right,
      inner_self_eq_norm_sq_to_K, B.orthonormal.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one]
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : (‖J.adjoint (B i)‖ : ℂ) ^ 2 = (i.1.re : ℂ) := h
  exact_mod_cast h'.symm

include hc hd in
theorem compactFormEigenvalue_pos (i : CompactFormIndex J) : 0 < i.1.re := by
  have hz := compactEigenvalue_re_ne_zero (compactFormResolvent J)
    (isCompactOperator_compactFormResolvent J hc) (compactFormResolvent_injective J hd)
    (isSelfAdjoint_compactFormResolvent J) i
  rw [lt_iff_le_and_ne]
  exact ⟨(compactFormEigenvalue_eq_norm_sq J hc hd i).symm ▸ sq_nonneg _, Ne.symm hz⟩

include hc hd in
theorem compactFormEnergy_nonneg (hJ : ‖J‖ ≤ 1) (i : CompactFormIndex J) :
    0 ≤ compactFormEnergy J i := by
  have hμ := compactFormEigenvalue_pos J hc hd i
  have h := J.adjoint.le_opNorm (compactFormBasis J hc hd i)
  rw [ContinuousLinearMap.adjoint.norm_map, (compactFormBasis J hc hd).orthonormal.norm_eq_one, mul_one] at h
  have h₁ : i.1.re ≤ 1 := by
    rw [compactFormEigenvalue_eq_norm_sq J hc hd i]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (h.trans hJ) 2
  unfold compactFormEnergy
  rw [sub_nonneg, one_le_inv₀ hμ]
  exact h₁

/-- The form vector whose wave is the given normalized eigenvector. -/
def compactFormEigenform (i : CompactFormIndex J) : U :=
  (i.1.re : ℂ)⁻¹ • J.adjoint (compactFormBasis J hc hd i)

theorem compactFormEigenform_wave (i : CompactFormIndex J) :
    J (compactFormEigenform J hc hd i) = compactFormBasis J hc hd i := by
  rw [compactFormEigenform, map_smul, compactFormResolvent_apply,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (compactFormEigenvalue_pos J hc hd i).ne')]

theorem compactFormEigenform_energy (i : CompactFormIndex J) :
    ‖compactFormEigenform J hc hd i‖ ^ 2 - ‖J (compactFormEigenform J hc hd i)‖ ^ 2 =
      compactFormEnergy J i := by
  have hμ := compactFormEigenvalue_pos J hc hd i
  rw [compactFormEigenform_wave, (compactFormBasis J hc hd).orthonormal.norm_eq_one, one_pow,
    compactFormEigenform, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hμ, ← compactFormEigenvalue_eq_norm_sq J hc hd, compactFormEnergy]
  field_simp [hμ.ne']

private def compactFormUnitVector (i : CompactFormIndex J) : U :=
  ((Real.sqrt i.1.re : ℂ)⁻¹) • J.adjoint (compactFormBasis J hc hd i)

private theorem inner_compactFormUnitVector (i : CompactFormIndex J) (u : U) :
    ⟪compactFormUnitVector J hc hd i, u⟫_ℂ =
      ((Real.sqrt i.1.re : ℂ)⁻¹) * ⟪compactFormBasis J hc hd i, J u⟫_ℂ := by
  rw [compactFormUnitVector, inner_smul_left, ← J.adjoint_inner_left]
  simp only [map_inv₀, Complex.conj_ofReal]

private theorem orthonormal_compactFormUnitVector :
    Orthonormal ℂ (compactFormUnitVector J hc hd) := by
  classical
  let B := compactFormBasis J hc hd
  refine orthonormal_iff_ite.2 (fun i j ↦ ?_)
  rw [inner_compactFormUnitVector, compactFormUnitVector, map_smul, compactFormResolvent_apply,
    smul_smul, inner_smul_right]
  change (Real.sqrt i.1.re : ℂ)⁻¹ *
    (((Real.sqrt j.1.re : ℂ)⁻¹ * (j.1.re : ℂ)) * ⟪B i, B j⟫_ℂ) = _
  by_cases h : i = j
  · subst j
    rw [(orthonormal_iff_ite.mp B.orthonormal) i i]
    simp
    have hμ := compactFormEigenvalue_pos J hc hd i
    have hs := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hμ).ne'
    field_simp [hs]
    exact_mod_cast (Real.sq_sqrt hμ.le).symm
  · rw [(orthonormal_iff_ite.mp B.orthonormal) i j]
    simp only [ite_eq_right h, mul_zero]

private theorem orthogonalComplement_span_compactFormUnitVector (hi : Function.Injective J) :
    (Submodule.span ℂ (Set.range (compactFormUnitVector J hc hd)))ᗮ = ⊥ := by
  apply (Submodule.eq_bot_iff _).2
  intro u hu
  apply hi
  rw [map_zero]
  apply (compactFormBasis J hc hd).repr.injective
  ext i
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
  have h := ((Submodule.span ℂ (Set.range (compactFormUnitVector J hc hd))).mem_orthogonal u).1 hu
    _ (Submodule.subset_span (Set.mem_range_self i))
  rw [inner_compactFormUnitVector] at h
  have hs := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (compactFormEigenvalue_pos J hc hd i)).ne'
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hs)

private def compactFormDomainBasis (hi : Function.Injective J) : HilbertBasis (CompactFormIndex J) ℂ U :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_compactFormUnitVector J hc hd)
    (orthogonalComplement_span_compactFormUnitVector J hc hd hi)

private theorem norm_repr_compactFormDomainBasis_sq (hi : Function.Injective J)
    (u : U) (i : CompactFormIndex J) :
    ‖(compactFormDomainBasis J hc hd hi).repr u i‖ ^ 2 =
      i.1.re⁻¹ * ‖(compactFormBasis J hc hd).repr (J u) i‖ ^ 2 := by
  have hμ := compactFormEigenvalue_pos J hc hd i
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  change ‖⟪compactFormDomainBasis J hc hd hi i, u⟫_ℂ‖ ^ 2 = _
  rw [show compactFormDomainBasis J hc hd hi i = compactFormUnitVector J hc hd i by
    simp only [compactFormDomainBasis, HilbertBasis.coe_mkOfOrthogonalEqBot],
    inner_compactFormUnitVector, norm_mul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hμ.le]

/-- Parseval for the energy in the basis of the closed form. -/
theorem compactFormBasis_energy_hasSum (hi : Function.Injective J) (u : U) :
    HasSum (fun i ↦ compactFormEnergy J i * ‖(compactFormBasis J hc hd).repr (J u) i‖ ^ 2)
      (‖u‖ ^ 2 - ‖J u‖ ^ 2) := by
  let B := compactFormBasis J hc hd
  let F := compactFormDomainBasis J hc hd hi
  have hF : HasSum (fun i ↦ ‖F.repr u i‖ ^ 2) (‖u‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (F.repr u)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h
  have hB : HasSum (fun i ↦ ‖B.repr (J u) i‖ ^ 2) (‖J u‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr (J u))
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h
  refine (hF.sub hB).congr_fun (fun i ↦ ?_)
  rw [show ‖F.repr u i‖ ^ 2 = i.1.re⁻¹ * ‖B.repr (J u) i‖ ^ 2 from
    norm_repr_compactFormDomainBasis_sq J hc hd hi u i, compactFormEnergy, sub_mul, one_mul]

end
end BoseEinstein
