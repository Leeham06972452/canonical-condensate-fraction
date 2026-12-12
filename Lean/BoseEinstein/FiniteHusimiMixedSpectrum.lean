import BoseEinstein.FiniteModeHusimiEntropy
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral reduction of mixed coherent outcome densities
-/

namespace BoseEinstein

open InnerProductSpace MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

noncomputable section

/-- The finite-dimensional density operator of a summable mixture of
unnormalized vector states. -/
def finiteHusimiMixtureOperator {K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : K → ℝ) (u : K → H) : H →L[ℂ] H :=
  ∑' k, (w k : ℂ) • rankOne ℂ (u k) (u k)

section Operators

variable {K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {w : K → ℝ} {u : K → H}

private theorem finiteHusimiMixtureOperator_summable (hw : ∀ k, 0 ≤ w k)
    (hS : Summable (fun k ↦ w k * ‖u k‖ ^ 2)) :
    Summable (fun k ↦ (w k : ℂ) • rankOne ℂ (u k) (u k)) :=
  Summable.of_norm_bounded hS (fun k ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw k), norm_rankOne, ← pow_two])

private theorem finiteHusimiMixtureOperator_inner (hw : ∀ k, 0 ≤ w k) (hS : Summable (fun k ↦ w k * ‖u k‖ ^ 2))
    (a d : H) : ⟪a, finiteHusimiMixtureOperator w u d⟫_ℂ =
      ∑' k, (w k : ℂ) * (⟪a, u k⟫_ℂ * ⟪u k, d⟫_ℂ) := by
  let eval := (innerSL ℂ a).comp (ContinuousLinearMap.apply ℂ H d)
  change eval (∑' k, (w k : ℂ) • rankOne ℂ (u k) (u k)) = _
  rw [eval.map_tsum (finiteHusimiMixtureOperator_summable hw hS)]
  refine tsum_congr (fun k ↦ ?_)
  change ⟪a, ((w k : ℂ) • rankOne ℂ (u k) (u k)) d⟫_ℂ = _
  rw [smul_apply, inner_smul_right, inner_right_rankOne_apply]

omit [CompleteSpace H] in
private theorem finiteHusimiMixtureOperator_summable_diagonal (hw : ∀ k, 0 ≤ w k)
    (hS : Summable (fun k ↦ w k * ‖u k‖ ^ 2)) (a : H) :
    Summable (fun k ↦ w k * ‖⟪a, u k⟫_ℂ‖ ^ 2) := by
  refine (hS.mul_left (‖a‖ ^ 2)).of_nonneg_of_le (fun k ↦ mul_nonneg (hw k) (sq_nonneg _)) (fun k ↦ ?_)
  rw [mul_comm (‖a‖ ^ 2), mul_assoc, ← mul_pow, mul_comm ‖u k‖ ‖a‖]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2) (hw k)

private theorem finiteHusimiMixtureOperator_diagonal (hw : ∀ k, 0 ≤ w k)
    (hS : Summable (fun k ↦ w k * ‖u k‖ ^ 2)) (a : H) :
    ⟪a, finiteHusimiMixtureOperator w u a⟫_ℂ = ((∑' k, w k * ‖⟪a, u k⟫_ℂ‖ ^ 2) : ℝ) := by
  rw [finiteHusimiMixtureOperator_inner hw hS]
  have h := Complex.ofRealCLM.map_tsum (finiteHusimiMixtureOperator_summable_diagonal hw hS a)
  change ((∑' k, w k * ‖⟪a, u k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ∑' k, ((w k * ‖⟪a, u k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) at h
  rw [h]
  refine tsum_congr (fun k ↦ ?_)
  rw [← inner_conj_symm (u k) a, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

private theorem finiteHusimiMixtureOperator_symmetric (hw : ∀ k, 0 ≤ w k)
    (hS : Summable (fun k ↦ w k * ‖u k‖ ^ 2)) : (finiteHusimiMixtureOperator w u).toLinearMap.IsSymmetric := by
  intro a d
  change ⟪finiteHusimiMixtureOperator w u a, d⟫_ℂ = ⟪a, finiteHusimiMixtureOperator w u d⟫_ℂ
  have hEntry (x y : H) : Summable (fun k ↦ (w k : ℂ) * (⟪x, u k⟫_ℂ * ⟪u k, y⟫_ℂ)) := by
    let M := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)
    refine ((finiteHusimiMixtureOperator_summable hw hS).hasSum.mapL M).summable.congr (fun k ↦ ?_)
    change ⟪x, ((w k : ℂ) • rankOne ℂ (u k) (u k)) y⟫_ℂ = _
    rw [smul_apply, inner_smul_right, inner_right_rankOne_apply]
  rw [← inner_conj_symm (finiteHusimiMixtureOperator w u a) d,
    finiteHusimiMixtureOperator_inner hw hS, finiteHusimiMixtureOperator_inner hw hS]
  have h := Complex.conjCLE.toContinuousLinearMap.map_tsum (hEntry d a)
  change conj (∑' k, (w k : ℂ) * (⟪d, u k⟫_ℂ * ⟪u k, a⟫_ℂ)) =
    ∑' k, conj ((w k : ℂ) * (⟪d, u k⟫_ℂ * ⟪u k, a⟫_ℂ)) at h
  rw [h]
  refine tsum_congr (fun k ↦ ?_)
  rw [map_mul, map_mul, Complex.conj_ofReal, inner_conj_symm, inner_conj_symm, mul_comm ⟪u k, d⟫_ℂ]

end Operators

variable {A J K : Type*} [Fintype A] [Fintype J]

/-- A summable mixture of retained coherent amplitudes is the diagonal of
a normalized finite spectral state. -/
theorem exists_finiteHusimiMixedSpectrum (n : A → J → ℕ) (w : K → ℝ)
    (u : K → EuclideanSpace ℂ A) (hw : ∀ k, 0 ≤ w k)
    (hM : HasSum (fun k ↦ w k * ‖u k‖ ^ 2) 1) :
    ∃ (e : OrthonormalBasis (Fin (Fintype.card A)) ℂ (EuclideanSpace ℂ A)) (r : Fin (Fintype.card A) → ℝ),
      (∀ i, 0 ≤ r i) ∧ (∑ i, r i = 1) ∧ ∀ z : J → ℂ,
      (∑' k, ENNReal.ofReal (w k * ‖finiteHusimiAmplitude n (u k) z‖ ^ 2)) =
        ENNReal.ofReal (finiteHusimiSpectralDensity n e r z) := by
  let D := finiteHusimiMixtureOperator w u
  have hSym : D.toLinearMap.IsSymmetric := finiteHusimiMixtureOperator_symmetric hw hM.summable
  let hdim : Module.finrank ℂ (EuclideanSpace ℂ A) = Fintype.card A := finrank_euclideanSpace
  let e := hSym.eigenvectorBasis hdim
  let r := hSym.eigenvalues hdim
  have hEig (i) : D (e i) = (r i : ℂ) • e i := hSym.apply_eigenvectorBasis hdim i
  have hDiag (i) : r i = ∑' k, w k * ‖⟪e i, u k⟫_ℂ‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← finiteHusimiMixtureOperator_diagonal hw hM.summable]
    change _ = ⟪e i, D (e i)⟫_ℂ
    rw [hEig, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one]
    norm_num
  refine ⟨e, r, fun i ↦ (hDiag i).symm ▸ tsum_nonneg (fun k ↦ mul_nonneg (hw k) (sq_nonneg _)), ?_, ?_⟩
  · simp_rw [hDiag]
    rw [← Summable.tsum_finsetSum (fun i _ ↦ finiteHusimiMixtureOperator_summable_diagonal hw hM.summable (e i))]
    simp_rw [← Finset.mul_sum, e.sum_sq_norm_inner_right]
    exact hM.tsum_eq
  · intro z
    let a : EuclideanSpace ℂ A := WithLp.toLp 2 (fun j ↦ finiteHusimiCoefficient (n j) z)
    have hA (v : EuclideanSpace ℂ A) : finiteHusimiAmplitude n v z = ⟪a, v⟫_ℂ := by
      rw [PiLp.inner_apply]
      simp only [finiteHusimiAmplitude, RCLike.inner_apply']
      rfl
    simp_rw [hA]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hw k) (sq_nonneg _))
      (finiteHusimiMixtureOperator_summable_diagonal hw hM.summable a)]
    congr 1
    apply Complex.ofReal_injective
    rw [← finiteHusimiMixtureOperator_diagonal hw hM.summable]
    change ⟪a, D a⟫_ℂ = (finiteHusimiSpectralDensity n e r z : ℂ)
    have hExp : D a = ∑ i, ⟪e i, a⟫_ℂ • D (e i) := by
      conv_lhs => rw [← e.sum_repr' a]
      simp only [map_sum, map_smul]
    rw [hExp, inner_sum]
    unfold finiteHusimiSpectralDensity
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [hEig, inner_smul_right, inner_smul_right, hA, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, inner_conj_symm]
    ring

end
end BoseEinstein
