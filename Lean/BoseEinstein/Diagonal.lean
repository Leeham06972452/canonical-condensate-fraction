import Mathlib

/-!
# Bounded diagonal operators on square-summable sequences

A diagonal operator whose entries tend to zero along the cofinite filter is
compact. Its finite-coordinate truncations converge in operator norm.
-/

namespace BoseEinstein

open Filter
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

variable {ι : Type*}

local notation "Coeff" => lp (fun _ : ι ↦ ℂ) 2

/-- Multiplication by bounded diagonal coefficients in \(\ell^2\). -/
def diagonalLp (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) :
    Coeff →L[ℂ] Coeff :=
  lp.mapCLM 2 (fun i ↦ a i • ContinuousLinearMap.id ℂ ℂ) hC
    (fun i ↦ by simpa [norm_smul] using ha i)

@[simp] theorem diagonalLp_apply_apply (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (x : Coeff) (i : ι) :
    diagonalLp a hC ha x i = a i * x i :=
  rfl

theorem norm_diagonalLp_le (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) :
    ‖diagonalLp a hC ha‖ ≤ C :=
  lp.norm_mapCLM_le 2 (fun i ↦ a i • ContinuousLinearMap.id ℂ ℂ) hC
    (fun i ↦ by simpa [norm_smul] using ha i)

theorem diagonalLp_injective (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (ha₀ : ∀ i, a i ≠ 0) :
    Function.Injective (diagonalLp a hC ha) := by
  intro x y h
  apply lp.ext
  funext i
  exact mul_left_cancel₀ (ha₀ i) (congrArg (fun f : Coeff ↦ f i) h)

theorem isSelfAdjoint_diagonalLp (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (hreal : ∀ i, conj (a i) = a i) :
    IsSelfAdjoint (diagonalLp a hC ha) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪diagonalLp a hC ha x, y⟫_ℂ = ⟪x, diagonalLp a hC ha y⟫_ℂ
  rw [← (lp.hasSum_inner (diagonalLp a hC ha x) y).tsum_eq,
    ← (lp.hasSum_inner x (diagonalLp a hC ha y)).tsum_eq]
  apply tsum_congr
  intro i
  simp only [RCLike.inner_apply, diagonalLp_apply_apply, map_mul, hreal]
  ring

private theorem isCompactOperator_diagonalLp_truncated (a : ι → ℂ) (S : Finset ι)
    [DecidableEq ι] {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖if i ∈ S then a i else 0‖ ≤ C) :
    IsCompactOperator (diagonalLp (fun i ↦ if i ∈ S then a i else 0) hC ha) := by
  let A (i : ι) : Coeff →L[ℂ] Coeff :=
    (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i).comp
      (a i • lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i)
  have hA (i : ι) : IsCompactOperator (A i) := by
    have hsingle : IsCompactOperator (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i) :=
      isCompactOperator_of_locallyCompactSpace_rng (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i)
    exact hsingle.comp_clm (a i • lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i)
  have heq : diagonalLp (fun i ↦ if i ∈ S then a i else 0) hC ha = ∑ i ∈ S, A i := by
    ext x j
    simp only [diagonalLp_apply_apply, A, ContinuousLinearMap.comp_apply, sum_apply,
      lp.singleContinuousLinearMap_apply, smul_apply, lp.coeFn_sum, Finset.sum_apply,
      lp.single_apply, smul_eq_mul]
    change (if j ∈ S then a j else 0) * x j = ∑ i ∈ S, Pi.single i (a i * x i) j
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        exact Pi.single_eq_of_ne hi.symm _
      · exact fun h ↦ (h hj).elim
    · rw [ite_eq_right hj, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      exact Pi.single_eq_of_ne (fun h : j = i ↦ hj (h.symm ▸ hi)) _
  rw [heq]
  clear heq ha
  induction S using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : Coeff →L[ℂ] Coeff))
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i).add ih

theorem isCompactOperator_diagonalLp (a : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (hzero : Tendsto a cofinite (nhds 0)) :
    IsCompactOperator (diagonalLp a hC ha) := by
  classical
  let K : Set (Coeff →L[ℂ] Coeff) := { A | IsCompactOperator A }
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator
  change diagonalLp a hC ha ∈ K
  rw [← hK.closure_eq]
  refine Metric.mem_closure_iff.2 (fun ε hε ↦ ?_)
  have hhalf : 0 < ε / 2 := by positivity
  have hsmall : ∀ᶠ i : ι in cofinite, ‖a i‖ < ε / 2 :=
    (Metric.tendsto_nhds.1 hzero _ hhalf).mono (fun i hi ↦ by simpa only [dist_zero_right] using hi)
  have hfinite : { i | ‖a i‖ < ε / 2 }ᶜ.Finite := Filter.mem_cofinite.1 hsmall
  let S := hfinite.toFinset
  let aS (i : ι) := if i ∈ S then a i else 0
  have haS (i : ι) : ‖aS i‖ ≤ C := by
    unfold aS
    split_ifs
    · exact ha i
    · simpa only [norm_zero] using hC
  have hdiff (i : ι) : ‖a i - aS i‖ ≤ ε / 2 := by
    by_cases hi : i ∈ S
    · simpa only [aS, ite_eq_left hi, sub_self, norm_zero] using hhalf.le
    · have hsmall : ‖a i‖ < ε / 2 := by
        by_contra h
        exact hi ((Set.Finite.mem_toFinset hfinite).2 h)
      simpa only [aS, ite_eq_right hi, sub_zero] using hsmall.le
  refine ⟨diagonalLp aS hC haS, isCompactOperator_diagonalLp_truncated a S hC haS, ?_⟩
  have heq : diagonalLp a hC ha - diagonalLp aS hC haS =
      diagonalLp (fun i ↦ a i - aS i) hhalf.le hdiff := by
    ext x i
    change a i * x i - aS i * x i = (a i - aS i) * x i
    ring
  rw [dist_eq_norm, heq]
  exact (norm_diagonalLp_le _ _ _).trans_lt (by linarith)

end
end BoseEinstein
