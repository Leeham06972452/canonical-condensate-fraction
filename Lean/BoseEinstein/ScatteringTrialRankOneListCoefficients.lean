import BoseEinstein.ScatteringTrialPhysicalFredholmSourceSeries

/-!
# Cyclic and open products of finite rank-one kernels
-/

namespace BoseEinstein

open Matrix
open scoped BigOperators Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem rankOne_product (n : ℕ) (u v : Fin (n + 1) → ι → ℂ) :
    (List.ofFn (fun i ↦ Matrix.vecMulVec (u i) (v i))).prod =
      (∏ i : Fin n, v i.castSucc ⬝ᵥ u i.succ) • Matrix.vecMulVec (u 0) (v (Fin.last n)) := by
  induction n with
  | zero =>
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Finset.univ_eq_empty, Finset.prod_empty, one_smul, Fin.last_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have hTail := ih (fun i ↦ u i.succ) (fun i ↦ v i.succ)
    change Matrix.vecMulVec (u 0) (v 0) * _ = _
    rw [hTail, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.vecMulVec_smul,
      smul_smul, Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last]
    rw [Matrix.vecMulVec_smul, mul_comm]

/-- The matrix trace of a product of rank-one insertions is exactly
the product of the corresponding cyclic kernel factors. -/
theorem trace_rankOne_cyclic_product (n : ℕ) (u v : Fin (n + 1) → ι → ℂ) :
    ((List.ofFn (fun i ↦ Matrix.vecMulVec (u i) (v i))).prod).trace =
      ∏ i, v i ⬝ᵥ u (finRotate (n + 1) i) := by
  rw [rankOne_product, Matrix.trace_smul, Matrix.trace_vecMulVec, Fin.prod_univ_castSucc, finRotate_last]
  rw [dotProduct_comm (u 0)]
  simp only [smul_eq_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h : finRotate (n + 1) i.castSucc = i.succ := Fin.ext <|
    coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)
  rw [h]

/-- The corresponding open product has one endpoint factor at each
end and no cyclic closing edge. -/
theorem dotProduct_rankOne_open_product (n : ℕ) (u v : Fin (n + 1) → ι → ℂ)
    (a b : ι → ℂ) :
    a ⬝ᵥ ((List.ofFn (fun i ↦ Matrix.vecMulVec (u i) (v i))).prod *ᵥ b) =
      (a ⬝ᵥ u 0) * (∏ i : Fin n, v i.castSucc ⬝ᵥ u i.succ) * (v (Fin.last n) ⬝ᵥ b) := by
  rw [rankOne_product, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

end
end BoseEinstein

