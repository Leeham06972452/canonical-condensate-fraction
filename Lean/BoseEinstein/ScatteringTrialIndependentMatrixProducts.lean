import BoseEinstein.ScatteringTrialRankOneListCoefficients

/-!
# Integrating independent finite matrix insertions
-/

namespace BoseEinstein

open MeasureTheory Matrix
open scoped BigOperators Matrix

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Matrix obtained by integrating each entry of a measurable matrix field. -/
def scatteringIntegratedMatrix (μ : Measure Ω) (M : Ω → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of (fun i j ↦ ∫ x, M x i j ∂μ)

omit [MeasurableSpace Ω] in
private theorem productMatrix_cons (M : Ω → Matrix ι ι ℂ) (n : ℕ) (x : Ω) (X : Fin n → Ω) :
    (List.ofFn (fun i ↦ M (Fin.cons (α := fun _ ↦ Ω) x X i))).prod =
      M x * (List.ofFn (fun i ↦ M (X i))).prod := by
  rw [List.ofFn_succ, List.prod_cons]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The expectation of an ordered product of independent matrix fields
is the corresponding power of the entrywise expectation. -/
theorem integral_scatteringIndependentMatrixProducts (μ : Measure Ω) [SigmaFinite μ]
    (M : Ω → Matrix ι ι ℂ) (hM : ∀ i j, Integrable (fun x ↦ M x i j) μ) (n : ℕ) (i j : ι) :
    Integrable (fun X : Fin n → Ω ↦ ((List.ofFn (fun r ↦ M (X r))).prod) i j)
      (Measure.pi fun _ ↦ μ) ∧
    (∫ X : Fin n → Ω, ((List.ofFn (fun r ↦ M (X r))).prod) i j ∂Measure.pi (fun _ ↦ μ)) =
      (scatteringIntegratedMatrix μ M ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, pow_zero]
    constructor
    · let : IsFiniteMeasure (Measure.pi (fun _ : Fin 0 ↦ μ)) := ⟨by rw [Measure.pi_empty_univ]; exact ENNReal.one_lt_top⟩
      exact integrable_const _
    · rw [integral_const, measureReal_def, Measure.pi_empty_univ, ENNReal.toReal_one, one_smul]
  | succ n ih =>
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0
    let ν := Measure.pi (fun _ : Fin n ↦ μ)
    have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm E
    let f (X : Fin (n + 1) → Ω) := ((List.ofFn (fun r ↦ M (X r))).prod) i j
    let F (p : Ω × (Fin n → Ω)) (k : ι) := M p.1 i k *
      (((List.ofFn (fun r ↦ M (p.2 r))).prod) k j)
    have hForm (p : Ω × (Fin n → Ω)) : f (E.symm p) = ∑ k, F p k := by
      have he : E.symm p = Fin.cons (α := fun _ ↦ Ω) p.1 p.2 := by
        simp only [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
      dsimp only [f]
      rw [he, productMatrix_cons, Matrix.mul_apply]
    have hEach (k : ι) : Integrable (fun p ↦ F p k) (μ.prod ν) :=
      (hM i k).mul_prod (ih k j).1
    have hint : Integrable f (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
      rw [← hE.integrable_comp_emb E.symm.measurableEmbedding]
      exact (integrable_finsetSum _ (fun k _ ↦ hEach k)).congr (Filter.Eventually.of_forall (fun p ↦ (hForm p).symm))
    refine ⟨hint, ?_⟩
    change (∫ X, f X ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)) = _
    rw [← hE.integral_comp' f]
    simp_rw [hForm]
    rw [integral_finsetSum _ (fun k _ ↦ hEach k), pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact (integral_prod_mul _ _).trans (congrArg (fun a : ℂ ↦ (scatteringIntegratedMatrix μ M) i k * a) (ih k j).2)

/-- The cyclic coefficient of the integrated rank-one matrix equals
the spatial integral of the cycle product. -/
theorem integral_scatteringRankOne_cycle (μ : Measure Ω) [SigmaFinite μ]
    (u v : Ω → ι → ℂ) (h : ∀ i j, Integrable (fun x ↦ u x i * v x j) μ) (n : ℕ) :
    (∫ X : Fin (n + 1) → Ω, ∏ i, v (X i) ⬝ᵥ u (X (finRotate (n + 1) i))
      ∂Measure.pi (fun _ ↦ μ)) =
      ((scatteringIntegratedMatrix μ (fun x ↦ Matrix.vecMulVec (u x) (v x))) ^ (n + 1)).trace := by
  let M (x : Ω) := Matrix.vecMulVec (u x) (v x)
  have hM : ∀ i j, Integrable (fun x ↦ M x i j) μ := h
  simp_rw [← trace_rankOne_cyclic_product n (fun i ↦ u _) (fun i ↦ v _)]
  change (∫ X : Fin (n + 1) → Ω, ((List.ofFn (fun i ↦ M (X i))).prod).trace
    ∂Measure.pi (fun _ ↦ μ)) = _
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [integral_finsetSum _ (fun i _ ↦ (integral_scatteringIndependentMatrixProducts μ M hM _ i i).1)]
  exact Finset.sum_congr rfl (fun i _ ↦ (integral_scatteringIndependentMatrixProducts μ M hM _ i i).2)


/-- The open coefficient between two fixed modal vectors is the spatial
integral of all ordered rank-one insertions. -/
theorem integral_scatteringRankOne_open (μ : Measure Ω) [SigmaFinite μ]
    (u v : Ω → ι → ℂ) (h : ∀ i j, Integrable (fun x ↦ u x i * v x j) μ)
    (n : ℕ) (a b : ι → ℂ) :
    (∫ X : Fin (n + 1) → Ω, (a ⬝ᵥ u (X 0)) *
      (∏ i : Fin n, v (X i.castSucc) ⬝ᵥ u (X i.succ)) * (v (X (Fin.last n)) ⬝ᵥ b)
      ∂Measure.pi (fun _ ↦ μ)) =
      a ⬝ᵥ ((scatteringIntegratedMatrix μ (fun x ↦ Matrix.vecMulVec (u x) (v x))) ^ (n + 1) *ᵥ b) := by
  let M (x : Ω) := Matrix.vecMulVec (u x) (v x)
  let N (X : Fin (n + 1) → Ω) := (List.ofFn (fun r ↦ M (X r))).prod
  have hM : ∀ i j, Integrable (fun x ↦ M x i j) μ := h
  have hExpand (X : Fin (n + 1) → Ω) :
      (a ⬝ᵥ u (X 0)) * (∏ i : Fin n, v (X i.castSucc) ⬝ᵥ u (X i.succ)) *
          (v (X (Fin.last n)) ⬝ᵥ b) = a ⬝ᵥ (N X *ᵥ b) :=
    (dotProduct_rankOne_open_product n (fun i ↦ u (X i)) (fun i ↦ v (X i)) a b).symm
  simp_rw [hExpand, Matrix.dot_mulVec_eq_sum_sum]
  have hIntegrable (i j : ι) :
      Integrable (fun X ↦ a i * N X i j * b j) (Measure.pi (fun _ ↦ μ)) :=
    (((integral_scatteringIndependentMatrixProducts μ M hM _ i j).1).const_mul _).mul_const _
  rw [integral_finsetSum _ (fun j _ ↦ integrable_finsetSum _ (fun i _ ↦ hIntegrable i j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun i _ ↦ hIntegrable i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const, integral_const_mul]
  exact congrArg (fun z : ℂ ↦ a i * z * b j) (integral_scatteringIndependentMatrixProducts μ M hM _ i j).2

end
end BoseEinstein

