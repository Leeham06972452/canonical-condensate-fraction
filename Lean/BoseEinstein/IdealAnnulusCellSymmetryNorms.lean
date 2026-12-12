import BoseEinstein.IdealAnnulusCellSymmetry

/-!
# Norm and kinetic energy of symmetrized cell tensors

Distinct label allocations have disjoint position supports and disjoint
derivative supports. The normalized bosonic sum preserves both integrals.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private theorem integral_sum_mul_eq_sum_diagonal {Ω X : Type*} [Fintype Ω]
    [MeasurableSpace X] {μ : Measure X} (f g : Ω → X → ℝ)
    (hInt : ∀ i, Integrable (fun x ↦ f i x * g i x) μ)
    (hDis : ∀ i j, i ≠ j → ∀ x, f i x * g j x = 0) :
    (∫ x, (∑ i, f i x) * ∑ j, g j x ∂μ) = ∑ i, ∫ x, f i x * g i x ∂μ := by
  classical
  have hI (i j : Ω) : Integrable (fun x ↦ f i x * g j x) μ := by
    by_cases hij : i = j
    · subst j
      exact hInt i
    · have hz : (fun x ↦ f i x * g j x) = 0 := funext (hDis i j hij)
      rw [hz]
      exact integrable_zero X ℝ μ
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ hI i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hI i j), Fintype.sum_eq_single i]
  intro j hij
  simp only [hDis i j hij.symm, integral_zero]

section

variable {ι α : Type*} [Fintype ι] [Fintype α] {τ : ι → α}

private theorem integral_comp_cellRelabel (σ : Equiv.Perm ι) (F : (ι → Fin 3 → ℝ) → ℝ) :
    (∫ x, F (cellRelabel σ x)) = ∫ x, F x := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ Fin 3 → ℝ) σ.symm).integral_comp' F
  have hArg (x : ι → Fin 3 → ℝ) : MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Fin 3 → ℝ) σ.symm x = cellRelabel σ x := by
    funext i
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm,
      cellRelabel_apply]
  simpa only [Function.comp_apply, hArg] using h

omit [Fintype ι] [Fintype α] in
private theorem neighborhood_support_assignedCellWave_subset (v : CellAssignment τ)
    {F : (ι → Fin 3 → ℝ) → ℝ} (C : α → Set (Fin 3 → ℝ)) (hC : ∀ a, IsClosed (C a))
    (hF : Function.support F ⊆ univ.pi (fun i ↦ C (τ i))) :
    tsupport (assignedCellWave F v) ⊆ univ.pi (fun i ↦ C (v.val i)) :=
  closure_minimal (support_assignedCellWave_subset v C hF) (isClosed_set_pi (fun i _ ↦ hC (v.val i)))

/-- Symmetrizing in disjoint cells preserves the labelled tensor's
position inner product. -/
theorem integral_symmetrizeCellWave_mul (τ : ι → α) {F G : (ι → Fin 3 → ℝ) → ℝ}
    (C : α → Set (Fin 3 → ℝ)) (hC : Pairwise (fun a b ↦ Disjoint (C a) (C b)))
    (hF : Function.support F ⊆ univ.pi (fun i ↦ C (τ i)))
    (hG : Function.support G ⊆ univ.pi (fun i ↦ C (τ i)))
    (hI : Integrable (fun x ↦ F x * G x)) :
    (∫ x, symmetrizeCellWave τ F x * symmetrizeCellWave τ G x) = ∫ x, F x * G x := by
  classical
  let a : ℝ := (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹
  let f (v : CellAssignment τ) := assignedCellWave F v
  let g (v : CellAssignment τ) := assignedCellWave G v
  have hNonzero : (0 : ℝ) < Fintype.card (CellAssignment τ) := Nat.cast_pos.2 Fintype.card_pos
  have hNorm : a ^ 2 * (Fintype.card (CellAssignment τ) : ℝ) = 1 := by
    rw [show a = (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹ from rfl, inv_pow,
      Real.sq_sqrt hNonzero.le, inv_mul_cancel₀ hNonzero.ne']
  have hDis (v w : CellAssignment τ) (hvw : v ≠ w) (x : ι → Fin 3 → ℝ) : f v x * g w x = 0 := by
    by_contra h
    have ha : x ∈ Function.support (assignedCellWave F v) := (mul_ne_zero_iff.1 h).1
    have hb : x ∈ Function.support (assignedCellWave G w) := (mul_ne_zero_iff.1 h).2
    exact Set.disjoint_left.1 (disjoint_cellAssignment_rectangles C hC hvw)
      (support_assignedCellWave_subset v C hF ha) (support_assignedCellWave_subset w C hG hb)
  have hInt (v : CellAssignment τ) : Integrable (fun x ↦ f v x * g v x) :=
    (measurePreserving_cellRelabel v.representative.symm).integrable_comp_of_integrable hI
  have hMul (x : ι → Fin 3 → ℝ) : symmetrizeCellWave τ F x * symmetrizeCellWave τ G x =
      a ^ 2 * ((∑ v, f v x) * ∑ v, g v x) := by
    dsimp only [symmetrizeCellWave, a, f, g]
    ring
  have hDiag (v : CellAssignment τ) : (∫ x, f v x * g v x) = ∫ x, F x * G x :=
    integral_comp_cellRelabel v.representative.symm (fun x ↦ F x * G x)
  simp only [hMul, integral_const_mul, integral_sum_mul_eq_sum_diagonal f g hInt hDis, hDiag,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, hNorm, one_mul]

end

/-- A unit displacement in one label's Cartesian coordinate. -/
def cellDirection {ι : Type*} [DecidableEq ι] (p : ι × Fin 3) : ι → Fin 3 → ℝ :=
  Pi.single p.1 (Pi.single p.2 1)

theorem cellRelabel_cellDirection {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι)
    (p : ι × Fin 3) :
    cellRelabel σ (cellDirection p) = cellDirection (σ.symm p.1, p.2) := by
  funext i
  simp only [cellRelabel_apply, cellDirection]
  by_cases hi : i = σ.symm p.1
  · subst i
    simp only [σ.apply_symm_apply, Pi.single_eq_same]
  · have hi' : σ i ≠ p.1 := fun hp ↦ hi (σ.eq_symm_apply.2 hp)
    rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi']

theorem fderiv_assignedCellWave {ι α : Type*} [Fintype ι] [Fintype α] {τ : ι → α}
    {F : (ι → Fin 3 → ℝ) → ℝ} (hF : Differentiable ℝ F) (v : CellAssignment τ)
    (x e : ι → Fin 3 → ℝ) :
    fderiv ℝ (assignedCellWave F v) x e =
      fderiv ℝ F (cellRelabel v.representative.symm x) (cellRelabel v.representative.symm e) := by
  have h := ((hF (cellRelabel v.representative.symm x)).hasFDerivAt.comp x
    (cellRelabel v.representative.symm).hasFDerivAt).fderiv
  exact congrArg (fun f : (ι → Fin 3 → ℝ) →L[ℝ] ℝ ↦ f e) h

theorem fderiv_symmetrizeCellWave {ι α : Type*} [Fintype ι] [Fintype α] (τ : ι → α)
    {F : (ι → Fin 3 → ℝ) → ℝ} (hF : ContDiff ℝ smoothOrder F) (x e : ι → Fin 3 → ℝ) :
    fderiv ℝ (symmetrizeCellWave τ F) x e =
      (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹ *
        ∑ v : CellAssignment τ, fderiv ℝ (assignedCellWave F v) x e := by
  let a : ℝ := (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹
  have hSum := HasFDerivAt.fun_sum (u := Finset.univ) (x := x) fun v : CellAssignment τ ↦ fun _ ↦
    ((contDiff_assignedCellWave hF v).differentiable (by simp)).differentiableAt.hasFDerivAt
  change fderiv ℝ (a • (fun x ↦ ∑ v, assignedCellWave F v x)) x e = _
  rw [(hSum.const_smul a).fderiv, smul_apply, smul_eq_mul, sum_apply]

/-- Symmetrizing a compactly supported tensor in disjoint closed cells
preserves its total squared derivative norm. -/
theorem sum_integral_fderiv_symmetrizeCellWave_sq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (τ : ι → α) {F : (ι → Fin 3 → ℝ) → ℝ}
    (hF : ContDiff ℝ smoothOrder F) (hK : HasCompactSupport F)
    (C : α → Set (Fin 3 → ℝ)) (hClosed : ∀ a, IsClosed (C a))
    (hDis : Pairwise (fun a b ↦ Disjoint (C a) (C b)))
    (hSup : Function.support F ⊆ univ.pi (fun i ↦ C (τ i))) :
    (∑ p : ι × Fin 3, ∫ x, fderiv ℝ (symmetrizeCellWave τ F) x (cellDirection p) ^ 2) =
      ∑ p : ι × Fin 3, ∫ x, fderiv ℝ F x (cellDirection p) ^ 2 := by
  classical
  let a : ℝ := (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹
  let d (v : CellAssignment τ) (p : ι × Fin 3) (x : ι → Fin 3 → ℝ) :=
    fderiv ℝ (assignedCellWave F v) x (cellDirection p)
  let E (p : ι × Fin 3) := ∫ x, fderiv ℝ F x (cellDirection p) ^ 2
  let q (v : CellAssignment τ) : (ι × Fin 3) ≃ (ι × Fin 3) := v.representative.prodCongr (Equiv.refl _)
  have hI (p : ι × Fin 3) : Integrable (fun x ↦ fderiv ℝ F x (cellDirection p) ^ 2) := by
    have hc : Continuous (fun x ↦ fderiv ℝ F x (cellDirection p)) :=
      (hF.continuous_fderiv (by simp)).clm_apply continuous_const
    refine (hc.pow 2).integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) ?_)
    refine (closure_mono (fun x hx ↦ ?_)).trans (tsupport_fderiv_apply_subset ℝ (cellDirection p))
    change fderiv ℝ F x (cellDirection p) ≠ 0
    exact fun hz ↦ hx (show fderiv ℝ F x (cellDirection p) ^ 2 = 0 by rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  have hE (v : CellAssignment τ) (p : ι × Fin 3) (x : ι → Fin 3 → ℝ) :
      d v p x ^ 2 = fderiv ℝ F (cellRelabel v.representative.symm x) (cellDirection (q v p)) ^ 2 := by
    simp only [d, fderiv_assignedCellWave (hF.differentiable (by simp)), cellRelabel_cellDirection,
      Equiv.symm_symm]
    rfl
  have hCross (p : ι × Fin 3) (v w : CellAssignment τ) (hvw : v ≠ w) (x : ι → Fin 3 → ℝ) :
      d v p x * d w p x = 0 := by
    by_contra h
    have hv : x ∈ tsupport (assignedCellWave F v) := by
      by_contra hv
      apply (mul_ne_zero_iff.1 h).1
      change fderiv ℝ (assignedCellWave F v) x (cellDirection p) = 0
      rw [fderiv_of_notMem_tsupport ℝ hv, zero_apply]
    have hw : x ∈ tsupport (assignedCellWave F w) := by
      by_contra hw
      apply (mul_ne_zero_iff.1 h).2
      change fderiv ℝ (assignedCellWave F w) x (cellDirection p) = 0
      rw [fderiv_of_notMem_tsupport ℝ hw, zero_apply]
    exact Set.disjoint_left.1 (disjoint_cellAssignment_rectangles C hDis hvw)
      (neighborhood_support_assignedCellWave_subset v C hClosed hSup hv)
      (neighborhood_support_assignedCellWave_subset w C hClosed hSup hw)
  have hTerm (p : ι × Fin 3) :
      (∫ x, fderiv ℝ (symmetrizeCellWave τ F) x (cellDirection p) ^ 2) =
        a ^ 2 * ∑ v, E (q v p) := by
    simp only [fderiv_symmetrizeCellWave τ hF, mul_pow, integral_const_mul]
    change a ^ 2 * (∫ x, (∑ v, d v p x) ^ 2) = _
    have hInt (v : CellAssignment τ) : Integrable (fun x ↦ d v p x * d v p x) := by
      simp_rw [← pow_two, hE v p]
      exact (measurePreserving_cellRelabel v.representative.symm).integrable_comp_of_integrable (hI (q v p))
    congr 1
    calc
      _ = ∫ x, (∑ v, d v p x) * (∑ v, d v p x) := by simp only [pow_two]
      _ = ∑ v, ∫ x, d v p x * d v p x :=
        integral_sum_mul_eq_sum_diagonal (fun v x ↦ d v p x) (fun v x ↦ d v p x) hInt (hCross p)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        simp_rw [← pow_two, hE v p]
        exact integral_comp_cellRelabel v.representative.symm (fun x ↦ fderiv ℝ F x (cellDirection (q v p)) ^ 2)
  have hNonzero : (0 : ℝ) < Fintype.card (CellAssignment τ) := Nat.cast_pos.2 Fintype.card_pos
  have hNorm : a ^ 2 * (Fintype.card (CellAssignment τ) : ℝ) = 1 := by
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt hNonzero.le, inv_mul_cancel₀ hNonzero.ne']
  simp_rw [hTerm, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Equiv.sum_comp (q _) E, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, hNorm, one_mul]

end
end BoseEinstein
