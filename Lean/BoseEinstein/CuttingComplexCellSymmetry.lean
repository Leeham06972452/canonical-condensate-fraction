import BoseEinstein.CuttingComplexCellTensor

/-!
# Disjoint-support bosonic symmetrization of complex waves

Only one allocation of the labels can contribute at a point. The
normalized symmetrization therefore preserves the position inner
product and the kinetic energy.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- The normalized bosonic sum over allocations of labels to cells. -/
def complexSymmetrizeCellWave (τ : ι → α) (F : (ι → Fin 3 → ℝ) → ℂ) (X : ι → Fin 3 → ℝ) : ℂ :=
  (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹ •
    ∑ v : CellAssignment τ, F (cellRelabel v.representative.symm X)

theorem contDiff_complexSymmetrizeCellWave (τ : ι → α) {F : (ι → Fin 3 → ℝ) → ℂ}
    (hF : ContDiff ℝ smoothOrder F) : ContDiff ℝ smoothOrder (complexSymmetrizeCellWave τ F) := by
  have h : ContDiff ℝ smoothOrder (fun X ↦ ∑ v : CellAssignment τ, F (cellRelabel v.representative.symm X)) :=
    ContDiff.sum (fun v _ ↦ hF.comp (cellRelabel v.representative.symm).contDiff)
  exact h.const_smul ((Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹)

theorem tsupport_complexSymmetrizeCellWave_subset (τ : ι → α) (F : (ι → Fin 3 → ℝ) → ℂ) :
    tsupport (complexSymmetrizeCellWave τ F) ⊆
      ⋃ v : CellAssignment τ, cellRelabel v.representative.symm ⁻¹' tsupport F := by
  refine closure_minimal ?_ (isClosed_iUnion_of_finite (fun v ↦
    (isClosed_tsupport F).preimage (cellRelabel v.representative.symm).continuous))
  intro X hX
  by_contra h
  have hz (v : CellAssignment τ) : F (cellRelabel v.representative.symm X) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hv ↦ h (mem_iUnion.2 ⟨v, hv⟩))
  exact hX (by simp only [complexSymmetrizeCellWave, hz, Finset.sum_const_zero, smul_zero])

theorem complexSymmetrizeCellWave_permute (τ : ι → α) {F : (ι → Fin 3 → ℝ) → ℂ}
    (hF : ∀ π : Equiv.Perm ι, (fun i ↦ τ (π i)) = τ → ∀ X, F (X ∘ π) = F X)
    (σ : Equiv.Perm ι) (X : ι → Fin 3 → ℝ) :
    complexSymmetrizeCellWave τ F (X ∘ σ) = complexSymmetrizeCellWave τ F X := by
  have h (φ : ℂ →+ ℝ) (Y : ι → Fin 3 → ℝ)
      (hφ : ∀ (a : ℝ) (z : ℂ), φ (a • z) = a * φ z) :
      φ (complexSymmetrizeCellWave τ F Y) = symmetrizeCellWave τ (φ ∘ F) Y := by
    simp only [complexSymmetrizeCellWave, symmetrizeCellWave, hφ, map_sum]
    rfl
  apply Complex.ext
  · change Complex.reAddGroupHom (complexSymmetrizeCellWave τ F (X ∘ σ)) =
      Complex.reAddGroupHom (complexSymmetrizeCellWave τ F X)
    have hr (a : ℝ) (z : ℂ) : Complex.reAddGroupHom (a • z) = a * Complex.reAddGroupHom z :=
      Complex.smul_re a z
    rw [h _ _ hr, h _ _ hr]
    exact symmetrizeCellWave_permute τ (F := Complex.reAddGroupHom ∘ F)
      (fun p hp Y ↦ congrArg Complex.reAddGroupHom (hF p hp Y)) σ X
  · change Complex.imAddGroupHom (complexSymmetrizeCellWave τ F (X ∘ σ)) =
      Complex.imAddGroupHom (complexSymmetrizeCellWave τ F X)
    have hi (a : ℝ) (z : ℂ) : Complex.imAddGroupHom (a • z) = a * Complex.imAddGroupHom z :=
      Complex.smul_im a z
    rw [h _ _ hi, h _ _ hi]
    exact symmetrizeCellWave_permute τ (F := Complex.imAddGroupHom ∘ F)
      (fun p hp Y ↦ congrArg Complex.imAddGroupHom (hF p hp Y)) σ X

omit [Fintype ι] [Fintype α] in
private theorem assignedComplexWave_support {τ : ι → α} {F : (ι → Fin 3 → ℝ) → ℂ}
    (v : CellAssignment τ) (C : α → Set (Fin 3 → ℝ))
    (hF : Function.support F ⊆ univ.pi (fun i ↦ C (τ i))) :
    Function.support (fun X ↦ F (cellRelabel v.representative.symm X)) ⊆
      univ.pi (fun i ↦ C (v.val i)) := by
  have h : Function.support (fun X ↦ ‖F X‖) ⊆ univ.pi (fun i ↦ C (τ i)) :=
    fun X hX ↦ hF (fun hz ↦ hX (by simp only [hz, norm_zero]))
  exact fun X hX ↦ support_assignedCellWave_subset v C h
    (show ‖F (cellRelabel v.representative.symm X)‖ ≠ 0 from norm_ne_zero_iff.mpr hX)

private theorem norm_sq_sum_of_atMostOne {I E : Type*} [Fintype I] [SeminormedAddCommGroup E]
    (x : I → E) (h : ∀ i j, i ≠ j → x i = 0 ∨ x j = 0) :
    ‖∑ i, x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  classical
  by_cases hz : ∃ i, x i ≠ 0
  · obtain ⟨i, hi⟩ := hz
    have h₀ (j : I) (hj : j ≠ i) : x j = 0 := (h j i hj).resolve_right hi
    rw [Fintype.sum_eq_single i h₀, Fintype.sum_eq_single i]
    exact fun j hj ↦ by simp [h₀ j hj]
  · have hZ (i : I) : x i = 0 := not_not.mp (fun hi ↦ hz ⟨i, hi⟩)
    simp only [hZ, Finset.sum_const_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

omit [Fintype α] in
private theorem integral_comp_cellRelabel_wave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Equiv.Perm ι) (W : (ι → Fin 3 → ℝ) → E) :
    (∫ X, W (cellRelabel σ X)) = ∫ X, W X := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ Fin 3 → ℝ) σ.symm).integral_comp' W
  have hArg (X : ι → Fin 3 → ℝ) : MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Fin 3 → ℝ) σ.symm X =
      cellRelabel σ X := by
    funext i
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm,
      cellRelabel_apply]
  simpa only [Function.comp_apply, hArg] using h

private theorem symmetrize_normalization_sq (τ : ι → α) :
    ((Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹) ^ 2 *
      (Fintype.card (CellAssignment τ) : ℝ) = 1 := by
  have h : (0 : ℝ) < Fintype.card (CellAssignment τ) := Nat.cast_pos.2 Fintype.card_pos
  rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- The position inner product is unchanged by normalized symmetrization
in disjoint cells. -/
theorem integral_complexSymmetrizeCellWave_inner (τ : ι → α) {F G : (ι → Fin 3 → ℝ) → ℂ}
    (C : α → Set (Fin 3 → ℝ)) (hC : Pairwise (fun a b ↦ Disjoint (C a) (C b)))
    (hF : Function.support F ⊆ univ.pi (fun i ↦ C (τ i)))
    (hG : Function.support G ⊆ univ.pi (fun i ↦ C (τ i)))
    (hI : Integrable (fun X ↦ conj (F X) * G X)) :
    (∫ X, conj (complexSymmetrizeCellWave τ F X) * complexSymmetrizeCellWave τ G X) =
      ∫ X, conj (F X) * G X := by
  classical
  let a := (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹
  let f (v : CellAssignment τ) (X : ι → Fin 3 → ℝ) := F (cellRelabel v.representative.symm X)
  let g (v : CellAssignment τ) (X : ι → Fin 3 → ℝ) := G (cellRelabel v.representative.symm X)
  have hCross (v w : CellAssignment τ) (hv : v ≠ w) (X : ι → Fin 3 → ℝ) :
      conj (f v X) * g w X = 0 := by
    by_contra hz
    have hf : f v X ≠ 0 := fun h ↦ hz (by simp only [h, map_zero, zero_mul])
    exact (disjoint_cellAssignment_rectangles C hC hv).le_bot
      ⟨assignedComplexWave_support v C hF hf,
        assignedComplexWave_support w C hG ((mul_ne_zero_iff.1 hz).2)⟩
  have hDiag (v : CellAssignment τ) : (∫ X, conj (f v X) * g v X) = ∫ X, conj (F X) * G X :=
    integral_comp_cellRelabel_wave v.representative.symm (fun X ↦ conj (F X) * G X)
  have hDI (v : CellAssignment τ) : Integrable (fun X ↦ conj (f v X) * g v X) :=
    (measurePreserving_cellRelabel v.representative.symm).integrable_comp_of_integrable hI
  have hP (X : ι → Fin 3 → ℝ) :
      conj (complexSymmetrizeCellWave τ F X) * complexSymmetrizeCellWave τ G X =
        (a : ℂ) ^ 2 * ∑ v : CellAssignment τ, conj (f v X) * g v X := by
    change conj (a • ∑ v, f v X) * (a • ∑ v, g v X) = _
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, map_sum]
    rw [pow_two, mul_mul_mul_comm]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ ↦ Fintype.sum_eq_single v (fun w hw ↦ hCross w v hw X))
  simp_rw [hP, integral_const_mul, integral_finsetSum _ (fun v _ ↦ hDI v), hDiag, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    symmetrize_normalization_sq τ, Complex.ofReal_one, one_mul]

/-- The squared norm of a symmetrized wave keeps any invariant
position weight. -/
theorem integral_complexSymmetrizeCellWave_weighted_sq (τ : ι → α)
    {F : (ι → Fin 3 → ℝ) → ℂ} (C : α → Set (Fin 3 → ℝ))
    (hC : Pairwise (fun a b ↦ Disjoint (C a) (C b)))
    (hF : Function.support F ⊆ univ.pi (fun i ↦ C (τ i))) {W : (ι → Fin 3 → ℝ) → ℝ}
    (hW : ∀ σ : Equiv.Perm ι, ∀ X, W (cellRelabel σ X) = W X)
    (hI : Integrable (fun X ↦ W X * ‖F X‖ ^ 2)) :
    (∫ X, W X * ‖complexSymmetrizeCellWave τ F X‖ ^ 2) = ∫ X, W X * ‖F X‖ ^ 2 := by
  classical
  let a := (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹
  let f (v : CellAssignment τ) (X : ι → Fin 3 → ℝ) := F (cellRelabel v.representative.symm X)
  have hP (X : ι → Fin 3 → ℝ) :
      W X * ‖complexSymmetrizeCellWave τ F X‖ ^ 2 = a ^ 2 *
        ∑ v : CellAssignment τ, W X * ‖f v X‖ ^ 2 := by
    change W X * ‖a • ∑ v, f v X‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sq_sum_of_atMostOne, ← Finset.mul_sum]
    · ring
    · intro v w h
      by_contra hz
      rcases not_or.mp hz with ⟨hv, hw⟩
      exact (disjoint_cellAssignment_rectangles C hC h).le_bot
        ⟨assignedComplexWave_support v C hF hv, assignedComplexWave_support w C hF hw⟩
  have hE (v : CellAssignment τ) (X : ι → Fin 3 → ℝ) :
      W X * ‖f v X‖ ^ 2 = W (cellRelabel v.representative.symm X) * ‖F (cellRelabel v.representative.symm X)‖ ^ 2 := by
    rw [hW]
  have hInt (v : CellAssignment τ) : Integrable (fun X ↦ W X * ‖f v X‖ ^ 2) := by
    simp_rw [hE]
    exact (measurePreserving_cellRelabel v.representative.symm).integrable_comp_of_integrable hI
  have hDiag (v : CellAssignment τ) : (∫ X, W X * ‖f v X‖ ^ 2) = ∫ X, W X * ‖F X‖ ^ 2 := by
    simp_rw [hE]
    exact integral_comp_cellRelabel_wave v.representative.symm (fun X ↦ W X * ‖F X‖ ^ 2)
  simp_rw [hP, integral_const_mul, integral_finsetSum _ (fun v _ ↦ hInt v), hDiag, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, symmetrize_normalization_sq τ, one_mul]

private theorem fderiv_complexSymmetrizeCellWave (τ : ι → α) {F : (ι → Fin 3 → ℝ) → ℂ}
    (hF : ContDiff ℝ smoothOrder F) (X d : ι → Fin 3 → ℝ) :
    fderiv ℝ (complexSymmetrizeCellWave τ F) X d =
      (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹ •
        ∑ v : CellAssignment τ, fderiv ℝ (fun Y ↦ F (cellRelabel v.representative.symm Y)) X d := by
  let f (v : CellAssignment τ) := fun Y ↦ F (cellRelabel v.representative.symm Y)
  let a := (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹
  have h (v : CellAssignment τ) : DifferentiableAt ℝ (f v) X :=
    ((hF.comp (cellRelabel v.representative.symm).contDiff).differentiable (by simp)) X
  have hD := HasFDerivAt.fun_sum (u := Finset.univ) (fun v _ ↦ (h v).hasFDerivAt)
  change fderiv ℝ (a • (fun Y ↦ ∑ v : CellAssignment τ, f v Y)) X d = _
  rw [(hD.const_smul a).fderiv, smul_apply, sum_apply]

/-- The sum of the squared derivatives is unchanged by symmetrizing in
disjoint closed cells. -/
theorem sum_integral_fderiv_complexSymmetrizeCellWave_sq [DecidableEq ι] (τ : ι → α)
    {F : (ι → Fin 3 → ℝ) → ℂ} (hF : ContDiff ℝ smoothOrder F) (hK : HasCompactSupport F)
    (C : α → Set (Fin 3 → ℝ)) (hClosed : ∀ a, IsClosed (C a))
    (hDis : Pairwise (fun a b ↦ Disjoint (C a) (C b)))
    (hSup : Function.support F ⊆ univ.pi (fun i ↦ C (τ i))) :
    (∑ p : ι × Fin 3, ∫ X, ‖fderiv ℝ (complexSymmetrizeCellWave τ F) X (cellDirection p)‖ ^ 2) =
      ∑ p : ι × Fin 3, ∫ X, ‖fderiv ℝ F X (cellDirection p)‖ ^ 2 := by
  classical
  let a := (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹
  let f (v : CellAssignment τ) := fun X ↦ F (cellRelabel v.representative.symm X)
  let q (v : CellAssignment τ) : (ι × Fin 3) ≃ (ι × Fin 3) := v.representative.prodCongr (Equiv.refl _)
  let D (v : CellAssignment τ) (p : ι × Fin 3) (X : ι → Fin 3 → ℝ) := fderiv ℝ (f v) X (cellDirection p)
  let E (p : ι × Fin 3) := ∫ X, ‖fderiv ℝ F X (cellDirection p)‖ ^ 2
  have hS (v : CellAssignment τ) : tsupport (f v) ⊆ univ.pi (fun i ↦ C (v.val i)) :=
    closure_minimal (assignedComplexWave_support v C hSup) (isClosed_set_pi (fun i _ ↦ hClosed (v.val i)))
  have hCross (v w : CellAssignment τ) (h : v ≠ w) (p : ι × Fin 3) (X : ι → Fin 3 → ℝ) :
      D v p X = 0 ∨ D w p X = 0 := by
    by_contra hz
    rcases not_or.mp hz with ⟨hv, hw⟩
    have ht (u : CellAssignment τ) (hu : D u p X ≠ 0) : X ∈ tsupport (f u) := by
      by_contra hn
      apply hu
      change fderiv ℝ (f u) X (cellDirection p) = 0
      rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]
    exact Set.disjoint_left.1 (disjoint_cellAssignment_rectangles C hDis h)
      (hS v (ht v hv)) (hS w (ht w hw))
  have hNorm (p : ι × Fin 3) (X : ι → Fin 3 → ℝ) :
      ‖fderiv ℝ (complexSymmetrizeCellWave τ F) X (cellDirection p)‖ ^ 2 =
        a ^ 2 * ∑ v : CellAssignment τ, ‖D v p X‖ ^ 2 := by
    rw [fderiv_complexSymmetrizeCellWave τ hF, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact congrArg ((a ^ 2) * ·) (norm_sq_sum_of_atMostOne (fun v ↦ D v p X) (fun v w h ↦ hCross v w h p X))
  have hD (v : CellAssignment τ) (p : ι × Fin 3) (X : ι → Fin 3 → ℝ) :
      D v p X = fderiv ℝ F (cellRelabel v.representative.symm X) (cellDirection (q v p)) := by
    have h := ((hF.differentiable (by simp) _).hasFDerivAt.comp X (cellRelabel v.representative.symm).hasFDerivAt).fderiv
    change fderiv ℝ (F ∘ cellRelabel v.representative.symm) X (cellDirection p) = _
    rw [h]
    change fderiv ℝ F (cellRelabel v.representative.symm X) (cellRelabel v.representative.symm (cellDirection p)) = _
    rw [cellRelabel_cellDirection, Equiv.symm_symm]
    rfl
  have hI (p : ι × Fin 3) : Integrable (fun X ↦ ‖fderiv ℝ F X (cellDirection p)‖ ^ 2) := by
    have hCont : Continuous (fun X ↦ fderiv ℝ F X (cellDirection p)) :=
      (hF.continuous_fderiv (by simp)).clm_apply continuous_const
    have hSupp' : Function.support (fun X ↦ ‖fderiv ℝ F X (cellDirection p)‖ ^ 2) ⊆
        Function.support (fun X ↦ fderiv ℝ F X (cellDirection p)) := by
      intro X hX hz
      exact hX (by simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)])
    have hSupp : tsupport (fun X ↦ ‖fderiv ℝ F X (cellDirection p)‖ ^ 2) ⊆ tsupport F :=
      (closure_mono hSupp').trans (tsupport_fderiv_apply_subset ℝ (cellDirection p))
    exact (hCont.norm.pow 2).integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) hSupp)
  have hID (v : CellAssignment τ) (p : ι × Fin 3) : Integrable (fun X ↦ ‖D v p X‖ ^ 2) := by
    simp_rw [hD]
    exact (measurePreserving_cellRelabel v.representative.symm).integrable_comp_of_integrable (hI (q v p))
  have hE (v : CellAssignment τ) (p : ι × Fin 3) : (∫ X, ‖D v p X‖ ^ 2) = E (q v p) := by
    simp_rw [hD]
    exact integral_comp_cellRelabel_wave v.representative.symm
      (fun X ↦ ‖fderiv ℝ F X (cellDirection (q v p))‖ ^ 2)
  have hTerms (p : ι × Fin 3) :
      (∫ X, ‖fderiv ℝ (complexSymmetrizeCellWave τ F) X (cellDirection p)‖ ^ 2) =
        a ^ 2 * ∑ v : CellAssignment τ, E (q v p) := by
    simp_rw [hNorm, integral_const_mul, integral_finsetSum _ (fun v _ ↦ hID v p), hE]
  simp_rw [hTerms, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, symmetrize_normalization_sq τ, one_mul]

end

end
end BoseEinstein
