import BoseEinstein.IdealAnnulusTensorTrials

/-!
# Complex tensor trials in disjoint cells

The product can use complex local form vectors. The position inner
products factor and its directional derivative differentiates only
the local wave in the active cell.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section

variable {ι α : Type*} {κ : α → Type*} [Fintype α]

/-- The labelled tensor of complex cell waves. -/
def complexCellTensorWave (e : ι ≃ Σ j, κ j)
    (F : ∀ j, (κ j → Fin 3 → ℝ) → ℂ) (X : ι → Fin 3 → ℝ) : ℂ :=
  ∏ j, F j (gatherCell e j X)

theorem complexCellTensorWave_norm (e : ι ≃ Σ j, κ j)
    (F : ∀ j, (κ j → Fin 3 → ℝ) → ℂ) (X : ι → Fin 3 → ℝ) :
    ‖complexCellTensorWave e F X‖ = cellTensorWave e (fun j Y ↦ ‖F j Y‖) X :=
  norm_prod _ _

theorem support_complexCellTensorWave_subset (e : ι ≃ Σ j, κ j)
    {F : ∀ j, (κ j → Fin 3 → ℝ) → ℂ} (C : α → Set (Fin 3 → ℝ))
    (hF : ∀ j, Function.support (F j) ⊆ univ.pi (fun _ ↦ C j)) :
    Function.support (complexCellTensorWave e F) ⊆ univ.pi (fun i ↦ C (e i).1) := by
  have h (j : α) : Function.support (fun Y ↦ ‖F j Y‖) ⊆ univ.pi (fun _ ↦ C j) :=
    fun Y hY ↦ hF j (fun hz ↦ hY (by simp only [hz, norm_zero]))
  exact fun X hX ↦ support_cellTensorWave_subset e C h (by
    change cellTensorWave e (fun j Y ↦ ‖F j Y‖) X ≠ 0
    rw [← complexCellTensorWave_norm]
    exact norm_ne_zero_iff.mpr hX)

theorem complexCellTensorWave_permute (e : ι ≃ Σ j, κ j)
    {F : ∀ j, (κ j → Fin 3 → ℝ) → ℂ}
    (hF : ∀ j (σ : Equiv.Perm (κ j)) Y, F j (Y ∘ σ) = F j Y)
    (σ : Equiv.Perm ι) (hσ : (fun i ↦ (e (σ i)).1) = (fun i ↦ (e i).1))
    (X : ι → Fin 3 → ℝ) : complexCellTensorWave e F (X ∘ σ) = complexCellTensorWave e F X := by
  classical
  unfold complexCellTensorWave
  apply Finset.prod_congr rfl
  intro j _
  let q := σ.subtypePerm (p := fun i ↦ (e i).1 = j) (fun i ↦ by rw [congrFun hσ i])
  let t : κ j ≃ {i : ι // (e i).1 = j} := Equiv.ofBijective
    (fun a ↦ ⟨e.symm ⟨j, a⟩, by simp⟩) (by
      constructor
      · intro a d h
        exact (Sigma.mk.inj_iff.1 (e.symm.injective (congrArg Subtype.val h))).2.eq
      · rintro ⟨i, hi⟩
        generalize h : e i = z
        obtain ⟨k, a⟩ := z
        have hj : k = j := congrArg Sigma.fst h |>.symm.trans hi
        subst k
        exact ⟨a, Subtype.ext (e.symm_apply_eq.2 h.symm)⟩)
  let r := t.trans (q.trans t.symm)
  have hArg : gatherCell e j (X ∘ σ) = gatherCell e j X ∘ r := by
    funext a
    simp only [gatherCell_apply, Function.comp_apply]
    congr 1
    change (q (t a)).val = (t (r a)).val
    simp only [r, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [hArg, hF]

variable [Fintype ι] [∀ j, Fintype (κ j)]

theorem contDiff_complexCellTensorWave (e : ι ≃ Σ j, κ j)
    {F : ∀ j, (κ j → Fin 3 → ℝ) → ℂ} (hF : ∀ j, ContDiff ℝ smoothOrder (F j)) :
    ContDiff ℝ smoothOrder (complexCellTensorWave e F) :=
  contDiff_prod fun j _ ↦ (hF j).comp (gatherCell e j).contDiff

theorem integral_complexCellTensorWave_inner (e : ι ≃ Σ j, κ j)
    (F G : ∀ j, (κ j → Fin 3 → ℝ) → ℂ) :
    (∫ X, conj (complexCellTensorWave e F X) * complexCellTensorWave e G X) =
      ∏ j, ∫ Y, conj (F j Y) * G j Y := by
  simp only [complexCellTensorWave, map_prod, ← Finset.prod_mul_distrib]
  let H (j : α) (Y : κ j → Fin 3 → ℝ) := conj (F j Y) * G j Y
  have h := (measurePreserving_cellGroupedCoordinates e (volume : Measure (Fin 3 → ℝ))).integral_comp'
    (fun Y : ∀ j, κ j → Fin 3 → ℝ ↦ ∏ j, H j (Y j))
  rw [integral_fintype_prod_eq_prod (μ := fun j ↦ Measure.pi (fun _ : κ j ↦ (volume : Measure (Fin 3 → ℝ)))) H] at h
  have hg (X : ι → Fin 3 → ℝ) (j : α) : gatherCell e j X = fun i ↦ X (e.symm ⟨j, i⟩) :=
    funext (gatherCell_apply e j X)
  change (∫ X, ∏ j, H j (gatherCell e j X) ∂Measure.pi (fun _ : ι ↦ (volume : Measure (Fin 3 → ℝ)))) =
    ∏ j, ∫ Y, H j Y ∂Measure.pi (fun _ : κ j ↦ (volume : Measure (Fin 3 → ℝ)))
  simpa only [Function.comp_apply, funext (cellGroupedCoordinates_apply e _ _), hg] using h

omit [Fintype α] [Fintype ι] [∀ j, Fintype (κ j)] in
private theorem gatherCell_direction_same [DecidableEq ι] [∀ j, DecidableEq (κ j)]
    (e : ι ≃ Σ j, κ j) (j : α) (p : κ j × Fin 3) :
    gatherCell e j (cellDirection (e.symm ⟨j, p.1⟩, p.2)) = cellDirection p := by
  funext a
  simp only [gatherCell_apply, cellDirection]
  by_cases h : a = p.1
  · subst a
    simp only [Pi.single_eq_same]
  · have h' : e.symm ⟨j, a⟩ ≠ e.symm ⟨j, p.1⟩ :=
      fun he ↦ h ((Sigma.mk.inj_iff.1 (e.symm.injective he)).2.eq)
    rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h]

omit [Fintype α] [Fintype ι] [∀ j, Fintype (κ j)] in
private theorem gatherCell_direction_ne [DecidableEq ι]
    (e : ι ≃ Σ j, κ j) {i j : α} (hij : i ≠ j) (p : κ j × Fin 3) :
    gatherCell e i (cellDirection (e.symm ⟨j, p.1⟩, p.2)) = 0 := by
  funext a
  simp only [gatherCell_apply, cellDirection, Pi.zero_apply]
  rw [Pi.single_eq_of_ne]
  exact fun h ↦ hij (congrArg Sigma.fst (e.symm.injective h))

open Classical in
theorem fderiv_complexCellTensorWave [DecidableEq ι] [∀ j, DecidableEq (κ j)]
    (e : ι ≃ Σ j, κ j) {F : ∀ j, (κ j → Fin 3 → ℝ) → ℂ}
    (hF : ∀ j, Differentiable ℝ (F j)) (j : α) (p : κ j × Fin 3) (X : ι → Fin 3 → ℝ) :
    fderiv ℝ (complexCellTensorWave e F) X (cellDirection (e.symm ⟨j, p.1⟩, p.2)) =
      (∏ i ∈ Finset.univ.erase j, F i (gatherCell e i X)) *
        fderiv ℝ (F j) (gatherCell e j X) (cellDirection p) := by
  classical
  let D (i : α) := (fderiv ℝ (F i) (gatherCell e i X)).comp (gatherCell e i)
  have h (i : α) : HasFDerivAt (fun Z ↦ F i (gatherCell e i Z)) (D i) X :=
    (hF i (gatherCell e i X)).hasFDerivAt.comp X (gatherCell e i).hasFDerivAt
  let d := cellDirection (e.symm ⟨j, p.1⟩, p.2)
  change fderiv ℝ (fun Z ↦ ∏ i, F i (gatherCell e i Z)) X d = _
  rw [(HasFDerivAt.finsetProd (u := Finset.univ) fun i _ ↦ h i).fderiv,
    sum_apply, Fintype.sum_eq_single j]
  · rw [smul_apply, smul_eq_mul]
    congr 1
    change fderiv ℝ (F j) (gatherCell e j X) (gatherCell e j d) = _
    rw [gatherCell_direction_same]
  · intro i hi
    rw [smul_apply, smul_eq_mul,
      show D i d = fderiv ℝ (F i) (gatherCell e i X) (gatherCell e i d) from rfl,
      gatherCell_direction_ne e hi, map_zero, mul_zero]

open Classical in
theorem integral_fderiv_complexCellTensorWave_sq [DecidableEq ι] [∀ j, DecidableEq (κ j)]
    (e : ι ≃ Σ j, κ j) {F : ∀ j, (κ j → Fin 3 → ℝ) → ℂ}
    (hF : ∀ j, Differentiable ℝ (F j)) (j : α) (p : κ j × Fin 3) :
    (∫ X, ‖fderiv ℝ (complexCellTensorWave e F) X (cellDirection (e.symm ⟨j, p.1⟩, p.2))‖ ^ 2) =
      (∏ i ∈ Finset.univ.erase j, ∫ Y, ‖F i Y‖ ^ 2) *
        ∫ Y, ‖fderiv ℝ (F j) Y (cellDirection p)‖ ^ 2 := by
  classical
  let P (i : α) (Y : κ i → Fin 3 → ℝ) :=
    if h : i = j then (h ▸ (fun Z ↦ ‖fderiv ℝ (F j) Z (cellDirection p)‖ ^ 2) :
      (κ i → Fin 3 → ℝ) → ℝ) Y
    else ‖F i Y‖ ^ 2
  have hPj (Y : κ j → Fin 3 → ℝ) : P j Y = ‖fderiv ℝ (F j) Y (cellDirection p)‖ ^ 2 :=
    dite_eq_left rfl
  have hPi (i : α) (hi : i ∈ Finset.univ.erase j) (Y : κ i → Fin 3 → ℝ) : P i Y = ‖F i Y‖ ^ 2 := by
    simp only [P, dite_eq_right (Finset.ne_of_mem_erase hi)]
  have hPoint (X : ι → Fin 3 → ℝ) :
      ‖fderiv ℝ (complexCellTensorWave e F) X (cellDirection (e.symm ⟨j, p.1⟩, p.2))‖ ^ 2 =
        ∏ i, P i (gatherCell e i X) := by
    rw [fderiv_complexCellTensorWave e hF j p, norm_mul, norm_prod, mul_pow, ← Finset.prod_pow,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hPj]
    congr 1
    exact Finset.prod_congr rfl (fun i hi ↦ (hPi i hi _).symm)
  simp_rw [hPoint]
  have hG : (∫ X, ∏ i, P i (gatherCell e i X)) = ∏ i, ∫ Y, P i Y :=
    integral_cellGrouped_mul e (volume : Measure (Fin 3 → ℝ)) P
  rw [hG, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  · exact Finset.prod_congr rfl (fun i hi ↦ congrArg (fun f : (κ i → Fin 3 → ℝ) → ℝ ↦ ∫ Y, f Y) (funext (hPi i hi)))
  · simp only [hPj]

end
end
end BoseEinstein
