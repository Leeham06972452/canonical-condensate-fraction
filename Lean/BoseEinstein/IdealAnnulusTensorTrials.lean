import BoseEinstein.IdealAnnulusCellSymmetryNorms

/-!
# Labelled tensor trial energies

Grouping the labels according to their cells gives the product of the
local squared norms and the sum of the local normalized kinetic energies.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section

variable {ι α : Type*} {κ : α → Type*}

/-- View one occupied cell as a continuous linear coordinate projection. -/
def gatherCell (e : ι ≃ Σ j, κ j) (j : α) : (ι → Fin 3 → ℝ) →L[ℝ] (κ j → Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj (e.symm ⟨j, a⟩)

@[simp] theorem gatherCell_apply (e : ι ≃ Σ j, κ j) (j : α) (x : ι → Fin 3 → ℝ) (a : κ j) :
    gatherCell e j x a = x (e.symm ⟨j, a⟩) := rfl

variable [Fintype α] [Fintype ι] [∀ j, Fintype (κ j)]

/-- The tensor of the local cell waves in the original labelled coordinates. -/
def cellTensorWave (e : ι ≃ Σ j, κ j) (F : ∀ j, (κ j → Fin 3 → ℝ) → ℝ) (x : ι → Fin 3 → ℝ) : ℝ :=
  ∏ j, F j (gatherCell e j x)

theorem contDiff_cellTensorWave (e : ι ≃ Σ j, κ j) {F : ∀ j, (κ j → Fin 3 → ℝ) → ℝ}
    (hF : ∀ j, ContDiff ℝ smoothOrder (F j)) :
    ContDiff ℝ smoothOrder (cellTensorWave e F) :=
  contDiff_prod fun j _ ↦ (hF j).comp (gatherCell e j).contDiff

omit [Fintype ι] [∀ j, Fintype (κ j)] in
theorem support_cellTensorWave_subset (e : ι ≃ Σ j, κ j) {F : ∀ j, (κ j → Fin 3 → ℝ) → ℝ}
    (C : α → Set (Fin 3 → ℝ)) (hF : ∀ j, Function.support (F j) ⊆ univ.pi (fun _ ↦ C j)) :
    Function.support (cellTensorWave e F) ⊆ univ.pi (fun i ↦ C (e i).1) := by
  intro x hx
  refine mem_univ_pi.2 fun i ↦ ?_
  have hj : F (e i).1 (gatherCell e (e i).1 x) ≠ 0 := by
    intro hz
    exact (show cellTensorWave e F x ≠ 0 from hx)
      (Finset.prod_eq_zero (Finset.mem_univ (e i).1) hz)
  simpa only [gatherCell_apply, Sigma.eta, Equiv.symm_apply_apply] using
    (mem_univ_pi.1 (hF (e i).1 hj)) (e i).2

theorem integral_cellTensorWave_mul (e : ι ≃ Σ j, κ j)
    (F G : ∀ j, (κ j → Fin 3 → ℝ) → ℝ) :
    (∫ x, cellTensorWave e F x * cellTensorWave e G x) = ∏ j, ∫ y, F j y * G j y := by
  simp only [cellTensorWave, ← Finset.prod_mul_distrib]
  simp only [volume_pi]
  exact integral_cellGrouped_mul e volume (fun j y ↦ F j y * G j y)

omit [Fintype α] [Fintype ι] [∀ j, Fintype (κ j)] in
private theorem gatherCell_cellDirection_same [DecidableEq ι] [∀ j, DecidableEq (κ j)]
    (e : ι ≃ Σ j, κ j) (j : α) (p : κ j × Fin 3) :
    gatherCell e j (cellDirection (e.symm ⟨j, p.1⟩, p.2)) = cellDirection p := by
  funext a
  simp only [gatherCell_apply, cellDirection]
  by_cases h : a = p.1
  · subst a
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have h' : e.symm ⟨j, a⟩ ≠ e.symm ⟨j, p.1⟩ := by
      intro he
      exact h ((Sigma.mk.inj_iff.1 (e.symm.injective he)).2.eq)
    rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h]

omit [Fintype α] [Fintype ι] [∀ j, Fintype (κ j)] in
private theorem gatherCell_cellDirection_ne [DecidableEq ι]
    (e : ι ≃ Σ j, κ j) {i j : α} (hij : i ≠ j) (p : κ j × Fin 3) :
    gatherCell e i (cellDirection (e.symm ⟨j, p.1⟩, p.2)) = 0 := by
  funext a
  simp only [gatherCell_apply, cellDirection, Pi.zero_apply]
  rw [Pi.single_eq_of_ne]
  exact fun h ↦ hij (congrArg Sigma.fst (e.symm.injective h))

open Classical in
theorem fderiv_cellTensorWave [DecidableEq ι] [∀ j, DecidableEq (κ j)]
    (e : ι ≃ Σ j, κ j) {F : ∀ j, (κ j → Fin 3 → ℝ) → ℝ}
    (hF : ∀ j, Differentiable ℝ (F j)) (j : α) (p : κ j × Fin 3) (x : ι → Fin 3 → ℝ) :
    fderiv ℝ (cellTensorWave e F) x (cellDirection (e.symm ⟨j, p.1⟩, p.2)) =
      (∏ i ∈ Finset.univ.erase j, F i (gatherCell e i x)) *
        fderiv ℝ (F j) (gatherCell e j x) (cellDirection p) := by
  classical
  let D (i : α) := (fderiv ℝ (F i) (gatherCell e i x)).comp (gatherCell e i)
  have h (i : α) : HasFDerivAt (fun z ↦ F i (gatherCell e i z)) (D i) x :=
    ((hF i (gatherCell e i x)).hasFDerivAt.comp x (gatherCell e i).hasFDerivAt)
  let v := cellDirection (e.symm ⟨j, p.1⟩, p.2)
  change fderiv ℝ (fun x ↦ ∏ i, F i (gatherCell e i x)) x v = _
  rw [(HasFDerivAt.finsetProd (u := Finset.univ) fun i _ ↦ h i).fderiv, sum_apply, Fintype.sum_eq_single j]
  · rw [smul_apply, smul_eq_mul]
    congr 1
    change fderiv ℝ (F j) (gatherCell e j x) (gatherCell e j v) = _
    rw [gatherCell_cellDirection_same]
  · intro i hi
    rw [smul_apply, smul_eq_mul, show D i v = fderiv ℝ (F i) (gatherCell e i x) (gatherCell e i v) from rfl,
      gatherCell_cellDirection_ne e hi, map_zero, mul_zero]

private def cellLabelFiberEquiv (e : ι ≃ Σ j, κ j) (j : α) :
    κ j ≃ {i : ι // (e i).1 = j} :=
  Equiv.ofBijective (fun a ↦ ⟨e.symm ⟨j, a⟩, by simp only [Equiv.apply_symm_apply]⟩) (by
    constructor
    · intro a b h
      exact (Sigma.mk.inj_iff.1 (e.symm.injective (congrArg Subtype.val h))).2.eq
    · rintro ⟨i, hi⟩
      generalize h : e i = z
      obtain ⟨k, a⟩ := z
      have hj : k = j := congrArg Sigma.fst h |>.symm.trans hi
      subst k
      exact ⟨a, Subtype.ext (e.symm_apply_eq.2 h.symm)⟩)

omit [Fintype ι] [∀ j, Fintype (κ j)] in
/-- If all local waves are symmetric in their labels, the tensor is
invariant under every permutation preserving the cell assignment. -/
theorem cellTensorWave_permute (e : ι ≃ Σ j, κ j) {F : ∀ j, (κ j → Fin 3 → ℝ) → ℝ}
    (hF : ∀ j (σ : Equiv.Perm (κ j)) y, F j (y ∘ σ) = F j y)
    (σ : Equiv.Perm ι) (hσ : (fun i ↦ (e (σ i)).1) = (fun i ↦ (e i).1)) (x : ι → Fin 3 → ℝ) :
    cellTensorWave e F (x ∘ σ) = cellTensorWave e F x := by
  unfold cellTensorWave
  apply Finset.prod_congr rfl
  intro j _
  let q := σ.subtypePerm (p := fun i ↦ (e i).1 = j) (fun i ↦ by rw [congrFun hσ i])
  let t := cellLabelFiberEquiv e j
  let r := t.trans (q.trans t.symm)
  have hArg : gatherCell e j (x ∘ σ) = gatherCell e j x ∘ r := by
    funext a
    simp only [gatherCell_apply, Function.comp_apply]
    congr 1
    change (q (t a)).val = (t (r a)).val
    simp only [r, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [hArg, hF]

open Classical in
/-- The kinetic energy of a labelled tensor is the sum of the local
kinetic energies multiplied by the squared norms of its other factors. -/
theorem integral_fderiv_cellTensorWave_sq [DecidableEq ι] [∀ j, DecidableEq (κ j)]
    (e : ι ≃ Σ j, κ j) {F : ∀ j, (κ j → Fin 3 → ℝ) → ℝ}
    (hF : ∀ j, Differentiable ℝ (F j)) (j : α) (p : κ j × Fin 3) :
    (∫ x, fderiv ℝ (cellTensorWave e F) x (cellDirection (e.symm ⟨j, p.1⟩, p.2)) ^ 2) =
      (∏ i ∈ Finset.univ.erase j, ∫ y, F i y ^ 2) *
        ∫ y, fderiv ℝ (F j) y (cellDirection p) ^ 2 := by
  classical
  let v := cellDirection p
  let g (i : α) (y : κ i → Fin 3 → ℝ) :=
    if h : i = j then (h ▸ (fun y ↦ fderiv ℝ (F j) y v ^ 2) : (κ i → Fin 3 → ℝ) → ℝ) y
    else F i y ^ 2
  have gj (y : κ j → Fin 3 → ℝ) : g j y = fderiv ℝ (F j) y v ^ 2 := by
    simp only [g, dite_eq_left rfl]
  have gi (i : α) (hi : i ∈ Finset.univ.erase j) (y : κ i → Fin 3 → ℝ) : g i y = F i y ^ 2 := by
    simp only [g, dite_eq_right (Finset.mem_erase.1 hi).1]
  have hInt (x : ι → Fin 3 → ℝ) :
      fderiv ℝ (cellTensorWave e F) x (cellDirection (e.symm ⟨j, p.1⟩, p.2)) ^ 2 =
        ∏ i, g i (gatherCell e i x) := by
    rw [fderiv_cellTensorWave e hF j p, mul_pow, ← Finset.prod_pow,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), gj]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ (gi i hi _).symm
  simp_rw [hInt]
  have hGroup : (∫ x : ι → Fin 3 → ℝ, ∏ i, g i (gatherCell e i x)) = ∏ i, ∫ y : κ i → Fin 3 → ℝ, g i y :=
    integral_cellGrouped_mul e (volume : Measure (Fin 3 → ℝ)) g
  rw [hGroup, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by simp only [gi i hi]
  · simp only [gj, v]

open Classical in
theorem sum_integral_fderiv_cellTensorWave_sq [DecidableEq ι] [∀ j, DecidableEq (κ j)] (e : ι ≃ Σ j, κ j)
    {F : ∀ j, (κ j → Fin 3 → ℝ) → ℝ} (hF : ∀ j, Differentiable ℝ (F j))
    (hs : ∀ j, 0 < ∫ y, F j y ^ 2) :
    (∑ p : ι × Fin 3, ∫ x, fderiv ℝ (cellTensorWave e F) x (cellDirection p) ^ 2) =
      (∏ j, ∫ y, F j y ^ 2) * ∑ j, ((∑ p : κ j × Fin 3,
          ∫ y, fderiv ℝ (F j) y (cellDirection p) ^ 2) / (∫ y, F j y ^ 2)) := by
  classical
  let d := (e.prodCongr (Equiv.refl (Fin 3))).trans (Equiv.sigmaProdDistrib κ (Fin 3))
  let s (j : α) := ∫ y, F j y ^ 2
  let E (p : ι × Fin 3) := ∫ x, fderiv ℝ (cellTensorWave e F) x (cellDirection p) ^ 2
  change (∑ p, E p) = _
  rw [← Equiv.sum_comp d.symm E, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hCoord (p : κ j × Fin 3) : d.symm ⟨j, p⟩ = (e.symm ⟨j, p.1⟩, p.2) := rfl
  have hProd : (∏ i, s i) = (∏ i ∈ Finset.univ.erase j, s i) * s j :=
    (Finset.prod_erase_mul Finset.univ s (Finset.mem_univ j)).symm
  simp only [hCoord, E, integral_fderiv_cellTensorWave_sq e hF]
  rw [← Finset.mul_sum]
  change _ = (∏ i, s i) * _
  rw [hProd, mul_assoc, mul_div_cancel₀ _ (hs j).ne']

end

end
end BoseEinstein
