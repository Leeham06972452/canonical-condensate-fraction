import BoseEinstein.IdealAnnulusCellDilation

/-!
# Symmetrizing occupied cell assignments

A configuration in a given packing determines its occupied cell for each
label. Distinct label assignments therefore have disjoint supports.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped BigOperators

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The label assignments obtained by permuting an initial allocation
of labels to cells. -/
def CellAssignment {ι α : Type*} (τ : ι → α) :=
  {v : ι → α // ∃ σ : Equiv.Perm ι, τ ∘ σ = v}

instance {ι α : Type*} [Fintype ι] [Fintype α] (τ : ι → α) : Fintype (CellAssignment τ) := by
  classical
  unfold CellAssignment
  infer_instance

instance {ι α : Type*} (τ : ι → α) : Nonempty (CellAssignment τ) :=
  ⟨⟨τ, ⟨Equiv.refl _, rfl⟩⟩⟩

namespace CellAssignment

variable {ι α : Type*} {τ : ι → α}

def representative (v : CellAssignment τ) : Equiv.Perm ι :=
  v.property.choose

theorem representative_apply (v : CellAssignment τ) (i : ι) :
    τ (v.representative i) = v.val i :=
  congrFun v.property.choose_spec i

def permute (σ : Equiv.Perm ι) : CellAssignment τ ≃ CellAssignment τ where
  toFun v := ⟨v.val ∘ σ, ⟨σ.trans v.representative, funext fun i ↦ representative_apply v (σ i)⟩⟩
  invFun v := ⟨v.val ∘ σ.symm, ⟨σ.symm.trans v.representative, funext fun i ↦ representative_apply v (σ.symm i)⟩⟩
  left_inv v := Subtype.ext (funext fun i ↦ by simp only [Function.comp_apply, Equiv.apply_symm_apply])
  right_inv v := Subtype.ext (funext fun i ↦ by simp only [Function.comp_apply, Equiv.symm_apply_apply])

@[simp] theorem permute_apply_val (σ : Equiv.Perm ι) (v : CellAssignment τ) :
    (CellAssignment.permute σ v).val = v.val ∘ σ := rfl

end CellAssignment

section

variable {ι α X : Type*} {τ : ι → α}

/-- The labelled wave obtained by moving the particle labels to a
specified allocation. -/
def assignedCellWave (F : (ι → X) → ℝ) (v : CellAssignment τ) (x : ι → X) : ℝ :=
  F (x ∘ v.representative.symm)

theorem assignedCellWave_of_representative {F : (ι → X) → ℝ} (v : CellAssignment τ)
    (hF : ∀ σ : Equiv.Perm ι, τ ∘ σ = τ → ∀ x, F (x ∘ σ) = F x)
    (σ : Equiv.Perm ι) (hσ : τ ∘ σ = v.val) (x : ι → X) :
    assignedCellWave F v x = F (x ∘ σ.symm) := by
  let q := v.representative.symm.trans σ
  have hq : τ ∘ q = τ := by
    funext i
    change τ (σ (v.representative.symm i)) = τ i
    change (τ ∘ σ) (v.representative.symm i) = τ i
    rw [hσ, ← v.representative_apply, v.representative.apply_symm_apply]
  have h := hF q hq (x ∘ σ.symm)
  simpa only [assignedCellWave, q, Function.comp_def, Equiv.trans_apply, Equiv.symm_apply_apply] using h

theorem assignedCellWave_permute {F : (ι → X) → ℝ} (v : CellAssignment τ)
    (hF : ∀ σ : Equiv.Perm ι, τ ∘ σ = τ → ∀ x, F (x ∘ σ) = F x)
    (σ : Equiv.Perm ι) (x : ι → X) :
    assignedCellWave F v (x ∘ σ) = assignedCellWave F (CellAssignment.permute σ.symm v) x := by
  rw [assignedCellWave_of_representative (CellAssignment.permute σ.symm v) hF
    (σ.symm.trans v.representative) (funext fun i ↦ v.representative_apply (σ.symm i))]
  rfl

variable [Fintype ι] [Fintype α]

/-- The normalized sum of a cell tensor over the distinct label allocations. -/
def symmetrizeCellWave (τ : ι → α) (F : (ι → X) → ℝ) (x : ι → X) : ℝ :=
  (Real.sqrt (Fintype.card (CellAssignment τ)))⁻¹ * ∑ v : CellAssignment τ, assignedCellWave F v x

theorem symmetrizeCellWave_permute (τ : ι → α) {F : (ι → X) → ℝ}
    (hF : ∀ σ : Equiv.Perm ι, τ ∘ σ = τ → ∀ x, F (x ∘ σ) = F x)
    (σ : Equiv.Perm ι) (x : ι → X) :
    symmetrizeCellWave τ F (x ∘ σ) = symmetrizeCellWave τ F x := by
  simp only [symmetrizeCellWave, fun v ↦ assignedCellWave_permute v hF σ x]
  rw [(CellAssignment.permute (τ := τ) σ.symm).sum_comp (fun v ↦ assignedCellWave F v x)]

omit [Fintype ι] [Fintype α] in
theorem support_assignedCellWave_subset {F : (ι → X) → ℝ} (v : CellAssignment τ)
    (C : α → Set X) (hF : Function.support F ⊆ univ.pi (fun i ↦ C (τ i))) :
    Function.support (assignedCellWave F v) ⊆ univ.pi (fun i ↦ C (v.val i)) := by
  intro x hx
  have h := mem_univ_pi.1 (hF (show x ∘ v.representative.symm ∈ Function.support F from hx))
  refine mem_univ_pi.2 fun i ↦ ?_
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, CellAssignment.representative_apply] using
    h (v.representative i)

theorem support_symmetrizeCellWave_subset (τ : ι → α) {F : (ι → X) → ℝ}
    (C : α → Set X) (hF : Function.support F ⊆ univ.pi (fun i ↦ C (τ i))) :
    Function.support (symmetrizeCellWave τ F) ⊆ ⋃ v : CellAssignment τ, univ.pi (fun i ↦ C (v.val i)) := by
  intro x hx
  by_contra! h
  change symmetrizeCellWave τ F x ≠ 0 at hx
  apply hx
  have hz (v : CellAssignment τ) : assignedCellWave F v x = 0 := by
    exact Function.notMem_support.1 (fun hv ↦ h (mem_iUnion.2 ⟨v, support_assignedCellWave_subset v C hF hv⟩))
  simp only [symmetrizeCellWave, hz, Finset.sum_const_zero, mul_zero]

omit [Fintype ι] [Fintype α] in
theorem disjoint_cellAssignment_rectangles (C : α → Set X)
    (hC : Pairwise (fun a b ↦ Disjoint (C a) (C b))) {v w : CellAssignment τ} (hvw : v ≠ w) :
    Disjoint (univ.pi fun i ↦ C (v.val i)) (univ.pi fun i ↦ C (w.val i)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (fun h ↦ hvw (Subtype.ext h))
  exact Set.disjoint_left.2 fun x hv hw ↦ Set.disjoint_left.1 (hC hi) (mem_univ_pi.1 hv i) (mem_univ_pi.1 hw i)

end

section Relabel

variable {ι : Type*} [Fintype ι]

/-- Permuting the labels in Euclidean configuration coordinates. -/
def cellRelabel (σ : Equiv.Perm ι) : (ι → Fin 3 → ℝ) →L[ℝ] (ι → Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (σ i)

omit [Fintype ι] in
@[simp] theorem cellRelabel_apply (σ : Equiv.Perm ι) (x : ι → Fin 3 → ℝ) (i : ι) :
    cellRelabel σ x i = x (σ i) := rfl

theorem measurePreserving_cellRelabel (σ : Equiv.Perm ι) :
    MeasurePreserving (cellRelabel σ) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : ι ↦ Fin 3 → ℝ) σ.symm
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Fin 3 → ℝ) σ.symm :
      (ι → Fin 3 → ℝ) → (ι → Fin 3 → ℝ)) = cellRelabel σ := by
    funext x i
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm,
      cellRelabel_apply]
  rwa [heq] at h

theorem contDiff_assignedCellWave {α : Type*} [Fintype α] {τ : ι → α}
    {F : (ι → Fin 3 → ℝ) → ℝ} (hF : ContDiff ℝ smoothOrder F) (v : CellAssignment τ) :
    ContDiff ℝ smoothOrder (assignedCellWave F v) :=
  hF.comp (cellRelabel v.representative.symm).contDiff

theorem contDiff_symmetrizeCellWave {α : Type*} [Fintype α] (τ : ι → α)
    {F : (ι → Fin 3 → ℝ) → ℝ} (hF : ContDiff ℝ smoothOrder F) :
    ContDiff ℝ smoothOrder (symmetrizeCellWave τ F) :=
  contDiff_const.mul (ContDiff.sum fun v _ ↦ contDiff_assignedCellWave hF v)

end Relabel

end
end BoseEinstein
