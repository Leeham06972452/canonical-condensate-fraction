import BoseEinstein.OpenArmSplitAssignmentLaw
import Mathlib.GroupTheory.Perm.Finite

/-! # Free assignments within canonical permutation fibres -/

namespace BoseEinstein

open scoped ENNReal

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The canonical assignments with specified anchors at the recorded marks.
The assignment maps an anchor to its mark. The inverse recovers the anchor. -/
def CanonicalAssignmentFibre (D : Finset I) (τ : Equiv.Perm I) :=
  {σ : Equiv.Perm I // ∀ i ∈ D, σ.symm i = τ.symm i}

instance (D : Finset I) (τ : Equiv.Perm I) : Fintype (CanonicalAssignmentFibre D τ) := by
  classical
  unfold CanonicalAssignmentFibre
  infer_instance

/-- Extend a permutation of the free names by the identity at each recorded
name and use it to relink the canonical assignment. -/
def relinkCanonicalAssignment (D : Finset I) (τ : Equiv.Perm I)
    (ρ : Equiv.Perm {i : I // i ∉ D}) : CanonicalAssignmentFibre D τ :=
  ⟨τ.trans (Equiv.Perm.ofSubtype ρ), by
    intro i hi
    change τ.symm (((Equiv.Perm.ofSubtype ρ : Equiv.Perm I)⁻¹) i) = τ.symm i
    rw [← map_inv]
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem ρ⁻¹ (not_not_intro hi)]⟩

/-- Every canonical assignment preserving the recorded anchors is obtained
by a unique relinking of the free names. -/
def canonicalFreeAssignmentEquiv (D : Finset I) (τ : Equiv.Perm I) :
    Equiv.Perm {i : I // i ∉ D} ≃ CanonicalAssignmentFibre D τ := by
  classical
  apply Equiv.ofBijective (relinkCanonicalAssignment D τ)
  constructor
  · intro ρ ρ' h
    have h' : (Equiv.Perm.ofSubtype ρ : Equiv.Perm I) = Equiv.Perm.ofSubtype ρ' := by
      ext i
      have hAt := congrArg (fun σ : CanonicalAssignmentFibre D τ ↦ σ.val (τ.symm i)) h
      simpa [relinkCanonicalAssignment] using hAt
    ext i
    have hAt := congrArg (fun e : Equiv.Perm I ↦ e i.val) h'
    change (Equiv.Perm.ofSubtype ρ) i.val = (Equiv.Perm.ofSubtype ρ') i.val at hAt
    rw [Equiv.Perm.ofSubtype_apply_of_mem ρ i.property, Equiv.Perm.ofSubtype_apply_of_mem ρ' i.property] at hAt
    exact hAt
  · intro σ
    let p := τ.symm.trans σ.val
    have hFix (i : I) (hi : i ∈ D) : p i = i := by
      change σ.val (τ.symm i) = i
      rw [← σ.property i hi, Equiv.apply_symm_apply]
    have hRange : p ∈ (Equiv.Perm.ofSubtype : Equiv.Perm {i : I // i ∉ D} →* Equiv.Perm I).range := by
      rw [Equiv.Perm.mem_range_ofSubtype_iff]
      intro i hi hiD
      exact (Equiv.Perm.mem_support.mp hi) (hFix i hiD)
    obtain ⟨ρ, hρ⟩ := hRange
    refine ⟨ρ, Subtype.ext ?_⟩
    ext i
    change (Equiv.Perm.ofSubtype ρ) (τ i) = σ.val i
    rw [hρ]
    simp [p]

omit [Fintype I] in
/-- Relinking changes the existing anchor only by the permutation of free
names, and the formula retains the original label of each such anchor. -/
theorem relinkCanonicalAssignment_symm_apply_free (D : Finset I) (τ : Equiv.Perm I)
    (ρ : Equiv.Perm {i : I // i ∉ D}) (i : {j : I // j ∉ D}) :
    (relinkCanonicalAssignment D τ ρ).val.symm i.val = τ.symm (ρ.symm i).val := by
  change τ.symm (((Equiv.Perm.ofSubtype ρ : Equiv.Perm I)⁻¹) i.val) = _
  rw [← map_inv]
  exact congrArg τ.symm (Equiv.Perm.ofSubtype_apply_of_mem ρ⁻¹ i.property)

/-- The two sides of a cut can be relinked independently after both
recorded assignments have been fixed. This reindexes the actual canonical
permutation sum with unit counting multiplicity on each side. -/
theorem sum_canonicalAssignmentFibres (D : Finset I) (τ σ : Equiv.Perm I)
    (f : CanonicalAssignmentFibre D τ → CanonicalAssignmentFibre D σ → ℝ≥0∞) :
    (∑ a, ∑ b, f a b) =
      ∑ a : Equiv.Perm {i : I // i ∉ D}, ∑ b : Equiv.Perm {i : I // i ∉ D},
        f (relinkCanonicalAssignment D τ a) (relinkCanonicalAssignment D σ b) := by
  rw [← (canonicalFreeAssignmentEquiv D τ).sum_comp]
  exact Finset.sum_congr rfl (fun a _ ↦
    ((canonicalFreeAssignmentEquiv D σ).sum_comp (f (relinkCanonicalAssignment D τ a))).symm)

/-- A recorded coefficient times a product of the two free-assignment
weights sums to the product of the free canonical sums. -/
theorem sum_canonicalAssignmentFibres_mul (D : Finset I) (τ σ : Equiv.Perm I)
    (w : ℝ≥0∞) (f g : Equiv.Perm {i : I // i ∉ D} → ℝ≥0∞) :
    (∑ a : CanonicalAssignmentFibre D τ, ∑ b : CanonicalAssignmentFibre D σ,
      w * f ((canonicalFreeAssignmentEquiv D τ).symm a) * g ((canonicalFreeAssignmentEquiv D σ).symm b)) =
      w * (∑ a, f a) * (∑ b, g b) := by
  rw [sum_canonicalAssignmentFibres]
  have h (ξ : Equiv.Perm I) (a : Equiv.Perm {i : I // i ∉ D}) :
      (canonicalFreeAssignmentEquiv D ξ).symm (relinkCanonicalAssignment D ξ a) = a :=
    (canonicalFreeAssignmentEquiv D ξ).symm_apply_apply a
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul]

/-- The recorded anchor maps which occur in the canonical permutation sum. -/
def CanonicalRecordedAnchors (D : Finset I) :=
  Set.range (fun τ : Equiv.Perm I ↦ fun i : D ↦ τ.symm i.val)

instance (D : Finset I) : Fintype (CanonicalRecordedAnchors D) := by
  classical
  unfold CanonicalRecordedAnchors
  infer_instance

/-- A representative used to enumerate a fibre. Every permutation in the
fibre is enumerated once, regardless of this choice. -/
def canonicalRecordedAnchorRepresentative (D : Finset I) (k : CanonicalRecordedAnchors D) :
    Equiv.Perm I :=
  k.property.choose

omit [Fintype I] [DecidableEq I] in
theorem canonicalRecordedAnchorRepresentative_apply (D : Finset I)
    (k : CanonicalRecordedAnchors D) (i : D) :
    (canonicalRecordedAnchorRepresentative D k).symm i.val = k.val i :=
  congrFun k.property.choose_spec i

/-- Decompose the original permutation into its recorded anchors and an
independent free relinking. -/
def canonicalAssignmentRecordedFreeEquiv (D : Finset I) :
    (CanonicalRecordedAnchors D × Equiv.Perm {i : I // i ∉ D}) ≃ Equiv.Perm I := by
  let key (σ : Equiv.Perm I) : CanonicalRecordedAnchors D := ⟨_, ⟨σ, rfl⟩⟩
  have h (k : CanonicalRecordedAnchors D) (σ : Equiv.Perm I) :
      key σ = k ↔ ∀ i ∈ D, σ.symm i = (canonicalRecordedAnchorRepresentative D k).symm i := by
    constructor
    · intro he i hi
      have hAt := congrArg (fun a : CanonicalRecordedAnchors D ↦ a.val ⟨i, hi⟩) he
      exact hAt.trans (canonicalRecordedAnchorRepresentative_apply D k ⟨i, hi⟩).symm
    · intro hAt
      apply Subtype.ext
      funext i
      exact (hAt i.val i.property).trans (canonicalRecordedAnchorRepresentative_apply D k i)
  exact ((Equiv.sigmaEquivProd _ _).symm.trans
    (Equiv.sigmaCongrRight fun k ↦ (canonicalFreeAssignmentEquiv D (canonicalRecordedAnchorRepresentative D k)).trans
      (Equiv.subtypeEquivRight (h k)).symm)).trans (Equiv.sigmaFiberEquiv key)

theorem canonicalAssignmentRecordedFreeEquiv_apply (D : Finset I)
    (k : CanonicalRecordedAnchors D) (ρ : Equiv.Perm {i : I // i ∉ D}) :
    canonicalAssignmentRecordedFreeEquiv D (k, ρ) =
      (relinkCanonicalAssignment D (canonicalRecordedAnchorRepresentative D k) ρ).val := rfl

/-- In the full canonical sum the two recorded anchor keys and the two
free relinkings are summed with their original multiplicities. -/
theorem sum_canonicalAssignments_by_recorded_free (D : Finset I)
    (f : Equiv.Perm I → Equiv.Perm I → ℝ≥0∞) :
    let A (k : CanonicalRecordedAnchors D) (ρ : Equiv.Perm {i : I // i ∉ D}) :=
      (relinkCanonicalAssignment D (canonicalRecordedAnchorRepresentative D k) ρ).val
    (∑ τ, ∑ σ, f τ σ) =
      ∑ k : CanonicalRecordedAnchors D, ∑ l : CanonicalRecordedAnchors D,
        ∑ a : Equiv.Perm {i : I // i ∉ D}, ∑ b : Equiv.Perm {i : I // i ∉ D},
          f (A k a) (A l b) := by
  let E := canonicalAssignmentRecordedFreeEquiv D
  intro A
  calc
    _ = ∑ p : CanonicalRecordedAnchors D × Equiv.Perm {i : I // i ∉ D},
        ∑ q : CanonicalRecordedAnchors D × Equiv.Perm {i : I // i ∉ D}, f (E p) (E q) := by
      rw [← E.sum_comp]
      exact Finset.sum_congr rfl (fun p _ ↦ (E.sum_comp (f (E p))).symm)
    _ = _ := by
      simp only [Fintype.sum_prod_type, E, canonicalAssignmentRecordedFreeEquiv_apply]
      exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)

end
end BoseEinstein
