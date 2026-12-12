import BoseEinstein.OpenArmCanonicalFreeAssignments
import BoseEinstein.OpenArmReconstructionPairing

/-! # Pairings and names in the actual canonical free assignment sum -/

namespace BoseEinstein

open scoped ENNReal

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The names whose anchor assignments were left free. -/
abbrev CanonicalFreeMarks (D : Finset I) := {i : I // i ∉ D}

/-- The physical anchor labels still available in one half of the cut. -/
abbrev CanonicalAvailableAnchors (D : Finset I) (τ : Equiv.Perm I) := {a : I // τ a ∉ D}

/-- The representative matches free names with available physical anchors. -/
def canonicalRepresentativeFreeAnchors (D : Finset I) (τ : Equiv.Perm I) :
    CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ :=
  τ.symm.subtypeEquiv fun i ↦ by rw [Equiv.apply_symm_apply]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem canonicalRepresentativeFreeAnchors_val (D : Finset I) (τ : Equiv.Perm I)
    (i : CanonicalFreeMarks D) :
    (canonicalRepresentativeFreeAnchors D τ i).val = τ.symm i.val := rfl

/-- Each permissible canonical assignment is a bijection from free
names to available physical anchors. -/
def canonicalFreeAssignmentAnchorNames (D : Finset I) (τ : Equiv.Perm I) :
    CanonicalAssignmentFibre D τ ≃ (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ) :=
  ((canonicalFreeAssignmentEquiv D τ).symm.trans (Equiv.symmEquiv ..)).trans
    (Equiv.equivCongr (Equiv.refl _) (canonicalRepresentativeFreeAnchors D τ))

theorem canonicalFreeAssignmentAnchorNames_val (D : Finset I) (τ : Equiv.Perm I)
    (ξ : CanonicalAssignmentFibre D τ) (i : CanonicalFreeMarks D) :
    (canonicalFreeAssignmentAnchorNames D τ ξ i).val = ξ.val.symm i.val := by
  let A := canonicalFreeAssignmentEquiv D τ
  let ρ := A.symm ξ
  have hρ : relinkCanonicalAssignment D τ ρ = ξ := A.apply_symm_apply ξ
  change τ.symm (ρ.symm i).val = ξ.val.symm i.val
  exact ((relinkCanonicalAssignment_symm_apply_free D τ ρ i).symm).trans
    (congrArg (fun ξ : CanonicalAssignmentFibre D τ ↦ ξ.val.symm i.val) hρ)

/-- The two canonical permutations in a recorded fibre are exactly a
physical pairing and a separate free-name bijection. -/
def canonicalFreeAssignmentPairNames (D : Finset I) (τ σ : Equiv.Perm I) :
    (CanonicalAssignmentFibre D τ × CanonicalAssignmentFibre D σ) ≃
      ((CanonicalAvailableAnchors D τ ≃ CanonicalAvailableAnchors D σ) ×
        (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ)) :=
  ((canonicalFreeAssignmentAnchorNames D τ).prodCongr (canonicalFreeAssignmentAnchorNames D σ)).trans
    openArmExposePairing

theorem canonicalFreeAssignmentPairNames_outgoing (D : Finset I) (τ σ : Equiv.Perm I)
    (a : CanonicalAssignmentFibre D τ) (c : CanonicalAssignmentFibre D σ) (i : CanonicalFreeMarks D) :
    (((canonicalFreeAssignmentPairNames D τ σ (a, c)).1)
      ((canonicalFreeAssignmentPairNames D τ σ (a, c)).2 i)).val = c.val.symm i.val := by
  change ((canonicalFreeAssignmentAnchorNames D σ c)
    ((canonicalFreeAssignmentAnchorNames D τ a).symm (canonicalFreeAssignmentAnchorNames D τ a i))).val =
    c.val.symm i.val
  rw [Equiv.symm_apply_apply, canonicalFreeAssignmentAnchorNames_val]

theorem canonicalFreeAssignmentPairNames_incoming (D : Finset I) (τ σ : Equiv.Perm I)
    (a : CanonicalAssignmentFibre D τ) (c : CanonicalAssignmentFibre D σ) (i : CanonicalFreeMarks D) :
    ((canonicalFreeAssignmentPairNames D τ σ (a, c)).2 i).val = a.val.symm i.val :=
  canonicalFreeAssignmentAnchorNames_val D τ a i

/-- Exposing the physical pairing decomposes the canonical counting
weight into the pairing count and the same free-name count. -/
theorem sum_canonicalFreeAssignmentPairNames (D : Finset I) (τ σ : Equiv.Perm I)
    (f : (CanonicalAvailableAnchors D τ ≃ CanonicalAvailableAnchors D σ) →
      (CanonicalFreeMarks D ≃ CanonicalAvailableAnchors D τ) → ℝ≥0∞) :
    (∑ a : CanonicalAssignmentFibre D τ, ∑ c : CanonicalAssignmentFibre D σ,
      let p := canonicalFreeAssignmentPairNames D τ σ (a, c)
      f p.1 p.2) = ∑ p, ∑ n, f p n := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (canonicalFreeAssignmentPairNames D τ σ).sum_comp (fun p ↦ f p.1 p.2)

end
end BoseEinstein
