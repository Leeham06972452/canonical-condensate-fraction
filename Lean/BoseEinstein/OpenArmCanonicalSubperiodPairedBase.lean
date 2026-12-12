import BoseEinstein.OpenArmCanonicalSubperiodPositionRelink
import BoseEinstein.OpenArmCanonicalAnchorPairing

/-! # The physical closed endpoint base at fixed anchor pairing -/

namespace BoseEinstein

open OpenArmFreezeContext

noncomputable section

section Pairing

variable (b : Box) (D : Finset (Fin b.particles)) (τ σ : Equiv.Perm (Fin b.particles))
local notation "I" => Fin b.particles
variable (a a' : CanonicalAssignmentFibre D τ) (c c' : CanonicalAssignmentFibre D σ)

local notation "P" => canonicalFreeAssignmentPairNames D τ σ

/-- Two pairs of canonical assignments with the same recorded anchors
and physical pairing differ by one simultaneous relabeling of the marks. -/
theorem exists_canonicalFreeAssignment_relink_at_fixed_pairing
    (hPair : (P (a, c)).1 = (P (a', c')).1) :
    ∃ ρ : Equiv.Perm I, (∀ i ∈ D, ρ i = i) ∧
      ∀ j, subperiodRelinkArm a.val c.val a'.val c'.val j = (ρ j.1, j.2) := by
  let ρ := a.val.symm.trans a'.val
  have h0 (i : I) : a'.val.symm (ρ i) = a.val.symm i := a'.val.symm_apply_apply _
  have hFix (i : I) (hi : i ∈ D) : ρ i = i := by
    apply a'.val.symm.injective
    exact (h0 i).trans ((a.property i hi).trans (a'.property i hi).symm)
  have h1 (i : I) : c'.val.symm (ρ i) = c.val.symm i := by
    by_cases hi : i ∈ D
    · rw [hFix i hi, c'.property i hi, c.property i hi]
    · have hi' : ρ i ∉ D := fun h ↦ hi (ρ.injective (hFix (ρ i) h) ▸ h)
      let j : CanonicalFreeMarks D := ⟨i, hi⟩
      let j' : CanonicalFreeMarks D := ⟨ρ i, hi'⟩
      have hIn : (P (a', c')).2 j' = (P (a, c)).2 j := by
        apply Subtype.ext
        rw [canonicalFreeAssignmentPairNames_incoming, canonicalFreeAssignmentPairNames_incoming]
        exact h0 i
      rw [← canonicalFreeAssignmentPairNames_outgoing D τ σ a' c' j',
        ← canonicalFreeAssignmentPairNames_outgoing D τ σ a c j]
      change (((P (a', c')).1) ((P (a', c')).2 j')).val =
        (((P (a, c)).1) ((P (a, c)).2 j)).val
      rw [hIn, hPair]
  refine ⟨ρ, hFix, ?_⟩
  rintro ⟨i, d⟩
  fin_cases d
  · rfl
  · apply Prod.ext
    · exact c'.val.symm.injective ((c'.val.symm_apply_apply _).trans (h1 i).symm)
    · rfl

end Pairing

end
end BoseEinstein
