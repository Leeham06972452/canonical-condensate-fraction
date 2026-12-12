import BoseEinstein.ModeAssignment
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Multiplicity of a spatial occupation wave

Orbit-stabilizer computes the normalization that converts the
symmetrized labelled Fourier sum into the product of oscillator
factorials in coherent coordinates.
-/

namespace BoseEinstein

open Equiv MulAction
open scoped BigOperators

noncomputable section

/-- In a number sector, the size of a labelled momentum orbit times
the factorials of its mode counts is the particle factorial. -/
theorem assignmentFiber_card_mul_occupation_factorials {n : ℕ} (a : Occupation n) :
    Fintype.card (AssignmentFiber a) * (∏ k ∈ a.counts.support, (a.counts k).factorial) =
      n.factorial := by
  classical
  let K : AssignmentFiber a := Classical.choice inferInstance
  let k := K.val
  let G := DomMulAct (Equiv.Perm (Fin n))
  have hOrbit (l : ModeAssignment n) : l ∈ orbit G k ↔ assignmentOccupation l = a := by
    rw [mem_orbit_iff, ← K.property, eq_comm (a := assignmentOccupation l),
      assignmentOccupation_eq_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨DomMulAct.mk.symm g, hg.symm⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨DomMulAct.mk σ, rfl⟩
  let O : orbit G k ≃ AssignmentFiber a := Equiv.subtypeEquiv (Equiv.refl _) hOrbit
  let S : stabilizer G k ≃ {g : Equiv.Perm (Fin n) // k ∘ g = k} :=
    Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ ↦ DomMulAct.mem_stabilizer_iff)
  let E : AssignmentFiber a × {g : Equiv.Perm (Fin n) // k ∘ g = k} ≃ Equiv.Perm (Fin n) :=
    ((O.symm.prodCongr S.symm).trans (orbitProdStabilizerEquivGroup G k)).trans DomMulAct.mk.symm
  have hCard := Fintype.card_congr E
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, DomMulAct.stabilizer_card'] at hCard
  have hSupport : Finset.univ.image k = a.counts.support := by
    ext m
    constructor
    · intro hm
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
      exact mem_support_of_assignmentFiber K j
    · intro hm
      have h : a.counts m ≠ 0 := Finsupp.mem_support_iff.mp hm
      rw [← K.property, assignmentOccupation_count] at h
      have hN : Nonempty {i : Fin n // k i = m} := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
      obtain ⟨i⟩ := hN
      exact Finset.mem_image.mpr ⟨i.val, Finset.mem_univ _, i.property⟩
  rw [hSupport] at hCard
  refine (congrArg (Fintype.card (AssignmentFiber a) * ·) ?_).trans hCard
  apply Finset.prod_congr rfl
  intro m _
  rw [← assignmentOccupation_count, K.property]

end
end BoseEinstein
