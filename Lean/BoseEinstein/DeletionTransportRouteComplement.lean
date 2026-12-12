import BoseEinstein.DeletionTransportCanonicalRemainderReadout
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # The common physical remainder indices for the two route changes -/

namespace BoseEinstein

noncomputable section

variable {A : Type*} {m : ℕ}

private def deletionRouteRotate (mark : Fin (m + 1) ↪ A) : Equiv.Perm A := by
  classical
  let e := Equiv.ofInjective mark mark.injective
  exact Equiv.Perm.ofSubtype (e.symm.trans ((finRotate (m + 1)).symm.trans e))

private theorem deletionRouteRotate_apply (mark : Fin (m + 1) ↪ A) (i : Fin (m + 1)) :
    deletionRouteRotate mark (mark i) = mark ((finRotate (m + 1)).symm i) := by
  classical
  let e := Equiv.ofInjective mark mark.injective
  have h : (e i : A) = mark i := rfl
  rw [← h]
  unfold deletionRouteRotate
  rw [Equiv.Perm.ofSubtype_apply_coe]
  change (e ((finRotate (m + 1)).symm (e.symm (e i))) : A) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem deletionRouteRotate_outside (mark : Fin (m + 1) ↪ A) (a : A)
    (ha : a ∉ Set.range mark) : deletionRouteRotate mark a = a := by
  classical
  unfold deletionRouteRotate
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ ha

private theorem deletionRouteRotate_start (mark : Fin (m + 1) ↪ A) :
    deletionRouteRotate mark (mark 0) = mark (Fin.last m) := by
  rw [deletionRouteRotate_apply, ← finRotate_last (n := m), Equiv.symm_apply_apply]

/-- A common edge coordinate after Change 1 belongs to the successor mark.
After Change 2 the same coordinate belongs to its predecessor. Labels
outside the route are fixed, and the two deleted ends are omitted. -/
def deletionRouteComplementEquiv (mark : Fin (m + 1) ↪ A) :
    {a : A // a ≠ mark 0} ≃ {a : A // a ≠ mark (Fin.last m)} :=
  Equiv.subtypeEquiv (deletionRouteRotate mark) (fun a ↦ by
    simp only [← deletionRouteRotate_start mark, ne_eq, Equiv.apply_eq_iff_eq])

theorem deletionRouteComplementEquiv_succ (mark : Fin (m + 1) ↪ A) (i : Fin m) :
    (deletionRouteComplementEquiv mark ⟨mark i.succ, fun h ↦ i.succ_ne_zero (mark.injective h)⟩).val =
      mark i.castSucc := by
  change deletionRouteRotate mark (mark i.succ) = mark i.castSucc
  rw [deletionRouteRotate_apply]
  apply congrArg mark
  apply (finRotate (m + 1)).symm_apply_eq.mpr
  apply Fin.ext
  have hi : i.castSucc ≠ Fin.last m := i.castSucc_ne_last
  rw [coe_finRotate_of_ne_last hi]
  rfl

theorem deletionRouteComplementEquiv_exterior (mark : Fin (m + 1) ↪ A) (a : A)
    (ha : a ∉ Set.range mark) :
    (deletionRouteComplementEquiv mark ⟨a, fun h ↦ ha ⟨0, h.symm⟩⟩).val = a :=
  deletionRouteRotate_outside mark a ha

/-- An array indexed by labels outside the deleted endpoint is determined
by its exterior labels and its coordinates on the surviving route edges. -/
theorem deletionRouteComplementEquiv_readout_eq {X : Type*} (mark : Fin (m + 1) ↪ A)
    (u : {a : A // a ≠ mark 0} → X) (v : {a : A // a ≠ mark (Fin.last m)} → X)
    (hExt : ∀ a (ha : a ∉ Set.range mark),
      u ⟨a, fun h ↦ ha ⟨0, h.symm⟩⟩ = v ⟨a, fun h ↦ ha ⟨Fin.last m, h.symm⟩⟩)
    (hEdge : ∀ i : Fin m, u ⟨mark i.succ, fun h ↦ i.succ_ne_zero (mark.injective h)⟩ =
      v ⟨mark i.castSucc, fun h ↦ i.castSucc_ne_last (mark.injective h)⟩) :
    ∀ a, v (deletionRouteComplementEquiv mark a) = u a := by
  rintro ⟨a, ha⟩
  by_cases hin : a ∈ Set.range mark
  · obtain ⟨i, rfl⟩ := hin
    induction i using Fin.cases with
    | zero => exact (ha rfl).elim
    | succ i =>
      rw [show deletionRouteComplementEquiv mark ⟨mark i.succ, ha⟩ =
          ⟨mark i.castSucc, fun h ↦ i.castSucc_ne_last (mark.injective h)⟩ from
        Subtype.ext (deletionRouteComplementEquiv_succ mark i)]
      exact (hEdge i).symm
  · rw [show deletionRouteComplementEquiv mark ⟨a, ha⟩ =
        ⟨a, fun h ↦ hin ⟨Fin.last m, h.symm⟩⟩ from
      Subtype.ext (deletionRouteComplementEquiv_exterior mark a hin)]
    exact (hExt a hin).symm

/-- If the transported positions agree on the exterior and on every route
edge, drawing the surviving names uniformly gives the same canonical tagged
remainder for the two endpoint deletions. -/
theorem sum_canonicalSubperiodReadoutDeletedPair_routeComplement
    (b : Box) (t : SubperiodRemainderTag b)
    (mark : Fin (m + 1) ↪
      CanonicalAvailableAnchors (subperiodSplitRecordedMarkSet b t.frozen t.selection) t.leftAssignment)
    (z : SubperiodFrozenMarkExterior b t.frozen)
    (f : CanonicalSubperiodRecordedLiveMark b t.frozen t.selection → Torus b.side)
    (u : {a // a ≠ mark 0} → Torus b.side)
    (v : {a // a ≠ mark (Fin.last m)} → Torus b.side)
    (hExt : ∀ a (ha : a ∉ Set.range mark),
      u ⟨a, fun h ↦ ha ⟨0, h.symm⟩⟩ = v ⟨a, fun h ↦ ha ⟨Fin.last m, h.symm⟩⟩)
    (hEdge : ∀ i : Fin m, u ⟨mark i.succ, fun h ↦ i.succ_ne_zero (mark.injective h)⟩ =
      v ⟨mark i.castSucc, fun h ↦ i.castSucc_ne_last (mark.injective h)⟩)
    (test : SubperiodRemainder b → ℝ) :
    (∑ n : {i : CanonicalFreeMarks (subperiodSplitRecordedMarkSet b t.frozen t.selection) //
        i ≠ canonicalSubperiodFreeRoot b t} ≃ {a // a ≠ mark 0},
      test (canonicalSubperiodReadoutDeletedPair b t (mark 0) n (z, f, u))) =
      ∑ n : {i : CanonicalFreeMarks (subperiodSplitRecordedMarkSet b t.frozen t.selection) //
          i ≠ canonicalSubperiodFreeRoot b t} ≃
          {a // a ≠ mark (Fin.last m)},
        test (canonicalSubperiodReadoutDeletedPair b t (mark (Fin.last m)) n (z, f, v)) :=
  sum_canonicalSubperiodReadoutDeletedPair_reindex b t (mark 0) (mark (Fin.last m))
    (deletionRouteComplementEquiv mark) z f u v
    (deletionRouteComplementEquiv_readout_eq mark u v hExt hEdge) test

end
end BoseEinstein
