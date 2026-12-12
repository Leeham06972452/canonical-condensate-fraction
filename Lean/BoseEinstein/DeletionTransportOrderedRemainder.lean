import BoseEinstein.DeletionTransportOrderedRouteSection
import BoseEinstein.DeletionTransportRouteComplement
import BoseEinstein.DeletionTransportRouteDeletionCoordinates

/-! # Reconstructing the common remainder in physical label coordinates -/

namespace BoseEinstein

noncomputable section

variable {A B X : Type*} [DecidableEq A] [MeasurableSpace X] {m : ℕ}

theorem deletionOrderedRouteSplit_mark (mark : Fin (m + 1) ↪ A) (v : A → X) (i : Fin (m + 1)) :
    (deletionOrderedRouteSplit mark X v).2 i = v (mark i) := by
  have h := deletionOrderedRouteSplit_symm_mark mark
    (deletionOrderedRouteSplit mark X v).1 (deletionOrderedRouteSplit mark X v).2 i
  simpa only [Prod.eta, MeasurableEquiv.symm_apply_apply] using h.symm

theorem deletionOrderedRouteSplit_exterior (mark : Fin (m + 1) ↪ A) (v : A → X)
    (a : {a // a ∉ deletionOrderedRouteSupport mark}) :
    (deletionOrderedRouteSplit mark X v).1 a = v a := by
  have h := deletionOrderedRouteSplit_symm_exterior mark
    (deletionOrderedRouteSplit mark X v).1 (deletionOrderedRouteSplit mark X v).2 a
  simpa only [Prod.eta, MeasurableEquiv.symm_apply_apply] using h.symm

local notation "Outside[" mark "]" => ({a // a ∉ deletionOrderedRouteSupport mark} → X)

/-- Restore physical labels after the first endpoint is deleted. The
inserted endpoint coordinate is discarded by the final restriction. -/
def deletionOrderedFirstRemainder (mark : Fin (m + 1) ↪ A) (x₀ : X)
    (p : Outside[mark] × (Fin m → X)) : {a // a ≠ mark 0} → X :=
  deletionRetainedRemainder (mark 0)
    ((deletionOrderedRouteSplit mark X).symm (p.1, Fin.cons x₀ p.2))

/-- Restore physical labels after the last endpoint is deleted. -/
def deletionOrderedLastRemainder (mark : Fin (m + 1) ↪ A) (x₀ : X)
    (p : Outside[mark] × (Fin m → X)) : {a // a ≠ mark (Fin.last m)} → X :=
  deletionRetainedRemainder (mark (Fin.last m))
    ((deletionOrderedRouteSplit mark X).symm (p.1, Fin.snoc p.2 x₀))

theorem measurable_deletionOrderedFirstRemainder (mark : Fin (m + 1) ↪ A) (x₀ : X) :
    Measurable (deletionOrderedFirstRemainder mark x₀) :=
  (measurable_deletionRetainedRemainder _).comp
    ((deletionOrderedRouteSplit mark X).symm.measurable.comp
      (measurable_fst.prodMk ((measurable_deletionRouteCons m).comp
        (measurable_snd.prodMk measurable_const))))

theorem measurable_deletionOrderedLastRemainder (mark : Fin (m + 1) ↪ A) (x₀ : X) :
    Measurable (deletionOrderedLastRemainder mark x₀) :=
  (measurable_deletionRetainedRemainder _).comp
    ((deletionOrderedRouteSplit mark X).symm.measurable.comp
      (measurable_fst.prodMk ((measurable_deletionRouteSnoc m).comp
        (measurable_snd.prodMk measurable_const))))

theorem deletionOrderedFirstRemainder_edge (mark : Fin (m + 1) ↪ A) (x₀ : X)
    (p : Outside[mark] × (Fin m → X)) (i : Fin m) :
    deletionOrderedFirstRemainder mark x₀ p ⟨mark i.succ, fun h ↦ i.succ_ne_zero (mark.injective h)⟩ =
      p.2 i := by
  change (deletionOrderedRouteSplit mark X).symm (p.1, Fin.cons x₀ p.2) (mark i.succ) = p.2 i
  rw [deletionOrderedRouteSplit_symm_mark, Fin.cons_succ]

theorem deletionOrderedLastRemainder_edge (mark : Fin (m + 1) ↪ A) (x₀ : X)
    (p : Outside[mark] × (Fin m → X)) (i : Fin m) :
    deletionOrderedLastRemainder mark x₀ p
      ⟨mark i.castSucc, fun h ↦ i.castSucc_ne_last (mark.injective h)⟩ = p.2 i := by
  change (deletionOrderedRouteSplit mark X).symm (p.1, Fin.snoc p.2 x₀) (mark i.castSucc) = p.2 i
  rw [deletionOrderedRouteSplit_symm_mark, Fin.snoc_castSucc]

theorem deletionOrderedFirstRemainder_outside (mark : Fin (m + 1) ↪ A) (x₀ : X)
    (p : Outside[mark] × (Fin m → X)) (a : A) (ha : a ∉ deletionOrderedRouteSupport mark) :
    deletionOrderedFirstRemainder mark x₀ p
        ⟨a, fun h ↦ ha (Finset.mem_map.mpr ⟨0, Finset.mem_univ _, h.symm⟩)⟩ =
      p.1 ⟨a, ha⟩ :=
  deletionOrderedRouteSplit_symm_exterior mark _ _ ⟨a, ha⟩

theorem deletionOrderedLastRemainder_outside (mark : Fin (m + 1) ↪ A) (x₀ : X)
    (p : Outside[mark] × (Fin m → X)) (a : A) (ha : a ∉ deletionOrderedRouteSupport mark) :
    deletionOrderedLastRemainder mark x₀ p
        ⟨a, fun h ↦ ha (Finset.mem_map.mpr ⟨Fin.last m, Finset.mem_univ _, h.symm⟩)⟩ =
      p.1 ⟨a, ha⟩ :=
  deletionOrderedRouteSplit_symm_exterior mark _ _ ⟨a, ha⟩

/-- The common ordered readout gives exactly the original retained array
with its first endpoint removed. -/
theorem deletionOrderedFirstRemainder_eq_delete (mark : Fin (m + 1) ↪ A) (x₀ : X) (v : A → X) :
    deletionOrderedFirstRemainder mark x₀
      (Prod.map id Fin.tail (deletionOrderedRouteSplit mark X v)) = deletionRetainedRemainder (mark 0) v := by
  classical
  funext a
  have ha := a.property
  by_cases hin : a.val ∈ deletionOrderedRouteSupport mark
  · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hin
    have hai : a.val = mark i := hi.symm
    have hne : i ≠ 0 := fun h ↦ ha (hai.trans (congrArg mark h))
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hne
    have hName : a = ⟨mark i.succ, fun h ↦ i.succ_ne_zero (mark.injective h)⟩ := Subtype.ext hai
    rw [hName, deletionOrderedFirstRemainder_edge]
    exact deletionOrderedRouteSplit_mark mark v i.succ
  · rw [show a = ⟨a.val, fun h ↦ hin (Finset.mem_map.mpr ⟨0, Finset.mem_univ _, h.symm⟩)⟩ from rfl,
      deletionOrderedFirstRemainder_outside mark x₀ _ a.val hin]
    exact deletionOrderedRouteSplit_exterior mark v ⟨a, hin⟩

/-- The common ordered readout gives exactly the original retained array
with its last endpoint removed. -/
theorem deletionOrderedLastRemainder_eq_delete (mark : Fin (m + 1) ↪ A) (x₀ : X) (v : A → X) :
    deletionOrderedLastRemainder mark x₀
      (Prod.map id Fin.init (deletionOrderedRouteSplit mark X v)) =
      deletionRetainedRemainder (mark (Fin.last m)) v := by
  classical
  funext a
  have ha := a.property
  by_cases hin : a.val ∈ deletionOrderedRouteSupport mark
  · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hin
    have hai : a.val = mark i := hi.symm
    have hne : i ≠ Fin.last m := fun h ↦ ha (hai.trans (congrArg mark h))
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    have hName : a = ⟨mark i.castSucc, fun h ↦ i.castSucc_ne_last (mark.injective h)⟩ := Subtype.ext hai
    rw [hName, deletionOrderedLastRemainder_edge]
    exact deletionOrderedRouteSplit_mark mark v i.castSucc
  · rw [show a =
        ⟨a.val, fun h ↦ hin (Finset.mem_map.mpr ⟨Fin.last m, Finset.mem_univ _, h.symm⟩)⟩ from rfl,
      deletionOrderedLastRemainder_outside mark x₀ _ a.val hin]
    exact deletionOrderedRouteSplit_exterior mark v ⟨a, hin⟩

/-- Reinsert the already fixed labels outside the retained label type. -/
def deletionAmbientRemainder (k : A ↪ B) (a₀ : A)
    (held : {b // b ∉ Set.range k} → X) (v : {a // a ≠ a₀} → X)
    (b : {b // b ≠ k a₀}) : X := by
  classical
  exact if hb : b.val ∈ Set.range k then
    v ⟨(Equiv.ofInjective k k.injective).symm ⟨b, hb⟩, fun h ↦
      b.property ((Equiv.apply_ofInjective_symm k.injective ⟨b, hb⟩).symm.trans (congrArg k h))⟩
    else held ⟨b, hb⟩

omit [DecidableEq A] [MeasurableSpace X] in
theorem deletionAmbientRemainder_apply_emb (k : A ↪ B) (a₀ : A)
    (held : {b // b ∉ Set.range k} → X) (v : {a // a ≠ a₀} → X)
    (a : {a // a ≠ a₀}) :
    deletionAmbientRemainder k a₀ held v ⟨k a, fun h ↦ a.property (k.injective h)⟩ = v a := by
  classical
  unfold deletionAmbientRemainder
  rw [dite_eq_left (Set.mem_range_self (f := k) a)]
  apply congrArg v
  apply Subtype.ext
  exact (Equiv.ofInjective k k.injective).symm_apply_apply a

omit [DecidableEq A] [MeasurableSpace X] in
theorem deletionAmbientRemainder_apply_held (k : A ↪ B) (a₀ : A)
    (held : {b // b ∉ Set.range k} → X) (v : {a // a ≠ a₀} → X)
    (b : {b // b ≠ k a₀}) (hb : b.val ∉ Set.range k) :
    deletionAmbientRemainder k a₀ held v b = held ⟨b, hb⟩ := by
  unfold deletionAmbientRemainder
  rw [dite_eq_right hb]

omit [DecidableEq A] in
theorem measurable_deletionAmbientRemainder (k : A ↪ B) (a₀ : A)
    (held : {b // b ∉ Set.range k} → X) :
    Measurable (deletionAmbientRemainder k a₀ held) := by
  classical
  apply Measurable.of_eval
  intro b
  by_cases hb : b.val ∈ Set.range k
  · obtain ⟨a, ha⟩ := hb
    have hne : a ≠ a₀ := fun h ↦ b.property (ha.symm.trans (congrArg k h))
    have h : b = ⟨k a, fun h ↦ hne (k.injective h)⟩ := Subtype.ext ha.symm
    have hAt : (fun v ↦ deletionAmbientRemainder k a₀ held v b) = fun v ↦ v ⟨a, hne⟩ :=
      funext fun v ↦ (congrArg (deletionAmbientRemainder k a₀ held v) h).trans
        (deletionAmbientRemainder_apply_emb k a₀ held v ⟨a, hne⟩)
    rw [hAt]
    exact measurable_pi_apply (⟨a, hne⟩ : {a // a ≠ a₀})
  · have hAt : (fun v ↦ deletionAmbientRemainder k a₀ held v b) = fun _ ↦ held ⟨b, hb⟩ :=
      funext fun v ↦ deletionAmbientRemainder_apply_held k a₀ held v b hb
    rw [hAt]
    exact measurable_const

/-- Reconstructing the two full complements from the same exterior and
edge coordinates gives matching physical positions under the route shift. -/
theorem deletionAmbientOrderedRemainders_match (mark : Fin (m + 1) ↪ A) (k : A ↪ B)
    (held : {b // b ∉ Set.range k} → X) (x₀ : X) (p : Outside[mark] × (Fin m → X)) :
    let fullMark := mark.trans k
    ∀ a, deletionAmbientRemainder k (mark (Fin.last m)) held
        (deletionOrderedLastRemainder mark x₀ p) (deletionRouteComplementEquiv fullMark a) =
      deletionAmbientRemainder k (mark 0) held (deletionOrderedFirstRemainder mark x₀ p) a := by
  classical
  intro fullMark
  apply deletionRouteComplementEquiv_readout_eq fullMark
  · intro b hb
    by_cases hk : b ∈ Set.range k
    · obtain ⟨a, rfl⟩ := hk
      have ha : a ∉ deletionOrderedRouteSupport mark := by
        intro hin
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hin
        exact hb ⟨i, congrArg k hi⟩
      have h₁ : a ≠ mark 0 := fun h ↦ ha (Finset.mem_map.mpr ⟨0, Finset.mem_univ _, h.symm⟩)
      have h₂ : a ≠ mark (Fin.last m) :=
        fun h ↦ ha (Finset.mem_map.mpr ⟨Fin.last m, Finset.mem_univ _, h.symm⟩)
      calc
        _ = deletionOrderedFirstRemainder mark x₀ p ⟨a, h₁⟩ :=
          deletionAmbientRemainder_apply_emb k (mark 0) held _ ⟨a, h₁⟩
        _ = p.1 ⟨a, ha⟩ := deletionOrderedFirstRemainder_outside mark x₀ p a ha
        _ = deletionOrderedLastRemainder mark x₀ p ⟨a, h₂⟩ :=
          (deletionOrderedLastRemainder_outside mark x₀ p a ha).symm
        _ = _ := (deletionAmbientRemainder_apply_emb k (mark (Fin.last m)) held _ ⟨a, h₂⟩).symm
    · have h₁ : b ≠ k (mark 0) := fun h ↦ hk ⟨mark 0, h.symm⟩
      have h₂ : b ≠ k (mark (Fin.last m)) := fun h ↦ hk ⟨mark (Fin.last m), h.symm⟩
      exact (deletionAmbientRemainder_apply_held k (mark 0) held _ ⟨b, h₁⟩ hk).trans
        (deletionAmbientRemainder_apply_held k (mark (Fin.last m)) held _ ⟨b, h₂⟩ hk).symm
  · intro i
    have h₁ : mark i.succ ≠ mark 0 := fun h ↦ i.succ_ne_zero (mark.injective h)
    have h₂ : mark i.castSucc ≠ mark (Fin.last m) := fun h ↦ i.castSucc_ne_last (mark.injective h)
    calc
      _ = deletionOrderedFirstRemainder mark x₀ p ⟨mark i.succ, h₁⟩ :=
        deletionAmbientRemainder_apply_emb k (mark 0) held _ ⟨mark i.succ, h₁⟩
      _ = p.2 i := deletionOrderedFirstRemainder_edge mark x₀ p i
      _ = deletionOrderedLastRemainder mark x₀ p ⟨mark i.castSucc, h₂⟩ :=
        (deletionOrderedLastRemainder_edge mark x₀ p i).symm
      _ = _ := (deletionAmbientRemainder_apply_emb k (mark (Fin.last m)) held _ ⟨mark i.castSucc, h₂⟩).symm

end
end BoseEinstein
