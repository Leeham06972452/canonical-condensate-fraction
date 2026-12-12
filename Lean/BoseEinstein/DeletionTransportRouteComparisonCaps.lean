import BoseEinstein.DeletionTransportRetainedCaps

/-! # Terminal anchor counts for the two route deletions -/

namespace BoseEinstein.DeletionTransportSurvivorGeometry

open Set

noncomputable section

variable {I A X P V : Type*} [DecidableEq I] [DecidableEq P] [DecidableEq V]
  {C : OpenArmFreezeContext I A X P V} {S : Finset I} {d : I → OpenArmFreezeRecord A X}
  {L : SideLength} {r : ℝ} (G : DeletionTransportSurvivorGeometry C S d L r)

/-- The terminal anchor cap bounds every injectively indexed collection of surviving
anchors within radius at most `50 * r` of a terminal survivor. -/
theorem card_anchorFilter_le_of_survivors {J : Type*} [Fintype J] (labels : J ↪ I)
    (hLabels : ∀ j, labels j ∈ C.terminalSurvivors S d) {i : I}
    (hi : i ∈ C.terminalSurvivors S d) {R : ℝ} (hRadius : R ≤ 50 * r) :
    ((Finset.univ : Finset J).filter
      fun j ↦ torusDistance L (G.anchor i) (G.anchor (labels j)) ≤ R).card ≤ C.anchorCap := by
  classical
  let includeSurvivor : {j // j ∈ C.terminalSurvivors S d} ↪ I :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let neighbors := deletionTorusAnchorNeighbors L (G.anchor ∘ includeSurvivor) (50 * r) ⟨i, hi⟩
  refine (Finset.card_le_card_of_injOn (fun j ↦ ⟨labels j, hLabels j⟩) (t := neighbors) ?_ ?_).trans
    (G.card_deletionTorusAnchorNeighbors_le includeSurvivor (fun j ↦ j.property) ⟨i, hi⟩)
  · intro j hj
    exact (mem_deletionTorusAnchorNeighbors ..).mpr ((Finset.mem_filter.mp hj).2.trans hRadius)
  · intro j _ k _ hEq
    exact labels.injective (congrArg Subtype.val hEq)

/-- Disjoint exterior and route labels give both endpoint counts for the
route comparison, with the anchor cap from terminal freezing. -/
theorem card_routeComparisonAnchors_le {K : Type*} [Fintype K] {m : ℕ}
    (exterior : K ↪ I) (mark : Fin (m + 1) ↪ I)
    (hDisjoint : Disjoint (Set.range exterior) (Set.range mark))
    (hExt : ∀ k, exterior k ∈ C.terminalSurvivors S d)
    (hMark : ∀ i, mark i ∈ C.terminalSurvivors S d) (hr : 0 ≤ r) :
    (((Finset.univ : Finset (K ⊕ Fin m)).filter fun j ↦ torusDistance L
      (G.anchor (mark 0)) (Sum.elim (G.anchor ∘ exterior) (fun i ↦ G.anchor (mark i.succ)) j)
        ≤ 13 * r).card ≤ C.anchorCap) ∧
    (((Finset.univ : Finset (K ⊕ Fin m)).filter fun j ↦ torusDistance L
      (G.anchor (mark (Fin.last m)))
      (Sum.elim (G.anchor ∘ exterior) (fun i ↦ G.anchor (mark i.castSucc)) j)
        ≤ 13 * r).card ≤ C.anchorCap) := by
  have hCount (slots : Fin m ↪ Fin (m + 1)) (candidate : Fin (m + 1)) :
      ((Finset.univ : Finset (K ⊕ Fin m)).filter fun j ↦ torusDistance L
        (G.anchor (mark candidate))
        (Sum.elim (G.anchor ∘ exterior) (fun i ↦ G.anchor (mark (slots i))) j)
          ≤ 13 * r).card ≤ C.anchorCap := by
    let labels : (K ⊕ Fin m) ↪ I := ⟨Sum.elim exterior (mark ∘ slots),
      exterior.injective.sumElim (mark.injective.comp slots.injective) fun k j eq ↦
        (Set.disjoint_left.mp hDisjoint ⟨k, rfl⟩) ⟨slots j, eq.symm⟩⟩
    have hLabels : ∀ j, labels j ∈ C.terminalSurvivors S d :=
      Sum.rec hExt (fun j ↦ hMark (slots j))
    have hAnchor : ∀ j, G.anchor (labels j) =
        Sum.elim (G.anchor ∘ exterior) (fun i ↦ G.anchor (mark (slots i))) j := by
      rintro (k | i) <;> rfl
    simpa only [hAnchor] using G.card_anchorFilter_le_of_survivors labels hLabels
      (hMark candidate) (show 13 * r ≤ 50 * r by linarith only [hr])
  exact ⟨hCount (Fin.succEmb m) 0, hCount Fin.castSuccEmb (Fin.last m)⟩

end
end BoseEinstein.DeletionTransportSurvivorGeometry
