import BoseEinstein.OpenArmFreezeRecordedSection

/-! Reindexing physical piece and vertex labels preserves the freeze tests. -/

namespace BoseEinstein.OpenArmFreezeContext

open Set
open scoped Classical

open private frozenCollection from BoseEinstein.OpenArmIterativeFreezeTests

noncomputable section

variable {I A X P V P' V' : Type*} (C : OpenArmFreezeContext I A X P V)
    (ep : P ≃ P') (ev : V ≃ V')

/-- Reindex the cut addresses, leaving the marks, trial arms, and caps fixed. -/
def reindex : OpenArmFreezeContext I A X P' V' where
  armIrregular := C.armIrregular
  armUnconfined := C.armUnconfined
  endpointFar := C.endpointFar
  originalAnchors := C.originalAnchors.map ev.toEmbedding
  anchorNeighbor a v := C.anchorNeighbor a (ev.symm v)
  anchorTooClose a v := C.anchorTooClose a (ev.symm v)
  anchorCap := C.anchorCap
  markClose := C.markClose
  markClose_symm := C.markClose_symm
  exteriorPieces := C.exteriorPieces.map ep.toEmbedding
  exteriorVertices := C.exteriorVertices.map ev.toEmbedding
  armPieces i s q := (C.armPieces i s q).map ep.toEmbedding
  armVertices i s q := (C.armVertices i s q).map ev.toEmbedding
  visits a p := C.visits a (ep.symm p)
  pieceIrregular p := C.pieceIrregular (ep.symm p)
  frozenVertexTooClose i s q v := C.frozenVertexTooClose i s q (ev.symm v)
  visitorCap := C.visitorCap

private theorem reindex_filter {U W : Type*} (e : U ≃ W) (s : Finset U) (p : U → Prop) :
    ((s.map e.toEmbedding).filter (p ∘ e.symm)) = (s.filter p).map e.toEmbedding := by
  ext w
  obtain ⟨u, rfl⟩ := e.surjective w
  have hMem (s : Finset U) : e u ∈ s.map e.toEmbedding ↔ u ∈ s := Finset.mem_map' e.toEmbedding
  simp only [Finset.mem_filter, hMem, Function.comp_apply, Equiv.symm_apply_apply]

private theorem reindex_exists_mem {U W : Type*} (e : U ≃ W) (s : Finset U) (p : U → Prop) :
    (∃ w ∈ s.map e.toEmbedding, p (e.symm w)) ↔ ∃ u ∈ s, p u := by
  constructor
  · rintro ⟨w, hw, hp⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨u, hu, (e.symm_apply_apply u) ▸ hp⟩
  · rintro ⟨u, hu, hp⟩
    exact ⟨e u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, (e.symm_apply_apply u).symm ▸ hp⟩

theorem reindex_initialArmBad (q : A × X) :
    (C.reindex ep ev).initialArmBad q ↔ C.initialArmBad q := by
  unfold initialArmBad reindex
  have hCount := congrArg Finset.card (reindex_filter ev C.originalAnchors (C.anchorNeighbor q.1))
  rw [Finset.card_map] at hCount
  exact or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr (Iff.of_eq (congrArg (C.anchorCap < ·) hCount))
      (reindex_exists_mem ev C.originalAnchors (C.anchorTooClose q.1)))))

theorem reindex_laterArmBad (S : Finset P) (T : Finset V) (i : I) (s : Fin 2) (q : A × X) :
    (C.reindex ep ev).laterArmBad (S.map ep.toEmbedding) (T.map ev.toEmbedding) i s q ↔
      C.laterArmBad S T i s q := by
  unfold laterArmBad reindex
  have hCount := congrArg Finset.card (reindex_filter ep S (C.visits q.1))
  rw [Finset.card_map] at hCount
  exact or_congr (Iff.of_eq (congrArg (C.visitorCap < ·) hCount))
    (or_congr (reindex_exists_mem ep S (fun p ↦ C.visits q.1 p ∧ C.pieceIrregular p))
      (reindex_exists_mem ev T (C.frozenVertexTooClose i s q)))

private theorem reindex_frozenCollection {U W : Type*} [DecidableEq U] [DecidableEq W] (e : U ≃ W) (S : Finset U)
    (P : I → Fin 2 → A × X → Finset U) (d : I → OpenArmFreezeRecord A X) (F : Finset I) :
    frozenCollection (S.map e.toEmbedding) (fun i s q ↦ (P i s q).map e.toEmbedding) d F =
      (frozenCollection S P d F).map e.toEmbedding := by
  ext w
  obtain ⟨u, rfl⟩ := e.surjective w
  have hMem (s : Finset U) : e u ∈ s.map e.toEmbedding ↔ u ∈ s := Finset.mem_map' e.toEmbedding
  simp only [frozenCollection, hMem, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]

variable [DecidableEq I] [DecidableEq P] [DecidableEq V] [DecidableEq P'] [DecidableEq V']

omit [DecidableEq I] in
theorem reindex_ArmPass (F : Finset I) (d : I → OpenArmFreezeRecord A X)
    (i : I) (s : Fin 2) (q : A × X) :
    (C.reindex ep ev).ArmPass F d i s q ↔ C.ArmPass F d i s q := by
  unfold ArmPass
  change ¬ (C.reindex ep ev).initialArmBad q ∧ ¬ (C.reindex ep ev).laterArmBad
    (frozenCollection (C.exteriorPieces.map ep.toEmbedding) (fun i s q ↦ (C.armPieces i s q).map ep.toEmbedding) d F)
    (frozenCollection (C.exteriorVertices.map ev.toEmbedding) (fun i s q ↦ (C.armVertices i s q).map ev.toEmbedding) d F)
    i s q ↔ _
  rw [reindex_frozenCollection, reindex_frozenCollection]
  exact and_congr (not_congr (C.reindex_initialArmBad ep ev q))
    (not_congr (C.reindex_laterArmBad ep ev _ _ i s q))

theorem reindex_frozenAt (F : Finset I) (d : I → OpenArmFreezeRecord A X) (n : ℕ) :
    (C.reindex ep ev).rules.frozenAt F d n = C.rules.frozenAt F d n := by
  induction n with
  | zero =>
    ext i
    change i ∈ (C.reindex ep ev).rules.initial F d ↔ i ∈ C.rules.initial F d
    erw [OpenArmFreezeRules.mem_initial, OpenArmFreezeRules.mem_initial]
    exact and_congr_right (fun _ ↦ or_congr (exists_congr fun j ↦ C.reindex_initialArmBad ep ev (d i j)) Iff.rfl)
  | succ n ih =>
    ext i
    change i ∈ (C.reindex ep ev).rules.step F d ((C.reindex ep ev).rules.frozenAt F d n) ↔
      i ∈ C.rules.step F d (C.rules.frozenAt F d n)
    erw [ih, OpenArmFreezeRules.mem_step, OpenArmFreezeRules.mem_step]
    apply or_congr Iff.rfl
    apply and_congr_right
    intro _
    apply exists_congr
    intro j
    let G := C.rules.frozenAt F d n
    change (C.reindex ep ev).laterArmBad
      (frozenCollection (C.exteriorPieces.map ep.toEmbedding) (fun i s q ↦ (C.armPieces i s q).map ep.toEmbedding) d G)
      (frozenCollection (C.exteriorVertices.map ev.toEmbedding) (fun i s q ↦ (C.armVertices i s q).map ev.toEmbedding) d G)
      i j (d i j) ↔ _
    rw [reindex_frozenCollection, reindex_frozenCollection]
    exact C.reindex_laterArmBad ep ev _ _ i j (d i j)

theorem reindex_recordedSections (S F : Finset I) (ends : I → Fin 2 → X) (fill : A)
    (z : FrozenArm F → A) :
    (z ∈ (C.reindex ep ev).recordedSectionValid S F ends fill ↔ z ∈ C.recordedSectionValid S F ends fill) ∧
      ∀ j, (C.reindex ep ev).recordedSectionArmAllowed S F ends fill z j =
        C.recordedSectionArmAllowed S F ends fill z j := by
  constructor
  · unfold recordedSectionValid
    exact and_congr (Iff.of_eq (congrArg (· = F) (C.reindex_frozenAt ep ev F _ F.card))) Iff.rfl
  · intro j
    ext q
    unfold recordedSectionArmAllowed
    exact imp_congr Iff.rfl (C.reindex_ArmPass ep ev F _ _ _ _)

end
end BoseEinstein.OpenArmFreezeContext
