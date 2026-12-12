import BoseEinstein.OpenArmCanonicalFrozenMarkPrior

/-! # Dependence of subperiod freezing on the recorded and free endpoints -/

namespace BoseEinstein

open OpenArmFreezeContext MeasureTheory Set
open scoped Classical

noncomputable section

namespace OpenArmSampledFreezeLayout

variable {Ω I B P V : Type*} [MeasurableSpace Ω] {L : SideLength}
  (H : OpenArmSampledFreezeLayout Ω I B P V L)

theorem initialArmBad_congr_visible {ω ω' : Ω} (q : OpenArmPhysicalArm B × Torus L)
    (hVertex : ∀ v ∈ H.layout.originalAnchors, H.vertex ω v = H.vertex ω' v) :
    (H.context ω).initialArmBad q ↔ (H.context ω').initialArmBad q := by
  have hN (v : V) (hv : v ∈ H.layout.originalAnchors) :
      (H.context ω).anchorNeighbor q.1 v ↔ (H.context ω').anchorNeighbor q.1 v := by
    simp only [context, OpenArmPhysicalFreezeLayout.context, hVertex v hv]
  have hC (v : V) (hv : v ∈ H.layout.originalAnchors) :
      (H.context ω).anchorTooClose q.1 v ↔ (H.context ω').anchorTooClose q.1 v := by
    simp only [context, OpenArmPhysicalFreezeLayout.context, hVertex v hv]
  have hCount : H.layout.originalAnchors.filter ((H.context ω).anchorNeighbor q.1) =
      H.layout.originalAnchors.filter ((H.context ω').anchorNeighbor q.1) := by
    ext v
    simp only [Finset.mem_filter]
    exact and_congr_right (hN v)
  have hClose : (∃ v ∈ H.layout.originalAnchors, (H.context ω).anchorTooClose q.1 v) ↔
      ∃ v ∈ H.layout.originalAnchors, (H.context ω').anchorTooClose q.1 v :=
    exists_congr fun v ↦ and_congr_right (hC v)
  unfold OpenArmFreezeContext.initialArmBad
  change _ ∨ _ ∨ _ ∨ H.layout.anchorCap < (H.layout.originalAnchors.filter
    ((H.context ω).anchorNeighbor q.1)).card ∨ (∃ v ∈ H.layout.originalAnchors,
      (H.context ω).anchorTooClose q.1 v) ↔ _
  rw [hCount, hClose]
  rfl

theorem laterArmBad_congr_visible {ω ω' : Ω} (pieces : Finset P) (vertices : Finset V)
    (i : I) (s : Fin 2) (q : OpenArmPhysicalArm B × Torus L)
    (hPath : ∀ p ∈ pieces, H.path ω p = H.path ω' p)
    (hVertex : ∀ v ∈ vertices, H.vertex ω v = H.vertex ω' v) :
    (H.context ω).laterArmBad pieces vertices i s q ↔
      (H.context ω').laterArmBad pieces vertices i s q := by
  have hVisit (p : P) (hp : p ∈ pieces) :
      (H.context ω).visits q.1 p ↔ (H.context ω').visits q.1 p := by
    simp only [context, OpenArmPhysicalFreezeLayout.context, hPath p hp]
  have hReg (p : P) (hp : p ∈ pieces) :
      (H.context ω).pieceIrregular p ↔ (H.context ω').pieceIrregular p := by
    simp only [context, OpenArmPhysicalFreezeLayout.context, hPath p hp]
  have hClose (v : V) (hv : v ∈ vertices) :
      (H.context ω).frozenVertexTooClose i s q v ↔ (H.context ω').frozenVertexTooClose i s q v := by
    simp only [context, OpenArmPhysicalFreezeLayout.context, hVertex v hv]
  have hCount : pieces.filter ((H.context ω).visits q.1) = pieces.filter ((H.context ω').visits q.1) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right (hVisit p)
  unfold OpenArmFreezeContext.laterArmBad
  rw [hCount]
  exact or_congr Iff.rfl (or_congr
    (exists_congr fun p ↦ and_congr_right fun hp ↦ and_congr (hVisit p hp) (hReg p hp))
    (exists_congr fun v ↦ and_congr_right (hClose v)))

end OpenArmSampledFreezeLayout

namespace OpenArmSubperiodFreezeData

variable {Ω I J : Type*} [MeasurableSpace Ω] [DecidableEq I] [DecidableEq J] [Fintype J]
  [MeasurableSpace J] {L : SideLength} (D : OpenArmSubperiodFreezeData Ω I J L)

private abbrev Arm (J : Type*) := OpenArmPhysicalArm (J × Fin 2)

private def visibleVertices (R : Finset I) (d : OpenArmPhysicalFreezeRecord I (J × Fin 2) L) :
    Finset (OpenArmSubperiodVertex I J) :=
  D.layout.exteriorVertices ∪ R.biUnion
    (fun i ↦ Finset.univ.biUnion (fun s ↦ D.layout.armVertices i s (d i s).1.1))

omit [MeasurableSpace J] in
private theorem visibleVertices_congr (R : Finset I) {d d' : OpenArmPhysicalFreezeRecord I (J × Fin 2) L}
    (h : ∀ i ∈ R, d i = d' i) :
    D.visibleVertices R d = D.visibleVertices R d' := by
  ext v
  simp only [visibleVertices, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  apply or_congr Iff.rfl
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [h i hi]

omit [MeasurableSpace J] in
private theorem mark_mem_of_mem_visibleVertices (R : Finset I)
    (d : OpenArmPhysicalFreezeRecord I (J × Fin 2) L) (p : I × Fin 2)
    (hp : Sum.inr p ∈ D.visibleVertices R d) : p.1 ∈ R := by
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hp
    cases ha
  · obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hp
    have he : p = (i, D.markVertexSide i s) := by
      simpa [layout] using hs
    exact he.symm ▸ hi

private theorem initial_congr {ω ω' : Ω} (hAnchor : ∀ a, D.anchorPosition ω a = D.anchorPosition ω' a)
    (d d' : OpenArmPhysicalFreezeRecord I (J × Fin 2) L) (q : Arm J × Torus L) :
    (D.sampledLayout.context (ω, d)).initialArmBad q ↔
      (D.sampledLayout.context (ω', d')).initialArmBad q := by
  apply D.sampledLayout.initialArmBad_congr_visible q
  intro v hv
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv
  exact hAnchor a

private theorem later_congr {ω ω' : Ω} (R : Finset I)
    (hAnchor : ∀ a, D.anchorPosition ω a = D.anchorPosition ω' a)
    (hMarks : ∀ i ∈ R, ∀ s, D.markPosition ω i s = D.markPosition ω' i s)
    {d d' : OpenArmPhysicalFreezeRecord I (J × Fin 2) L} (hRecord : ∀ i ∈ R, d i = d' i)
    (i : I) (s : Fin 2) (q : Arm J × Torus L) :
    (D.sampledLayout.context (ω, d)).laterArmBad (openArmFrozenPieceIds D.layout R d)
        (D.visibleVertices R d) i s q ↔
      (D.sampledLayout.context (ω', d')).laterArmBad (openArmFrozenPieceIds D.layout R d')
        (D.visibleVertices R d') i s q := by
  have hPieces : openArmFrozenPieceIds D.layout R d = openArmFrozenPieceIds D.layout R d' := by
    ext p
    rw [D.mem_frozenPieceIds_iff R d, D.mem_frozenPieceIds_iff R d']
  rw [← hPieces, ← D.visibleVertices_congr R hRecord]
  apply D.sampledLayout.laterArmBad_congr_visible _ _ i s q
  · intro p hp
    have hi := (D.mem_frozenPieceIds_iff R d p).mp hp
    have h := hRecord p.1 hi
    simp only [sampledLayout, h]
  · rintro (a | p) hp
    · exact hAnchor a
    · exact hMarks p.1 (D.mark_mem_of_mem_visibleVertices R d p hp) p.2

/-- For a surviving arm, the allowed path test can see its own endpoint
and the frozen exterior. Changing any other unfrozen endpoint leaves it fixed. -/
theorem allowedArms_congr_other_marks
    (baseline : OpenArmPhysicalFreezeRecord I (J × Fin 2) L)
    (S F : Finset I) (fill : Arm J) {ω ω' : Ω}
    (hAnchor : ∀ a, D.anchorPosition ω a = D.anchorPosition ω' a)
    (hMarks : ∀ i ∈ F, ∀ s, D.markPosition ω i s = D.markPosition ω' i s)
    (d : FrozenArm F → Arm J) (j : RemainingArm F)
    (hPin : D.markPosition ω j.val.1 j.val.2 = D.markPosition ω' j.val.1 j.val.2) :
    (D.dynamicGeometry baseline).allowedArms S F D.markPosition fill (ω, d) j =
      (D.dynamicGeometry baseline).allowedArms S F D.markPosition fill (ω', d) j := by
  let d₀ := splitArmRecord F (D.markPosition ω) d (fun _ ↦ fill)
  let d₁ := splitArmRecord F (D.markPosition ω') d (fun _ ↦ fill)
  have hRec (i : I) (hi : i ∈ F) : d₀ i = d₁ i := by
    funext s
    simp only [d₀, d₁, splitArmRecord, dite_eq_left hi, hMarks i hi s]
  ext a
  let q := (a, D.markPosition ω j.val.1 j.val.2)
  change (j.val.1 ∈ S → (D.sampledLayout.context (ω, d₀)).ArmPass F d₀ j.val.1 j.val.2 q) ↔
    (j.val.1 ∈ S → (D.sampledLayout.context (ω', d₁)).ArmPass F d₁ j.val.1 j.val.2
      (a, D.markPosition ω' j.val.1 j.val.2))
  rw [← hPin]
  apply imp_congr_right
  intro _
  exact and_congr (not_congr (D.initial_congr hAnchor d₀ d₁ q))
    (not_congr (D.later_congr F hAnchor hMarks hRec j.val.1 j.val.2 q))

/-- Replaying the terminal history on just the frozen list depends only
on the recorded anchors, endpoints and paths. -/
theorem frozenHistory_on_recorded_congr
    (baseline : OpenArmPhysicalFreezeRecord I (J × Fin 2) L)
    (F : Finset I) (fill : Arm J) {ω ω' : Ω}
    (hAnchor : ∀ a, D.anchorPosition ω a = D.anchorPosition ω' a)
    (hMarks : ∀ i ∈ F, ∀ s, D.markPosition ω i s = D.markPosition ω' i s)
    (d : FrozenArm F → Arm J) (n : ℕ) :
    let G := D.dynamicGeometry baseline
    let d₀ := splitArmRecord F (D.markPosition ω) d (fun _ ↦ fill)
    let d₁ := splitArmRecord F (D.markPosition ω') d (fun _ ↦ fill)
    (G.rules ω).frozenAt F d₀ n = (G.rules ω').frozenAt F d₁ n := by
  intro G d₀ d₁
  have hFull (i : I) (hi : i ∈ F) : d₀ i = d₁ i := by
    funext s
    simp only [d₀, d₁, splitArmRecord, dite_eq_left hi, hMarks i hi s]
  induction n with
  | zero =>
    ext i
    change i ∈ (G.rules ω).initial F d₀ ↔ i ∈ (G.rules ω').initial F d₁
    rw [OpenArmFreezeRules.mem_initial, OpenArmFreezeRules.mem_initial]
    apply and_congr_right
    intro hi
    apply or_congr
    · change (∃ s, (D.sampledLayout.context (ω, baseline)).initialArmBad (d₀ i s)) ↔
        (∃ s, (D.sampledLayout.context (ω', baseline)).initialArmBad (d₁ i s))
      rw [hFull i hi]
      exact exists_congr fun _ ↦ D.initial_congr hAnchor baseline baseline _
    · apply exists_congr
      intro j
      apply and_congr_right
      intro hj
      rw [hFull i hi, hFull j hj]
      rfl
  | succ n ih =>
    let R := (G.rules ω).frozenAt F d₀ n
    have hRF : R ⊆ F := (G.rules ω).frozenAt_subset F d₀ n
    have hRs : (G.rules ω').frozenAt F d₁ n = R := ih.symm
    ext i
    change i ∈ (G.rules ω).step F d₀ R ↔
      i ∈ (G.rules ω').step F d₁ ((G.rules ω').frozenAt F d₁ n)
    rw [hRs, OpenArmFreezeRules.mem_step, OpenArmFreezeRules.mem_step]
    apply or_congr Iff.rfl
    apply and_congr_right
    intro hi
    change (∃ s, (D.sampledLayout.context (ω, d₀)).laterArmBad
      (openArmFrozenPieceIds D.layout R d₀) (D.visibleVertices R d₀) i s (d₀ i s)) ↔
      (∃ s, (D.sampledLayout.context (ω', d₁)).laterArmBad
        (openArmFrozenPieceIds D.layout R d₁) (D.visibleVertices R d₁) i s (d₁ i s))
    rw [hFull i hi]
    exact exists_congr fun s ↦ D.later_congr R hAnchor (fun j hj ↦ hMarks j (hRF hj))
      (fun j hj ↦ hFull j (hRF hj)) i s _

end OpenArmSubperiodFreezeData

/-- On the canonical closed branch, the terminal record validity test
is the reconstructed frozen history and exact phase-zero exclusions.
Only initially eligible marks occur in these pairwise tests. -/
theorem canonicalSubperiod_validRecords_iff_history_and_separation
    (b : Box) (armTime radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
    (S F : Finset (Fin b.particles)) (fill : CanonicalSubperiodLift b)
    (z : SubperiodOuterRecord b × (FrozenArm F → CanonicalSubperiodLift b)) :
    let D := canonicalSubperiodFreezeData b armTime radius regularity clearance anchorCap visitorCap
    let G := D.dynamicGeometry baseline
    let d := splitArmRecord F (D.markPosition z.1) z.2 (fun _ ↦ fill)
    z ∈ G.validRecords S F D.markPosition fill ↔
      (G.rules z.1).final F d = F ∧
        ∀ i ∈ S \ F, ∀ j ∈ S, j ≠ i → clearance < torusDistance b.side (z.1.1.2 i) (z.1.1.2 j) := by
  intro D G d
  change ((G.context z.1 d).rules.final F d = F ∧
    (G.context z.1 d).EndsSeparated S F d (D.markPosition z.1)) ↔ _
  rw [← G.final_eq_context z.1 F d]
  apply and_congr_right
  intro _
  have hEnd (i : Fin b.particles) (s : Fin 2) : (d i s).2 = z.1.1.2 i := rfl
  have hSep (i j : Fin b.particles) (s t : Fin 2) :
      ¬ (G.context z.1 d).markClose (D.markPosition z.1 i s)
        (if j ∈ F then (d j t).2 else D.markPosition z.1 j t) ↔
        clearance < torusDistance b.side (z.1.1.2 i) (z.1.1.2 j) := by
    change ¬ torusDistance b.side (z.1.1.2 i)
      (if j ∈ F then (d j t).2 else z.1.1.2 j) ≤ clearance ↔ _
    rw [hEnd, ite_self, not_le]
  simp only [OpenArmFreezeContext.EndsSeparated, hSep, Finset.mem_sdiff, forall_const, and_imp]

end
end BoseEinstein
