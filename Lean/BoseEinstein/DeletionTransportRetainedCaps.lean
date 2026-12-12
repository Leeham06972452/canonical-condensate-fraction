import BoseEinstein.DeletionTransportTorusGraph
import BoseEinstein.OpenArmIterativeFreezeTests

/-!
# Terminal freezing caps for the torus deletion law

Retained pairs and exposed surviving marks are both indexed by their incoming
arms. Frozen phase-zero vertices are covered by the pieces of the terminal
freezing record, with at most two endpoints supplied by each piece.
-/

namespace BoseEinstein

open Set

noncomputable section

namespace OpenArmFreezeContext

variable {I A X P V : Type*} [DecidableEq I] [DecidableEq P] [DecidableEq V]
  (C : OpenArmFreezeContext I A X P V) (S : Finset I) (d : I → OpenArmFreezeRecord A X)

/-- The marks still eligible after all freezing rounds. -/
def terminalSurvivors : Finset I := S \ C.rules.final S d

/-- The pieces already exterior and all pieces revealed by freezing a mark. -/
def terminalPieces : Finset P :=
  C.exteriorPieces ∪ (C.rules.final S d).biUnion
    (fun i ↦ Finset.univ.biUnion (fun s ↦ C.armPieces i s (d i s)))

theorem armPass_of_mem_terminalSurvivors {i : I} (hi : i ∈ C.terminalSurvivors S d)
    (side : Fin 2) : C.ArmPass (C.rules.final S d) d i side (d i side) := by
  obtain ⟨hiS, hiF⟩ := Finset.mem_sdiff.mp hi
  have h := C.rules.survivorsPass_final S d i hiS hiF
  exact ⟨fun hBad ↦ h.1 ⟨side, hBad⟩, fun hBad ↦ h.2.2 ⟨side, hBad⟩⟩

theorem originalAnchorCap_of_mem_terminalSurvivors {i : I} (hi : i ∈ C.terminalSurvivors S d)
    (side : Fin 2) :
    haveI := Classical.decPred (C.anchorNeighbor (d i side).1)
    (C.originalAnchors.filter (C.anchorNeighbor (d i side).1)).card ≤ C.anchorCap := by
  classical
  exact le_of_not_gt fun h ↦ (C.armPass_of_mem_terminalSurvivors S d hi side).1
    (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem terminalVisitorCap_of_mem_terminalSurvivors {i : I} (hi : i ∈ C.terminalSurvivors S d)
    (side : Fin 2) :
    haveI := Classical.decPred (C.visits (d i side).1)
    ((C.terminalPieces S d).filter (C.visits (d i side).1)).card ≤ C.visitorCap := by
  classical
  exact le_of_not_gt fun h ↦ (C.armPass_of_mem_terminalSurvivors S d hi side).2 (Or.inl h)

end OpenArmFreezeContext

variable {I A X P V : Type*} [DecidableEq I] [DecidableEq P] [DecidableEq V]
  {C : OpenArmFreezeContext I A X P V} {S : Finset I} {d : I → OpenArmFreezeRecord A X}
  {L : SideLength} {r : ℝ}

/-- On the incoming side the survivor labels refer to distinct original anchor
vertices. The Rule 2 comparison includes those incoming anchors in the same
phase as the candidate. -/
structure DeletionTransportSurvivorGeometry (C : OpenArmFreezeContext I A X P V)
    (S : Finset I) (d : I → OpenArmFreezeRecord A X) (L : SideLength) (r : ℝ) where
  incoming : Fin 2
  anchorVertex : A → V
  vertexPosition : V → Torus L
  endpointPosition : X → Torus L
  anchor_mem : ∀ i ∈ C.terminalSurvivors S d, anchorVertex (d i incoming).1 ∈ C.originalAnchors
  anchor_inj : InjOn (fun i ↦ anchorVertex (d i incoming).1) (C.terminalSurvivors S d : Set I)
  neighbor_of_close : ∀ i ∈ C.terminalSurvivors S d, ∀ j ∈ C.terminalSurvivors S d,
    torusDistance L (vertexPosition (anchorVertex (d i incoming).1))
      (vertexPosition (anchorVertex (d j incoming).1)) ≤ 50 * r →
        C.anchorNeighbor (d i incoming).1 (anchorVertex (d j incoming).1)
  endpointFar_of_lt : ∀ i ∈ C.terminalSurvivors S d,
    6 * r < torusDistance L (vertexPosition (anchorVertex (d i incoming).1))
      (endpointPosition (d i incoming).2) → C.endpointFar (d i incoming).1 (d i incoming).2

namespace DeletionTransportSurvivorGeometry

variable (G : DeletionTransportSurvivorGeometry C S d L r)

/-- The incoming anchor position of the pair. -/
def anchor (i : I) : Torus L := G.vertexPosition (G.anchorVertex (d i G.incoming).1)

/-- The recorded phase-zero position of the pair. -/
def mark (i : I) : Torus L := G.endpointPosition (d i G.incoming).2

theorem distance_mark_le {i : I} (hi : i ∈ C.terminalSurvivors S d) :
    torusDistance L (G.anchor i) (G.mark i) ≤ 6 * r :=
  le_of_not_gt fun h ↦ (C.armPass_of_mem_terminalSurvivors S d hi G.incoming).1
    (Or.inr (Or.inr (Or.inl (G.endpointFar_of_lt i hi h))))

private theorem card_le_anchorCap {J : Type*} (labels : J ↪ I) (B : Finset J) {i : I}
    (hi : i ∈ C.terminalSurvivors S d)
    (hB : ∀ j ∈ B, labels j ∈ C.terminalSurvivors S d ∧
      torusDistance L (G.anchor i) (G.anchor (labels j)) ≤ 50 * r) :
    B.card ≤ C.anchorCap := by
  classical
  refine (Finset.card_le_card_of_injOn
    (fun j ↦ G.anchorVertex (d (labels j) G.incoming).1) (t :=
      C.originalAnchors.filter (C.anchorNeighbor (d i G.incoming).1)) ?_ ?_).trans
    (C.originalAnchorCap_of_mem_terminalSurvivors S d hi G.incoming)
  · intro j hj
    obtain ⟨hjS, hjDist⟩ := hB j hj
    exact Finset.mem_filter.mpr ⟨G.anchor_mem _ hjS, G.neighbor_of_close i hi _ hjS hjDist⟩
  · intro j hj k hk hEq
    exact labels.injective (G.anchor_inj (hB j hj).1 (hB k hk).1 hEq)

/-- Rule 2 bounds the `50r` graph of any retained list. The list may be indexed
by the sigma type of site blocks in the torus overlap theorem. -/
theorem card_deletionTorusAnchorNeighbors_le {J : Type*} [Fintype J] (labels : J ↪ I)
    (hLabels : ∀ j, labels j ∈ C.terminalSurvivors S d) (j : J) :
    (deletionTorusAnchorNeighbors L (G.anchor ∘ labels) (50 * r) j).card ≤ C.anchorCap :=
  G.card_le_anchorCap labels _ (hLabels j) fun k hk ↦
    ⟨hLabels k, (mem_deletionTorusAnchorNeighbors L (G.anchor ∘ labels) (50 * r) j k).mp hk⟩

end DeletionTransportSurvivorGeometry

/-- The fixed frozen phase-zero vertex IDs and their covering terminal pieces.
Any one of a piece's phase-zero endpoint IDs inside the `12r` ball certifies
a visit. Shared endpoints are represented by one vertex ID. -/
structure DeletionTransportFrozenCenters (G : DeletionTransportSurvivorGeometry C S d L r) where
  vertices : Finset V
  pieceEnds : P → Finset V
  covered : vertices ⊆ (C.terminalPieces S d).biUnion pieceEnds
  card_pieceEnds_le : ∀ p ∈ C.terminalPieces S d, (pieceEnds p).card ≤ 2
  visits_of_close : ∀ i ∈ C.terminalSurvivors S d, ∀ p ∈ C.terminalPieces S d,
    ∀ v ∈ pieceEnds p, torusDistance L (G.anchor i) (G.vertexPosition v) < 12 * r →
      C.visits (d i G.incoming).1 p

namespace DeletionTransportSurvivorGeometry

variable (G : DeletionTransportSurvivorGeometry C S d L r)

/-- Only a fixed center within `7r` can exclude a point in the `6r` support.
Frozen vertices and exposed surviving marks have separate index types. -/
def localFixedCenters (frozen : DeletionTransportFrozenCenters G) (exposed : Finset I)
    (i : I) : Finset (V ⊕ I) := by
  classical
  exact (frozen.vertices.filter (fun v ↦ torusDistance L (G.anchor i) (G.vertexPosition v) ≤ 7 * r)).disjSum
    (exposed.filter (fun j ↦ torusDistance L (G.anchor i) (G.mark j) ≤ 7 * r))

/-- The physical positions of the two types of fixed exclusions. -/
def fixedCenter : V ⊕ I → Torus L := Sum.elim G.vertexPosition G.mark

theorem mem_localFixedCenters (frozen : DeletionTransportFrozenCenters G)
    (exposed : Finset I) (i : I) (k : V ⊕ I) :
    k ∈ G.localFixedCenters frozen exposed i ↔
      k ∈ frozen.vertices.disjSum exposed ∧ torusDistance L (G.anchor i) (G.fixedCenter k) ≤ 7 * r := by
  classical
  cases k <;> simp [localFixedCenters, fixedCenter]

/-- Localizing the fixed exclusions preserves the hard mask on every unary
weight supported within `6r` of the pair's incoming anchor. -/
theorem indicator_localFixedCenters_eq (frozen : DeletionTransportFrozenCenters G)
    (exposed : Finset I) (i : I) {s : ℝ} (hs : s ≤ r) (f : Torus L → ℝ)
    (hSupport : ∀ x, f x ≠ 0 → torusDistance L (G.anchor i) x ≤ 6 * r) :
    (⋃ k ∈ G.localFixedCenters frozen exposed i, deletionTorusExclusionBall L (G.fixedCenter k) s)ᶜ.indicator f =
      (⋃ k ∈ frozen.vertices.disjSum exposed, deletionTorusExclusionBall L (G.fixedCenter k) s)ᶜ.indicator f := by
  classical
  funext x
  by_cases hZero : f x = 0
  · simp [Set.indicator_apply, hZero]
  have hExcluded :
      x ∈ ⋃ k ∈ G.localFixedCenters frozen exposed i, deletionTorusExclusionBall L (G.fixedCenter k) s ↔
        x ∈ ⋃ k ∈ frozen.vertices.disjSum exposed, deletionTorusExclusionBall L (G.fixedCenter k) s := by
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk, hx⟩
      exact ⟨k, ((G.mem_localFixedCenters frozen exposed i k).mp hk).1, hx⟩
    · rintro ⟨k, hk, hx⟩
      have hDist : torusDistance L (G.anchor i) (G.fixedCenter k) ≤ 7 * r := by
        change torusDistance L (G.fixedCenter k) x ≤ s at hx
        rw [torusDistance_comm L (G.fixedCenter k) x] at hx
        linarith only [torusDistance_triangle L (G.anchor i) x (G.fixedCenter k), hSupport x hZero, hx, hs]
      exact ⟨k, (G.mem_localFixedCenters frozen exposed i k).mpr ⟨hk, hDist⟩, hx⟩
  simp only [Set.indicator_apply, Set.mem_compl_iff, hExcluded]

/-- The terminal visitor cap handles frozen vertices. Rule 2 handles exposed
surviving marks, whose incoming anchors are at most `13r` from the candidate. -/
theorem card_localFixedCenters_le (frozen : DeletionTransportFrozenCenters G)
    (exposed : Finset I) (hExposed : exposed ⊆ C.terminalSurvivors S d) (hr : 0 < r)
    {i : I} (hi : i ∈ C.terminalSurvivors S d) :
    (G.localFixedCenters frozen exposed i).card ≤ 2 * C.visitorCap + C.anchorCap := by
  classical
  let visitors := (C.terminalPieces S d).filter (C.visits (d i G.incoming).1)
  have hFrozen : (frozen.vertices.filter (fun v ↦
      torusDistance L (G.anchor i) (G.vertexPosition v) ≤ 7 * r)).card ≤ 2 * C.visitorCap := by
    calc
      _ ≤ (visitors.biUnion frozen.pieceEnds).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨hvFrozen, hvDist⟩ := Finset.mem_filter.mp hv
        obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp (frozen.covered hvFrozen)
        have hvNear : torusDistance L (G.anchor i) (G.vertexPosition v) < 12 * r := by
          linarith only [hvDist, hr]
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
          ⟨hp, frozen.visits_of_close i hi p hp v hvp hvNear⟩, hvp⟩
      _ ≤ ∑ p ∈ visitors, (frozen.pieceEnds p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ visitors, 2 := Finset.sum_le_sum fun p hp ↦
        frozen.card_pieceEnds_le p (Finset.mem_filter.mp hp).1
      _ = 2 * visitors.card := by simp [Nat.mul_comm]
      _ ≤ 2 * C.visitorCap := Nat.mul_le_mul_left 2
        (C.terminalVisitorCap_of_mem_terminalSurvivors S d hi G.incoming)
  have hMarks : (exposed.filter (fun j ↦
      torusDistance L (G.anchor i) (G.mark j) ≤ 7 * r)).card ≤ C.anchorCap := by
    apply G.card_le_anchorCap (Function.Embedding.refl I) _ hi
    intro j hj
    obtain ⟨hjExposed, hjNear⟩ := Finset.mem_filter.mp hj
    have hjS := hExposed hjExposed
    have hjAnchor := G.distance_mark_le hjS
    have hTri := torusDistance_triangle L (G.anchor i) (G.mark j) (G.anchor j)
    rw [torusDistance_comm L (G.mark j) (G.anchor j)] at hTri
    refine ⟨hjS, ?_⟩
    change torusDistance L (G.anchor i) (G.anchor j) ≤ 50 * r
    linarith only [hjNear, hjAnchor, hTri, hr]
  simpa only [localFixedCenters, Finset.card_disjSum] using Nat.add_le_add hFrozen hMarks

end DeletionTransportSurvivorGeometry

end
end BoseEinstein
