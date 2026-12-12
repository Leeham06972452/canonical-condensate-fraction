import BoseEinstein.DeletionTransportArmConfinement
import BoseEinstein.DeletionTransportRetainedCaps
import BoseEinstein.LocalTorusPositionChart
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The physical interaction graph of surviving arms

Any two confined paths that interact must have nearby anchors. To count
the neighbors of an arm, first fix their orientation. Each nonempty part
has a surviving anchor from its own phase as a reference for Rule 2.
-/

namespace BoseEinstein

open scoped Classical
open OAI.HardSphere.Bridge (Noise leg)
open OAI.HardSphere.Wiener (Time)

noncomputable section

/-- The contact geometry for the physical Euclidean distance on the torus. -/
theorem torusDistance_anchors_le_of_confined_contact (L : SideLength)
    {r R : ℝ} {a b x y : Torus L} (hR : R ≤ r)
    (hx : torusDistance L a x ≤ 10 * r) (hy : torusDistance L b y ≤ 10 * r)
    (hContact : torusDistance L x y ≤ R) : torusDistance L a b ≤ 21 * r := by
  have h₁ := torusDistance_triangle L a x b
  have h₂ := torusDistance_triangle L x y b
  rw [torusDistance_comm L y b] at h₂
  linarith only [h₁, h₂, hR, hx, hy, hContact]

/-- An unordered edge is allowed exactly between distinct arms whose anchors
are within `21r`. The graph depends on the exposed anchors. -/
def openArmTorusInteractionGraph {U : Type*} (L : SideLength) (anchor : U → Torus L)
    (r : ℝ) : SimpleGraph U where
  Adj a b := a ≠ b ∧ torusDistance L (anchor a) (anchor b) ≤ 21 * r
  symm := ⟨fun _ _ ⟨hne, hDist⟩ ↦ ⟨hne.symm, by rwa [torusDistance_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Confined arms outside the anchor graph cannot come within the
interaction support radius, even when their two clocks differ. -/
theorem torusDistance_gt_of_not_openArmTorusInteractionGraph_adj
    {U : Type*} (L : SideLength) (anchor : U → Torus L) {r R : ℝ} (hR : R ≤ r)
    {a b : U} (hn : a ≠ b) (hFar : ¬ (openArmTorusInteractionGraph L anchor r).Adj a b)
    {x y : Torus L} (hx : torusDistance L (anchor a) x ≤ 10 * r)
    (hy : torusDistance L (anchor b) y ≤ 10 * r) : R < torusDistance L x y :=
  lt_of_not_ge fun h ↦ hFar ⟨hn, torusDistance_anchors_le_of_confined_contact L hR hx hy h⟩

/-- Projecting the actual confined lift keeps the path inside the same
physical radius about the projected pin. -/
theorem torusDistance_projected_leg_le_of_confined (L : SideLength) {t rho : ℝ}
    {a x : Fin 3 → ℝ} {β : Noise} (hConf : β ∈ openArmConfined t a x rho) (s : Time) :
    torusDistance L (localTorusPositionProject L a)
      (localTorusPositionProject L (leg t a x β s)) ≤ rho := by
  rw [torusDistance_comm L]
  refine (torusDistance_localTorusPositionProject_le L _ _).trans ?_
  have hNorm (z : Fin 3 → ℝ) : positionDisplacementNorm z = openArmLiftedNorm z := by
    rw [positionDisplacementNorm, openArmLiftedNorm, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hNorm]
  exact hConf s

/-- If the projected pins are farther apart than `21r`, two actual
confined pinned arms stay outside the interaction radius at all times. -/
theorem torusDistance_projected_legs_gt_of_anchor_far (L : SideLength) {t u r R : ℝ}
    (hR : R ≤ r) {a b x y : Fin 3 → ℝ} {β η : Noise}
    (hβ : β ∈ openArmConfined t a x (10 * r)) (hη : η ∈ openArmConfined u b y (10 * r))
    (hFar : 21 * r < torusDistance L (localTorusPositionProject L a) (localTorusPositionProject L b))
    (s q : Time) : R < torusDistance L (localTorusPositionProject L (leg t a x β s))
      (localTorusPositionProject L (leg u b y η q)) :=
  lt_of_not_ge fun hContact ↦ (not_le_of_gt hFar) (torusDistance_anchors_le_of_confined_contact L hR
    (torusDistance_projected_leg_le_of_confined L hβ s)
    (torusDistance_projected_leg_le_of_confined L hη q) hContact)

variable {I A X P V : Type*} [DecidableEq I] [DecidableEq P] [DecidableEq V]

/-- The surviving oriented arms use a label in the terminal survivor list
and an orientation at that label. -/
abbrev OpenArmTerminalArm (C : OpenArmFreezeContext I A X P V)
    (S : Finset I) (d : I → OpenArmFreezeRecord A X) :=
  (↥(C.terminalSurvivors S d)) × Fin 2

/-- The canonical arm bijections preserve the identity of each original
anchor within an orientation. Rule 2 tests close original anchors on the
same side, which share a phase in each of the two cut constructions. -/
structure OpenArmTorusAnchorGeometry (C : OpenArmFreezeContext I A X P V)
    (S : Finset I) (d : I → OpenArmFreezeRecord A X) (L : SideLength) (r : ℝ) where
  anchorVertex : A → V
  vertexPosition : V → Torus L
  anchor_mem : ∀ (i : ↥(C.terminalSurvivors S d)) side,
    anchorVertex (d i.val side).1 ∈ C.originalAnchors
  anchor_inj : ∀ side, Function.Injective (fun i : ↥(C.terminalSurvivors S d) ↦
    anchorVertex (d i.val side).1)
  neighbor_of_close : ∀ (i j : ↥(C.terminalSurvivors S d)) side,
    torusDistance L (vertexPosition (anchorVertex (d i.val side).1))
      (vertexPosition (anchorVertex (d j.val side).1)) ≤ 50 * r →
        C.anchorNeighbor (d i.val side).1 (anchorVertex (d j.val side).1)

namespace OpenArmTorusAnchorGeometry

variable {C : OpenArmFreezeContext I A X P V} {S : Finset I} {d : I → OpenArmFreezeRecord A X}
  {L : SideLength} {r : ℝ} (G : OpenArmTorusAnchorGeometry C S d L r)

private def anchorId (a : OpenArmTerminalArm C S d) : V := G.anchorVertex (d a.1.val a.2).1

/-- The physical anchor of a surviving oriented arm. -/
def anchor (a : OpenArmTerminalArm C S d) : Torus L := G.vertexPosition (G.anchorId a)

/-- The interaction graph on terminal oriented arms. -/
def graph : SimpleGraph (OpenArmTerminalArm C S d) := openArmTorusInteractionGraph L G.anchor r

/-- The edge list contains each unordered pair once. -/
def edges : Finset (Sym2 (OpenArmTerminalArm C S d)) := G.graph.edgeFinset

private theorem card_neighbors_filter_le (hr : 0 ≤ r) (a : OpenArmTerminalArm C S d) (side : Fin 2) :
    ((G.graph.neighborFinset a).filter (fun b ↦ b.2 = side)).card ≤ C.anchorCap := by
  classical
  let B := (G.graph.neighborFinset a).filter (fun b ↦ b.2 = side)
  change B.card ≤ C.anchorCap
  by_cases hB : B.Nonempty
  · obtain ⟨c, hc⟩ := hB
    obtain ⟨hcNear, hcSide⟩ := Finset.mem_filter.mp hc
    have hcDist : torusDistance L (G.anchor a) (G.anchor c) ≤ 21 * r :=
      ((G.graph.mem_neighborFinset a c).mp hcNear).2
    refine (Finset.card_le_card_of_injOn G.anchorId (t :=
      C.originalAnchors.filter (C.anchorNeighbor (d c.1.val c.2).1)) ?_ ?_).trans
      (C.originalAnchorCap_of_mem_terminalSurvivors S d c.1.property c.2)
    · intro b hb
      obtain ⟨hbNear, hbSide⟩ := Finset.mem_filter.mp hb
      have hbDist : torusDistance L (G.anchor a) (G.anchor b) ≤ 21 * r :=
        ((G.graph.mem_neighborFinset a b).mp hbNear).2
      have hTriangle := torusDistance_triangle L (G.anchor c) (G.anchor a) (G.anchor b)
      rw [torusDistance_comm L (G.anchor c) (G.anchor a)] at hTriangle
      have hDist : torusDistance L (G.anchor c) (G.anchor b) ≤ 50 * r := by
        linarith only [hTriangle, hcDist, hbDist, hr]
      have hSide : b.2 = c.2 := hbSide.trans hcSide.symm
      have hNear := G.neighbor_of_close c.1 b.1 c.2 (by simpa only [anchor, anchorId, hSide] using hDist)
      refine Finset.mem_filter.mpr ⟨G.anchor_mem b.1 b.2, ?_⟩
      simpa only [anchorId, hSide] using hNear
    · intro b hb c' hc' hEq
      have hbSide := (Finset.mem_filter.mp hb).2
      have hc'Side := (Finset.mem_filter.mp hc').2
      refine Prod.ext (G.anchor_inj side ?_) (hbSide.trans hc'Side.symm)
      simpa only [anchorId, hbSide, hc'Side] using hEq
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty]
    exact Nat.zero_le _

/-- The uniform degree bound holds even when some neighbors are in a
different phase from the central anchor. Each orientation contributes
at most one Rule 2 cap. -/
theorem degree_le (hr : 0 ≤ r) (a : OpenArmTerminalArm C S d) :
    G.graph.degree a ≤ 2 * C.anchorCap := by
  classical
  let N := G.graph.neighborFinset a
  let B₀ := N.filter (fun b ↦ b.2 = 0)
  let B₁ := N.filter (fun b ↦ b.2 = 1)
  have hCover : N ⊆ B₀ ∪ B₁ := by
    intro b hb
    have hSide : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
    exact Finset.mem_union.mpr ((hSide b.2).imp
      (fun h ↦ Finset.mem_filter.mpr ⟨hb, h⟩) (fun h ↦ Finset.mem_filter.mpr ⟨hb, h⟩))
  change N.card ≤ _
  calc
    _ ≤ (B₀ ∪ B₁).card := Finset.card_le_card hCover
    _ ≤ B₀.card + B₁.card := Finset.card_union_le _ _
    _ ≤ C.anchorCap + C.anchorCap := add_le_add (G.card_neighbors_filter_le hr a 0)
      (G.card_neighbors_filter_le hr a 1)
    _ = _ := (two_mul _).symm

theorem card_edgeEnds (e : Sym2 (OpenArmTerminalArm C S d)) (he : e ∈ G.edges) :
    e.toFinset.card = 2 := G.graph.card_toFinset_mem_edgeFinset ⟨e, he⟩

/-- The incident-edge form of the degree bound used by the positive
expansion with endpoint sets `Sym2.toFinset`. -/
theorem card_incidentEdges_le (hr : 0 ≤ r) (a : OpenArmTerminalArm C S d) :
    (G.edges.filter (fun e ↦ a ∈ e.toFinset)).card ≤ 2 * C.anchorCap := by
  change (G.graph.edgeFinset.filter (fun e ↦ a ∈ e.toFinset)).card ≤ _
  simp only [Sym2.mem_toFinset, ← G.graph.incidenceFinset_eq_filter, SimpleGraph.card_incidenceFinset_eq_degree]
  exact G.degree_le hr a

end OpenArmTorusAnchorGeometry

end
end BoseEinstein
