import BoseEinstein.DeletionTransportGibbsSiteSlice
import BoseEinstein.DeletionTransportTorusExclusions

/-!
# The exclusion graph of retained anchors

An exclusion between retained endpoints can be active only when their anchors
are close. The finite graph includes both orientations of every such pair.
-/

namespace BoseEinstein

noncomputable section

variable {I : Type*} [Fintype I]

/-- The labels with anchors within the specified radius of the given anchor. -/
def deletionTorusAnchorNeighbors (L : SideLength) (anchor : I → Torus L) (R : ℝ) (a : I) : Finset I :=
  by classical exact Finset.univ.filter fun b ↦ torusDistance L (anchor a) (anchor b) ≤ R

@[simp] theorem mem_deletionTorusAnchorNeighbors (L : SideLength) (anchor : I → Torus L)
    (R : ℝ) (a b : I) :
    b ∈ deletionTorusAnchorNeighbors L anchor R a ↔ torusDistance L (anchor a) (anchor b) ≤ R := by
  classical
  simp [deletionTorusAnchorNeighbors]

/-- Edges between distinct labels whose allowed `6r` endpoint regions can
approach within the exclusion radius `s`. -/
def deletionTorusAnchorEdges (L : SideLength) (anchor : I → Torus L) (r s : ℝ) : Finset (I × I) :=
  by classical exact Finset.univ.filter fun e ↦ e.1 ≠ e.2 ∧
    torusDistance L (anchor e.1) (anchor e.2) ≤ 12 * r + s

@[simp] theorem mem_deletionTorusAnchorEdges (L : SideLength) (anchor : I → Torus L) (r s : ℝ)
    (e : I × I) :
    e ∈ deletionTorusAnchorEdges L anchor r s ↔ e.1 ≠ e.2 ∧
      torusDistance L (anchor e.1) (anchor e.2) ≤ 12 * r + s := by
  classical
  simp [deletionTorusAnchorEdges]

omit [Fintype I] in
private theorem deletionTorusAnchorDistance_le_of_exclusion (L : SideLength)
    {a b x y : Torus L} {r s : ℝ} (hx : torusDistance L a x ≤ 6 * r)
    (hy : torusDistance L b y ≤ 6 * r) (hBad : torusDistance L x y ≤ s) :
    torusDistance L a b ≤ 12 * r + s := by
  have hy' : torusDistance L y b ≤ 6 * r := by rwa [torusDistance_comm L y b]
  linarith only [torusDistance_triangle L a x y, torusDistance_triangle L a y b, hx, hy', hBad]

/-- The nearby-anchor graph gives exactly the complete distinct-pair Gibbs
weight when each nonzero unary factor is within its anchor's `6r` region. -/
theorem deletionPositionGibbsWeight_torusAnchorEdges (L : SideLength)
    (anchor : I → Torus L) (f : I → Torus L → ℝ) (r s : ℝ)
    (hSupport : ∀ a x, f a x ≠ 0 → torusDistance L (anchor a) x ≤ 6 * r) (u : I → Torus L) :
    haveI := Classical.decEq I
    let H (x y : Torus L) : ℝ := if torusDistance L x y ≤ s then 0 else 1
    deletionPositionGibbsWeight (deletionTorusAnchorEdges L anchor r s) f H u =
      deletionPositionGibbsWeight (Finset.univ.filter fun e : I × I ↦ e.1 ≠ e.2) f H u := by
  classical
  intro H
  unfold deletionPositionGibbsWeight
  by_cases hZero : (∏ a, f a (u a)) = 0
  · simp only [hZero, zero_mul]
  congr 1
  apply Finset.prod_subset
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_deletionTorusAnchorEdges ..).mp he).1⟩
  · intro e he hFar
    refine ite_eq_right fun hBad ↦ hFar ((mem_deletionTorusAnchorEdges ..).mpr ⟨(Finset.mem_filter.mp he).2, ?_⟩)
    have hLocal (a : I) := hSupport a (u a) (Finset.prod_ne_zero_iff.mp hZero a (Finset.mem_univ a))
    exact deletionTorusAnchorDistance_le_of_exclusion L (hLocal e.1) (hLocal e.2) hBad

/-- The mesh homes of every edge are within the periodic encounter radius. -/
theorem periodicNear_of_mem_deletionTorusAnchorEdges (L : SideLength) (anchor : I → Torus L)
    {m : ℕ} (hm : 0 < m) (home : I → GoodSiteRouting.Child m)
    (hHome : ∀ a, anchor a ∈ torusMeshCell L (home a)) {s : ℝ}
    (hs : s ≤ torusMeshWidth L m) {e : I × I}
    (he : e ∈ deletionTorusAnchorEdges L anchor (torusMeshWidth L m) s) :
    GoodSiteRouting.PeriodicNear 30 (home e.1) (home e.2) := by
  have hRadius : 0 < torusMeshWidth L m := div_pos L.property (Nat.cast_pos.mpr hm)
  have hDist := ((mem_deletionTorusAnchorEdges ..).mp he).2
  apply periodicNear_of_torusDistance_lt_meshWidth L hm 30 (hHome e.1) (hHome e.2)
  change torusDistance L (anchor e.1) (anchor e.2) < 30 * torusMeshWidth L m
  linarith only [hDist, hs, hRadius]

variable [DecidableEq I]

/-- For each neighboring label, at most one edge of each orientation is incident. -/
theorem card_deletionIncidentEdges_torusAnchorEdges_le (L : SideLength)
    (anchor : I → Torus L) (r s : ℝ) (a : I) :
    (deletionIncidentEdges (deletionTorusAnchorEdges L anchor r s) a).card ≤
      2 * (deletionTorusAnchorNeighbors L anchor (12 * r + s) a).card := by
  let N := deletionTorusAnchorNeighbors L anchor (12 * r + s) a
  let outgoing : I ↪ I × I := ⟨fun b ↦ (a, b), fun _ _ h ↦ congrArg Prod.snd h⟩
  let incoming : I ↪ I × I := ⟨fun b ↦ (b, a), fun _ _ h ↦ congrArg Prod.fst h⟩
  have hSub : deletionIncidentEdges (deletionTorusAnchorEdges L anchor r s) a ⊆
      N.map outgoing ∪ N.map incoming := by
    intro e he
    obtain ⟨he, hInc⟩ := Finset.mem_filter.mp he
    have hDist := ((mem_deletionTorusAnchorEdges ..).mp he).2
    rcases hInc with h | h
    · have hNeighbor : e.2 ∈ N := (mem_deletionTorusAnchorNeighbors ..).mpr (by simpa only [h] using hDist)
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨e.2, hNeighbor, Prod.ext h.symm rfl⟩))
    · have hNeighbor : e.1 ∈ N := (mem_deletionTorusAnchorNeighbors ..).mpr
        (by simpa only [← h, torusDistance_comm L (anchor e.2) (anchor e.1)] using hDist)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨e.1, hNeighbor, Prod.ext rfl h.symm⟩))
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans_eq (by simp [N, two_mul]))

/-- The physical anchor count within `50r` bounds the incident degree. -/
theorem card_deletionIncidentEdges_torusAnchorEdges_le_of_anchorCap (L : SideLength)
    (anchor : I → Torus L) {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ r) (a : I) {d : ℕ}
    (hCap : (deletionTorusAnchorNeighbors L anchor (50 * r) a).card ≤ d) :
    (deletionIncidentEdges (deletionTorusAnchorEdges L anchor r s) a).card ≤ 2 * d := by
  have hSub : deletionTorusAnchorNeighbors L anchor (12 * r + s) a ⊆
      deletionTorusAnchorNeighbors L anchor (50 * r) a := by
    intro b hb
    rw [mem_deletionTorusAnchorNeighbors] at hb ⊢
    linarith only [hr, hs, hb]
  exact (card_deletionIncidentEdges_torusAnchorEdges_le L anchor r s a).trans
    (Nat.mul_le_mul_left 2 ((Finset.card_le_card hSub).trans hCap))

end
end BoseEinstein
