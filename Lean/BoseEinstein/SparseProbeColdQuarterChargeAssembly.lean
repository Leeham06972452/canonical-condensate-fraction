import BoseEinstein.SparseProbeColdQuarterBulkContact

/-! Assemble the same physical prefix and bin charges across the two cold arms. -/

namespace BoseEinstein

open MeasureTheory Set MarkedSegment GoodSiteRouting OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

local notation "Frozen" root => (Finset.univ.erase root)

/-- The half-open relative anchor cell clipped to the actual triple chart. -/
def sparseProbeColdQuarterAnchorCell {I : Type*} (L : SideLength) (H : ℝ) (origin : I → Point)
    (c : I × SparseProbeAnchorOffset H) : Set (Torus L) :=
  sparseProbeRelativeAnchorCell L H (origin c.1) c.2 ∩
    {x | ∀ j, dist (localTorusPositionProject L (origin c.1) j) (x j) ≤ 3 * H / 2}

theorem measurableSet_sparseProbeColdQuarterAnchorCell {I : Type*} (L : SideLength) (H : ℝ) (origin : I → Point)
    (c : I × SparseProbeAnchorOffset H) : MeasurableSet (sparseProbeColdQuarterAnchorCell L H origin c) := by
  refine (measurableSet_sparseProbeRelativeAnchorCell L H (origin c.1) c.2).inter ?_
  have h : {x : Torus L | ∀ j, dist (localTorusPositionProject L (origin c.1) j) (x j) ≤ 3 * H / 2} =
      ⋂ j, {x : Torus L | dist (localTorusPositionProject L (origin c.1) j) (x j) ≤ 3 * H / 2} := by ext; simp only [mem_ofPred_eq, mem_iInter]
  rw [h]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_const.dist (measurable_pi_apply j)) measurable_const

theorem sparseProbeColdQuarterAnchorCell_cover {I : Type*} (L : SideLength) {H : ℝ} (origin : I → Point)
    (i : I) {x : Torus L} (hx : ∀ j, dist (localTorusPositionProject L (origin i) j) (x j) ≤ 3 * H / 2) :
    ∃ c : SparseProbeAnchorOffset H, x ∈ sparseProbeColdQuarterAnchorCell L H origin (i, c) := by
  obtain ⟨c, hc⟩ := sparseProbeRelativeAnchorCell_cover L (origin i) hx
  exact ⟨c, hc, hx⟩

open private torusDistance_le_of_coordinateDist_le from BoseEinstein.SparseProbeGeometry

theorem sparseProbeColdQuarterAnchorCell_centerDist {I : Type*} (L : SideLength) (H : ℝ) (origin : I → Point)
    (i : I) (c : SparseProbeAnchorOffset H) {x : Torus L}
    (hx : x ∈ sparseProbeColdQuarterAnchorCell L H origin (i, c)) :
    torusDistance L (localTorusPositionProject L (sparseProbeAnchorOffsetCenter H (origin i) c)) x ≤ 1 := by
  have hUnit := sparseProbeCoarseLift_dist_anchorOffsetCenter_le L H (origin i) c hx.1
  let center := localTorusPositionProject L (sparseProbeAnchorOffsetCenter H (origin i) c)
  have hc (j : Fin 3) : dist (center j) (x j) ≤ 1 / 2 := by
    rw [← congrFun (sparseProbeCoarseLift_project L (origin i) x) j]
    refine (circleDist_project_le L _ _).trans ?_
    rw [abs_sub_comm]
    exact hUnit j
  have h := torusDistance_le_of_coordinateDist_le L center x (by norm_num : 0 ≤ (1 : ℝ) / 2) hc
  have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith only [h, hs]

set_option maxHeartbeats 1200000 in
/-- A physical root in the chart on both cuts appears in the appropriate
relative cell of each arm, with its original congestion and clearance gate. -/
theorem sparseProbeColdQuarterCharge_le_sum_relative {I : Type*} [Fintype I]
    (b : Box) (t : ℝ) (τ σ : Equiv.Perm (Fin b.particles)) (p : CanonicalSubperiodArmArray b)
    {H R gap buffer : ℝ} (origin : I → Point) (x : I → Torus b.side) (i : I)
    (roots : Finset (Fin b.particles)) (M n : ℕ) (cutoff : Time)
    (hGate : ∀ root ∈ roots, splitTiltedSubperiodArms b (Frozen root) p ∈
      quarterSubperiodAnchorPass b τ σ root (sparseProbeColdQuarterAnchorCell b.side H origin)
        {z | torusDistance b.side z.1 z.2 ≤ gap} M)
    (hChart : ∀ root ∈ roots, ∀ d j, dist (localTorusPositionProject b.side (origin i) j)
      (staticProbeRootAnchor b τ σ root (p.1.1.1, p.1.2) d j) ≤ 3 * H / 2) :
    let e (root : Fin b.particles) := (splitTiltedSubperiodArms b (Frozen root) p).1.1
    let active (d : Fin 2) (c : SparseProbeAnchorOffset H) :=
      sparseProbeColdQuarterPrefixRoots b τ σ (sparseProbeColdQuarterAnchorCell b.side H origin) gap M p roots d (i, c)
    let raw (d : Fin 2) (root : Fin b.particles) (β : Bridge.Noise) :=
      let new := sparseProbeColdQuarterCenteredPath b t τ σ root (e root) d (x i) β
      let bath := sparseProbeColdQuarterFrozenPath b t root (e root) d
      sparseProbeColdBathPrefixCost b.side R cutoff new bath + ∑ j : Fin n,
        sparseProbeColdBathBulkCost b.side R t buffer j new bath
    (∑ root ∈ roots, sparseProbeColdQuarterBathCharge b t τ σ root (e root) R buffer n cutoff (x i)) ≤
      ∑ d, ∑ c, ∑ root ∈ active d c, ∫⁻ β, raw d root β ∂Bridge.law := by
  intro e active raw
  change (∑ root ∈ roots, ∑ d, ∫⁻ β, raw d root β ∂Bridge.law) ≤ _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  let cost (root : Fin b.particles) := ∫⁻ β, raw d root β ∂Bridge.law
  have hSub (c : SparseProbeAnchorOffset H) : active d c ⊆ roots := by
    intro root hr
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have hOne (root : Fin b.particles) (hr : root ∈ roots) :
      cost root ≤ ∑ c : SparseProbeAnchorOffset H, if root ∈ active d c then cost root else 0 := by
    obtain ⟨c, hc⟩ := sparseProbeColdQuarterAnchorCell_cover b.side origin i (hChart root hr d)
    have hMem : root ∈ active d c := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, hGate root hr⟩, hc⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ c))
    rw [ite_eq_left hMem]
  calc
    _ ≤ ∑ root ∈ roots, ∑ c : SparseProbeAnchorOffset H, if root ∈ active d c then cost root else 0 :=
      Finset.sum_le_sum hOne
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.sum_filter]
      have hFilter : roots.filter (fun root ↦ root ∈ active d c) = active d c := by
        ext root
        exact Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨hSub c h, h⟩⟩
      rw [hFilter]

/-- The physical prefix has `none` and each later mesh bin its own index. -/
def sparseProbeColdQuarterChargePiece (b : Box) (t R buffer : ℝ) {n : ℕ} (cutoff : Time)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root))
    (d : Fin 2) (j : Option (Fin n)) (x : Torus b.side) (β : Bridge.Noise) : ℝ≥0∞ :=
  let new := sparseProbeColdQuarterCenteredPath b t τ σ root e d x β
  let bath := sparseProbeColdQuarterFrozenPath b t root e d
  match j with
  | none => sparseProbeColdBathPrefixCost b.side R cutoff new bath
  | some k => sparseProbeColdBathBulkCost b.side R t buffer k new bath

set_option backward.isDefEq.respectTransparency false in
theorem measurable_sparseProbeColdQuarterChargePiece (b : Box) (t R buffer : ℝ) {n : ℕ} (cutoff : Time)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (d : Fin 2) (j : Option (Fin n)) :
    Measurable (fun p : SubperiodFrozenMarkExterior b (Frozen root) × (Torus b.side × Bridge.Noise) ↦
      sparseProbeColdQuarterChargePiece b t R buffer cutoff τ σ root p.1 d j p.2.1 p.2.2) := by
  let X := SubperiodFrozenMarkExterior b (Frozen root) × (Torus b.side × Bridge.Noise)
  let new (p : X) := sparseProbeColdQuarterCenteredPath b t τ σ root p.1 d p.2.1 p.2.2
  let bath (r : Frozen root) (p : X) := sparseProbeColdQuarterFrozenPath b t root p.1 d r
  have hNew : Measurable new := measurable_sparseProbeColdQuarterCenteredPath b t τ σ root d
  have hBath (r : Frozen root) : Measurable (bath r) :=
    (measurable_sparseProbeColdQuarterFrozenPath b t root d r).comp measurable_fst
  cases j
  · exact measurable_sparseProbeColdBathPrefixCost b.side R cutoff new hNew bath hBath
  · exact measurable_sparseProbeColdBathBulkCost b.side R t buffer _ new hNew bath hBath

set_option backward.isDefEq.respectTransparency false in
/-- The exact charge is the sum of the corresponding noise averages. -/
theorem sparseProbeColdQuarterBathCharge_eq_pieceSum (b : Box) (t R buffer : ℝ) (n : ℕ) (cutoff : Time)
    (τ σ : Equiv.Perm (Fin b.particles)) (root : Fin b.particles) (e : SubperiodFrozenMarkExterior b (Frozen root))
    (x : Torus b.side) :
    sparseProbeColdQuarterBathCharge b t τ σ root e R buffer n cutoff x =
      ∑ d : Fin 2, ∑ j : Option (Fin n), ∫⁻ β, sparseProbeColdQuarterChargePiece b t R buffer cutoff τ σ root e d j x β ∂Bridge.law := by
  unfold sparseProbeColdQuarterBathCharge
  apply Finset.sum_congr rfl
  intro d _
  have hPiece (j : Option (Fin n)) :
      Measurable (fun β ↦ sparseProbeColdQuarterChargePiece b t R buffer cutoff τ σ root e d j x β) := by
    have hArg : Measurable (fun β : Bridge.Noise ↦ (e, x, β)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have h := (measurable_sparseProbeColdQuarterChargePiece b t R buffer cutoff τ σ root d j).comp hArg
    exact h
  refine (lintegral_congr (fun β ↦ ?_)).trans (lintegral_finsetSum _ (fun j _ ↦ hPiece j))
  rw [Fintype.sum_option]
  rfl

end
end BoseEinstein
