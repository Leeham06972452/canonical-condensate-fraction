import BoseEinstein.CanonicalSubperiodTerminalCommonEnvironment
import BoseEinstein.DeletionTransportRetainedGeometry
import BoseEinstein.DeletionTransportSubperiodRouteEnvironmentLaw

/-! # Anchor reach and local exclusions of canonical retained candidates -/

namespace BoseEinstein

open GoodSiteRouting Set OpenArmFreezeContext
open scoped Classical

noncomputable section

open private canonicalSubperiodRouteStatic_of_support canonicalSubperiodRoute_density_ne_zero
  from BoseEinstein.DeletionTransportSubperiodRouteArmBounds
open private record_mark_live from BoseEinstein.DeletionTransportSubperiodRouteCaps

variable (b : Box) (v : Interaction) {t : ℝ} (ht : 0 < t)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles))
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "Pos" => Torus b.side
local notation "Live" => {i : Fin b.particles // i ∉ F}
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "anchor" => canonicalSubperiodRouteArmAnchor b τ σ F
local notation "home" => canonicalSubperiodRouteHome b τ σ F
local notation "paired" => canonicalSubperiodPairedArmFactor b v ht τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "cellUnary" => canonicalSubperiodCellUnary b v ht τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "commonUnary" => canonicalSubperiodCommonUnary b v ht τ σ F radius regularity clearance
  anchorCap visitorCap baseline fill

/-- A nonzero paired factor puts the proposed mark within the reach of
each of its two physical anchors. -/
theorem canonicalSubperiodPairedArmFactor_reach (e : Obs) (i : Live) (d : Fin 2)
    (x : Pos) (hx : paired e i x ≠ 0) :
    torusDistance b.side (anchor e i d) x ≤ 6 * radius := by
  let D := canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
  let z := canonicalSubperiodArmRecord b F (e, x)
  let j := canonicalSubperiodRouteArm b F i d
  let p := canonicalSubperiodRouteArmPin b τ σ F e i d x
  have hPin : p.2 0 = D.markPosition z.1 j.val.1 j.val.2 :=
    (record_mark_live b (t := t) F radius regularity clearance anchorCap visitorCap e x i d).symm
  have hDensity := canonicalSubperiodRoute_density_ne_zero b v ht τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill e i d x hx
  have hStatic := canonicalSubperiodRouteStatic_of_support b v ht τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill e i d x hDensity
  exact subperiodRetainedStaticTests_reach D F baseline fill z j p hPin hStatic

/-- Rule 2 separates a supported candidate's anchor from any other live
anchor on the same cut, including a candidate later discarded. -/
theorem canonicalSubperiodPairedArmFactor_anchor_separated (e : Obs) {i j : Live}
    (hij : i ≠ j) (d : Fin 2) (x : Pos) (hx : paired e i x ≠ 0) :
    clearance < torusDistance b.side (anchor e i d) (anchor e j d) := by
  let D := canonicalSubperiodFreezeData b t radius regularity clearance anchorCap visitorCap
  let z := canonicalSubperiodArmRecord b F (e, x)
  let tagI := subperiodCanonicalAnchorTag τ σ (i.val, d)
  let tagJ := subperiodCanonicalAnchorTag τ σ (j.val, d)
  let a := localTorusPositionLift b.side (anchor e i d)
  let p : CanonicalSubperiodLift b := (tagI, a, deletionTerminalArmEnd b.side a x, 0)
  let C := (D.dynamicGeometry baseline).recordedContext z.1 F (D.markPosition z.1) fill z.2
  let w : OpenArmSubperiodVertex (Fin b.particles) (Fin b.particles) := .inl tagJ
  have hTag : tagI ≠ tagJ := by
    intro h
    apply hij
    exact Subtype.ext ((subperiodCanonicalAssignment τ σ d).symm.injective (congrArg Prod.fst h))
  have hw : w ∈ C.originalAnchors := Finset.mem_map.mpr ⟨tagJ, Finset.mem_univ _, rfl⟩
  have hDensity := canonicalSubperiodRoute_density_ne_zero b v ht τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill e i d x hx
  have hStatic := canonicalSubperiodRouteStatic_of_support b v ht τ σ F
    radius regularity clearance anchorCap visitorCap baseline fill e i d x hDensity
  apply lt_of_not_ge
  intro hClose
  apply hStatic.2.2.1
  refine ⟨w, hw, ?_⟩
  change (Sum.inl tagI ≠ w ∧ (if d = 0 then (0 : Fin 3) else 2) =
    (if d = 0 then (0 : Fin 3) else 2)) ∧
    torusDistance b.side (openArmPhysicalAnchor b.side p) (anchor e j d) ≤ clearance
  have ha : openArmPhysicalAnchor b.side p = anchor e i d :=
    localTorusPositionProject_lift b.side _
  exact ⟨⟨fun h ↦ hTag (Sum.inl.inj h), rfl⟩, ha.symm ▸ hClose⟩

/-- Half-clearance balls about distinct same-cut candidate anchors are
disjoint once one paired factor has nonzero weight. -/
theorem canonicalSubperiodPairedArmFactor_disjoint_anchor_balls (e : Obs) {i j : Live}
    (hij : i ≠ j) (d : Fin 2) (x : Pos) (hx : paired e i x ≠ 0) :
    Disjoint (deletionTorusExclusionBall b.side (anchor e i d) (clearance / 2))
      (deletionTorusExclusionBall b.side (anchor e j d) (clearance / 2)) := by
  have hSep := canonicalSubperiodPairedArmFactor_anchor_separated b v ht τ σ F radius
    regularity clearance anchorCap visitorCap baseline fill e hij d x hx
  refine Set.disjoint_left.mpr fun y hyI hyJ ↦ ?_
  change torusDistance b.side (anchor e i d) y ≤ clearance / 2 at hyI
  change torusDistance b.side (anchor e j d) y ≤ clearance / 2 at hyJ
  rw [torusDistance_comm b.side (anchor e j d) y] at hyJ
  linarith only [torusDistance_triangle b.side (anchor e i d) y (anchor e j d), hyI, hyJ, hSep]

/-- Every point in a retained pair's actual home or a periodic face neighbor
is within four mesh widths of both anchors. -/
theorem canonicalSubperiodRouteRetained_home_or_face_reach {m : ℕ} (hm : 0 < m)
    (e : Obs) (free : Finset Live)
    (i : canonicalSubperiodRouteRetained b τ σ F (torusMeshWidth b.side m) e free)
    {site : Child m} {x : Pos} (hx : x ∈ torusMeshCell b.side site)
    (hSite : home hm e i.val = site ∨ (periodicGrid m).Adj (home hm e i.val) site) :
    ∀ d, torusDistance b.side (anchor e i.val d) x ≤ 4 * torusMeshWidth b.side m := by
  have hHome := mem_torusRouteHome b.side hm (anchor e i.val 0)
  have hPair := canonicalSubperiodRouteRetained_distance_le b τ σ F
    (torusMeshWidth b.side m) e free i
  have hReach := retainedAnchors_distance_le_of_mem_home_or_face b.side hm hHome hx hSite hPair
  intro d
  fin_cases d
  · exact hReach.1
  · exact hReach.2

private theorem paired_ne_zero_of_commonUnary (cells : Live → Set Pos) (R : Finset Live)
    (e : Obs × ({i : Live // i ∉ R} → Pos)) (i : R)
    (x : Pos) (hx : commonUnary cells R i e x ≠ 0) :
    paired e.1 i.val x ≠ 0 := by
  have hUnary : canonicalSubperiodRetainedUnary b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill e.1 i.val x ≠ 0 := by
    intro hZero
    exact hx (by simp [canonicalSubperiodCommonUnary, deletionRetainedPositionUnary,
      canonicalSubperiodCellUnary, indicator_apply, hZero])
  exact paired_ne_zero_of_canonicalSubperiodRetainedUnary b v ht τ σ F radius regularity
    clearance anchorCap visitorCap baseline fill e.1 i.val x hUnary

/-- Cell restrictions and the fixed-position masks preserve the two-anchor
reach of the physical paired factor. -/
theorem canonicalSubperiodCommonUnary_reach (cells : Live → Set Pos) (R : Finset Live)
    (e : Obs × ({i : Live // i ∉ R} → Pos)) (i : R) (d : Fin 2)
    (x : Pos) (hx : commonUnary cells R i e x ≠ 0) :
    torusDistance b.side (anchor e.1 i.val d) x ≤ 6 * radius := by
  exact canonicalSubperiodPairedArmFactor_reach b v ht τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill e.1 i.val d x
    (paired_ne_zero_of_commonUnary b v ht τ σ F radius regularity clearance anchorCap visitorCap
      baseline fill cells R e i x hx)

/-- The exact canonical Gibbs section can be evaluated on the physical
incoming-anchor graph of radius `12r + clearance`. -/
theorem canonicalSubperiodRetainedPositionWeight_eq_anchorEdges
    (cells : Live → Set Pos) (R : Finset Live) (e : Obs × ({i : Live // i ∉ R} → Pos))
    (u : R → Pos) :
    let bad := fun x y : Pos ↦ torusDistance b.side x y ≤ clearance
    deletionRetainedPositionWeight R bad (cellUnary cells e.1) (e.2, u) =
      deletionPositionGibbsWeight
        (deletionTorusAnchorEdges b.side (fun i : R ↦ anchor e.1 i.val 0) radius clearance)
        (fun i ↦ commonUnary cells R i e) (fun x y ↦ if bad x y then 0 else 1) u := by
  intro bad
  unfold deletionRetainedPositionWeight
  convert (deletionPositionGibbsWeight_torusAnchorEdges b.side (fun i : R ↦ anchor e.1 i.val 0)
    (fun i ↦ commonUnary cells R i e) radius clearance
    (fun i x hx ↦ canonicalSubperiodCommonUnary_reach b v ht τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill cells R e i 0 x hx) u).symm using 2
  · ext p
    simp
  · rfl

/-- A point on a canonical retained unary's support certifies the Rule 2
anchor cap, bounding both orientations of the incident graph edges. -/
theorem canonicalSubperiodRetainedAnchorEdges_incident_le (hRadius : 0 ≤ radius)
    (hClearance : clearance ≤ radius)
    (cells : Live → Set Pos) (R : Finset Live) (e : Obs × ({i : Live // i ∉ R} → Pos))
    (i : R) (x : Pos) (hx : commonUnary cells R i e x ≠ 0) :
    (deletionIncidentEdges
      (deletionTorusAnchorEdges b.side (fun j : R ↦ anchor e.1 j.val 0) radius clearance) i).card ≤
      2 * anchorCap := by
  let labels : R ↪ Live := ⟨Subtype.val, Subtype.val_injective⟩
  have hPair := paired_ne_zero_of_commonUnary b v ht τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill cells R e i x hx
  apply card_deletionIncidentEdges_torusAnchorEdges_le_of_anchorCap _ _ hRadius hClearance
  exact canonicalSubperiodRouteAnchor_count_le b v ht τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill labels e.1 x i.val hPair le_rfl

/-- On two physical unary supports, a failed clearance test puts the pair's
home sites within the periodic encounter radius. -/
theorem canonicalSubperiodCommonUnary_near_of_clearance_failure {m : ℕ} (hm : 0 < m)
    (hRadius : radius = torusMeshWidth b.side m) (hClearance : clearance ≤ radius)
    (cells : Live → Set Pos) (R : Finset Live) (e : Obs × ({i : Live // i ∉ R} → Pos))
    {i j : R} {x y : Pos} (hx : commonUnary cells R i e x ≠ 0)
    (hy : commonUnary cells R j e y ≠ 0) (hClose : torusDistance b.side x y ≤ clearance) :
    PeriodicNear 30 (home hm e.1 i.val) (home hm e.1 j.val) := by
  have hReachX := canonicalSubperiodCommonUnary_reach b v ht τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill cells R e i 0 x hx
  have hReachY := canonicalSubperiodCommonUnary_reach b v ht τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill cells R e j 0 y hy
  rw [hRadius] at hClearance hReachX hReachY
  exact periodicNear_of_deletionTorusExclusion b.side hm
    (mem_torusRouteHome b.side hm (anchor e.1 i.val 0))
    (mem_torusRouteHome b.side hm (anchor e.1 j.val 0)) hReachX hReachY hClearance hClose

/-- The canonical Gibbs section keeps its exact density when only distinct
pairs with periodically nearby home sites are tested. -/
theorem canonicalSubperiodRetainedPositionWeight_eq_periodicNear {m : ℕ} (hm : 0 < m)
    (hRadius : radius = torusMeshWidth b.side m) (hClearance : clearance ≤ radius)
    (cells : Live → Set Pos) (R : Finset Live) (e : Obs × ({i : Live // i ∉ R} → Pos))
    (u : R → Pos) :
    let bad := fun x y : Pos ↦ torusDistance b.side x y ≤ clearance
    deletionRetainedPositionWeight R bad (cellUnary cells e.1) (e.2, u) =
      deletionPositionGibbsWeight
        (Finset.univ.filter fun p : R × R ↦ p.1 ≠ p.2 ∧
          PeriodicNear 30 (home hm e.1 p.1.val) (home hm e.1 p.2.val))
        (fun i ↦ commonUnary cells R i e) (fun x y ↦ if bad x y then 0 else 1) u := by
  intro bad
  let f (i : R) := commonUnary cells R i e
  change deletionPositionGibbsWeight _ f _ u = deletionPositionGibbsWeight _ f _ u
  unfold deletionPositionGibbsWeight
  by_cases hZero : (∏ i, f i (u i)) = 0
  · simp only [hZero, zero_mul]
  congr 1
  symm
  apply Finset.prod_subset
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  · intro p hp hFar
    apply ite_eq_right
    intro hClose
    have hNonzero (i : R) := Finset.prod_ne_zero_iff.mp hZero i (Finset.mem_univ i)
    exact hFar (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hp).2,
      canonicalSubperiodCommonUnary_near_of_clearance_failure b v ht τ σ F
        radius regularity clearance anchorCap visitorCap baseline fill hm hRadius hClearance
        cells R e (hNonzero p.1) (hNonzero p.2) hClose⟩)

end
end BoseEinstein
