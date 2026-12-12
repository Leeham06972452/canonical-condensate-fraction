import BoseEinstein.CanonicalSubperiodTerminalSelectedShortage

/-! # The short candidates and retained count read back to original paths -/
namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open scoped ENNReal Classical

open private frozenEndpointRead from BoseEinstein.CanonicalSubperiodPathSelectionLaw

noncomputable section

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "Label" => Fin b.particles
local notation "Paths" => CanonicalSubperiodPathSelectionSample b
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "J" => CanonicalSubperiodFrozenStratum b
local notation "D" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "selected" => canonicalSubperiodPathSelectionSelected b
local notation "before" => canonicalSubperiodSelectedEndpointShortCount b
local notation "after" => canonicalSubperiodSelectedRetainedSiteCount b v hr radius regularity clearance
  anchorCap visitorCap baseline fill

set_option maxHeartbeats 1300000 in
/-- The selected-measure postrecording count equals the count in the
actual full-path home readout. -/
theorem canonicalSubperiodSelectedRetainedSiteCount_pathSelection
    {m : ℕ} (hm : 0 < m) (site : Child m) (p : Paths) :
    after site (selected p) = (canonicalSubperiodPathHitLabels b hm site univ p).card := by
  let F := p.1.2.val
  let s := p.2.2
  let τ := p.1.1.1
  let σ := p.1.1.2
  let z := p.2.1
  let e := (frozenEndpointRead b F z).1
  let recorded := subperiodSplitRecordedMarkSet b F s
  let cut := canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill e
  let Live := {i : Label // i ∉ F}
  let a := canonicalSubperiodRouteArmAnchor b τ σ F e
  let B := deletionRetainedSiteLabels b.side site (cut.freePairs s) (Equiv.refl Live)
    (a · 0) (a · 1) (torusMeshWidth b.side m)
  let emb : Live ↪ Label := ⟨Subtype.val, Subtype.val_injective⟩
  have hMem (i : Live) : i ∈ B ↔ i.val ∉ recorded ∧
      torusDistance b.side (a i 0) (a i 1) ≤ torusMeshWidth b.side m ∧
      torusRouteHome b.side hm (a i 0) = site := by
    unfold B
    rw [mem_deletionRetainedSiteLabels, mem_canonicalSubperiodCutoffFreePairs_iff, torusRouteHome_eq_iff]
    rfl
  have hMap : B.map emb = canonicalSubperiodPathHitLabels b hm site univ p := by
    ext i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hFree, hDist, hHome⟩ := (hMem k).mp hk
      simp only [canonicalSubperiodPathHitLabels, Finset.mem_filter, Finset.mem_univ, true_and, mem_univ, and_true]
      exact ⟨hFree, hDist, hHome⟩
    · intro hi
      simp only [canonicalSubperiodPathHitLabels, Finset.mem_filter, Finset.mem_univ, true_and, mem_univ, and_true] at hi
      obtain ⟨hFree, hDist, hHome⟩ := hi
      let k : Live := ⟨i, fun h ↦ hFree (subset_subperiodSplitRecordedMarkSet b F s h)⟩
      exact ⟨k, (hMem k).mpr ⟨hFree, hDist, hHome⟩, rfl⟩
  change (B.card : ℝ) = _
  rw [← hMap, Finset.card_map]

include fill in
set_option maxHeartbeats 1450000 in
/-- Each original short path at a passing site supplies a distinct
endpoint-short candidate in the observed preselection exterior. -/
theorem canonicalSubperiodSelectedEndpointShortCount_ge_path_ae
    {m : ℕ} (hm : 0 < m) (site : Child m)
    (hRadius : radius = torusMeshWidth b.side m) (hClearance : clearance ≤ radius)
    (P : Measure Paths)
    (hBranch : ∀ H : J → Lift → Prop, (∀ j, ∀ᵐ p ∂(canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
      {p | ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p = j.2.val},
      H j p) → ∀ᵐ p ∂P, H p.1 p.2.1) :
    ∀ᵐ p ∂P, (D).SitePass (canonicalSubperiodFreezeSample b p.2.1) (torusMeshCenter b.side site) →
      ((canonicalSubperiodShortTerminalMarks b D (torusTrimmedMeshCell b.side site (1 / 4)) p.2.1).card : ℝ) ≤
        before site (selected p) := by
  let core := torusTrimmedMeshCell b.side site (1 / 4)
  let center := torusMeshCenter b.side site
  let test (j : J) := {p : Lift | ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p = j.2.val}
  let H (j : J) (p : Lift) :=
    (D).SitePass (canonicalSubperiodFreezeSample b p) center → ∀ i ∈ canonicalSubperiodShortTerminalMarks b D core p,
      i ∉ j.2.val ∧ ∀ d, torusDistance b.side (p.1.1.2 i) (canonicalSubperiodSegmentAnchor j.1.1 j.1.2 p.1 i d) ≤
        torusMeshWidth b.side m / 8
  have hH (j : J) : ∀ᵐ p ∂(canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
      (test j), H j p := by
    have hTest : MeasurableSet (test j) := ((D).dynamicGeometry baseline).measurableSet_terminalSet_eq
      (Finset.mem_powerset.mp j.2.property) (D).markPosition (D).measurable_markPositions fill
    have hGeom := canonicalSubperiodShortMarks_survive_at_home_ae v l hr j.1.1 j.1.2 hm site regularity
      clearance (hRadius ▸ hClearance) anchorCap visitorCap baseline
    rw [← hRadius] at hGeom
    filter_upwards [ae_restrict_mem hTest, ae_restrict_of_ae hGeom] with p hp hg
    intro hPass i hi
    obtain ⟨hSurv, hNear, _⟩ := hg hPass i hi
    have hTag : ((D).dynamicGeometry baseline).terminalSet Finset.univ (D).markPosition p = j.2.val := hp
    exact ⟨hTag ▸ hSurv, fun d ↦ hRadius ▸ hNear d⟩
  filter_upwards [hBranch H hH] with p hp
  intro hPass
  let z := p.2.1
  let F := p.1.2.val
  let e := frozenEndpointRead b F z
  let C := canonicalSubperiodShortTerminalMarks b D core z
  let Live := {i : Label // i ∉ F}
  let emb : C ↪ Live := ⟨fun i ↦ ⟨i.val, (hp hPass i.val i.property).1⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (fun i : Live ↦ i.val) h)⟩
  let Q := canonicalSubperiodEndpointShortCandidates b p.1.1.1 p.1.1.2 F site e
  have hSub : (Finset.univ : Finset C).map emb ⊆ Q := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
    have hNear := (hp hPass k.val k.property).2
    have hCore : z.1.1.2 k.val ∈ core :=
      (mem_localCellLabels _ _ _).mp (Finset.mem_filter.mp k.property).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCore, hNear 0, hNear 1⟩
  change (C.card : ℝ) ≤ Q.card
  have h := Finset.card_le_card hSub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_coe] at h
  exact_mod_cast h

end
end BoseEinstein


