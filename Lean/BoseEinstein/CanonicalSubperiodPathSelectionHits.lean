import BoseEinstein.CanonicalSubperiodPathSelectionShortLoss
import BoseEinstein.CanonicalSubperiodTerminalHitCount
import BoseEinstein.GoodSiteShortSegmentHomes
import BoseEinstein.OpenArmCanonicalSubperiodSelectionLoss

/-! # Identification of native terminal hits with original physical marks -/

namespace BoseEinstein

open MeasureTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open scoped ENNReal Classical

open private recordedFibreEquiv recordedFibreEquiv_val from BoseEinstein.CanonicalSubperiodTerminalGlobalPairMeasure
open private frozenEndpointRead from BoseEinstein.CanonicalSubperiodPathSelectionLaw

noncomputable section

variable (b : Box)

local notation "Label" => Fin b.particles
local notation "Paths" => CanonicalSubperiodPathSelectionSample b
local notation "Lift" => CanonicalSubperiodArmArray b
local notation "paired" => canonicalSubperiodSelectedPairs b ∘ canonicalSubperiodPathSelectionSelected b

/-- Original labels whose actual compact free pairs are based at the site
and whose mark positions hit the terminal region. -/
def canonicalSubperiodPathHitLabels {m : ℕ} (hm : 0 < m) (site : Child m)
    (A : Set (Torus b.side)) (p : Paths) : Finset Label :=
  let z := p.2.1
  let a := canonicalSubperiodSegmentAnchor p.1.1.1 p.1.1.2 z.1
  let D := subperiodSplitRecordedMarkSet b p.1.2.val p.2.2
  Finset.univ.filter (fun i ↦ i ∉ D ∧
    torusDistance b.side (a i 0) (a i 1) ≤ torusMeshWidth b.side m ∧
    torusRouteHome b.side hm (a i 0) = site ∧ z.1.1.2 i ∈ A)

/-- The physical terminal observable evaluated on the original path
coupling, keeping the compact positions for the hit test. -/
def canonicalSubperiodPathCellHitCount {m : ℕ} (hm : 0 < m) (site : Child m)
    (A : Set (Torus b.side)) (p : Paths) : ℝ :=
  let q := paired p
  let c := canonicalSubperiodPairCellCode b q.1 hm q.2
  canonicalSubperiodPairCellHitCount b q.1 hm c site A (canonicalSubperiodPairCellSplit b q.1 c q.2)

private theorem markPos_frozenEndpointRead (F : Finset Label) (p : Lift) (i : {i // i ∉ F}) :
    (frozenEndpointRead b F p).2 i = p.1.1.2 i.val := rfl

private theorem halfRecord_frozenEndpointRead (F : Finset Label) (p : Lift) :
    (frozenEndpointRead b F p).1.1.1.2 = p.1.2 := rfl

set_option maxHeartbeats 1700000 in
/-- The native hit count is a count of distinct original marks. Both
anchors and the phase-zero position agree with the original path. -/
theorem canonicalSubperiodPathCellHitCount_eq_card {m : ℕ} (hm : 0 < m) (site : Child m)
    (A : Set (Torus b.side)) (p : Paths) :
    canonicalSubperiodPathCellHitCount b hm site A p = (canonicalSubperiodPathHitLabels b hm site A p).card := by
  let F := p.1.2.val
  let s := p.2.2
  let z := p.2.1
  let D := subperiodSplitRecordedMarkSet b F s
  let l := (recordedFibreEquiv D).symm p.1.1.1
  let r := (recordedFibreEquiv D).symm p.1.1.2
  let left := canonicalRecordedAnchorRepresentative D l.1
  let right := canonicalRecordedAnchorRepresentative D r.1
  let L := CanonicalAvailableAnchors D left
  let en := canonicalFreeAssignmentPairNames D left right (l.2, r.2)
  let j : CanonicalSubperiodPairStratum b := ⟨⟨p.1.2, s⟩, l.1, r.1, en.1⟩
  let w := frozenEndpointRead b F z
  let x := canonicalSubperiodPairedPositionReadout b F left s l.2 w
  let c := canonicalSubperiodPairCellCode b j hm x
  have hLeft : l.2.val = p.1.1.1 :=
    (recordedFibreEquiv_val D l.1 l.2).symm.trans ((recordedFibreEquiv D).apply_symm_apply _)
  have hRight : r.2.val = p.1.1.2 :=
    (recordedFibreEquiv_val D r.1 r.2).symm.trans ((recordedFibreEquiv D).apply_symm_apply _)
  have hIn (i : CanonicalFreeMarks D) :
      canonicalSubperiodPhysicalPairAnchor b j x.1 (en.2 i) 0 =
        canonicalSubperiodSegmentAnchor p.1.1.1 p.1.1.2 z.1 i.val 0 := by
    have hAnchor := canonicalFreeAssignmentPairNames_incoming D left right l.2 r.2 i
    change (subperiodHalfAt w.1.1.1.2 0).1 (en.2 i).val =
      (subperiodHalfAt z.1.2 0).1 (p.1.1.1.symm i.val)
    rw [halfRecord_frozenEndpointRead, show (en.2 i).val = l.2.val.symm i.val from hAnchor, hLeft]
  have hOut (i : CanonicalFreeMarks D) :
      canonicalSubperiodPhysicalPairAnchor b j x.1 (en.2 i) 1 =
        canonicalSubperiodSegmentAnchor p.1.1.1 p.1.1.2 z.1 i.val 1 := by
    have hAnchor := canonicalFreeAssignmentPairNames_outgoing D left right l.2 r.2 i
    change (subperiodHalfAt w.1.1.1.2 1).1 (en.1 (en.2 i)).val =
      (subperiodHalfAt z.1.2 1).1 (p.1.1.2.symm i.val)
    rw [halfRecord_frozenEndpointRead, show (en.1 (en.2 i)).val = r.2.val.symm i.val from hAnchor, hRight]
  have hPos (i : CanonicalFreeMarks D) : x.2.2 (en.2 i) = z.1.1.2 i.val := by
    let n := canonicalFreeAssignmentAnchorNames D left l.2
    have hn : en.2 = n := rfl
    rw [hn]
    change w.2 ⟨(n.symm (n i)).val, _⟩ = _
    rw [markPos_frozenEndpointRead]
    exact congrArg (fun k : CanonicalFreeMarks D ↦ z.1.1.2 k.val) (n.symm_apply_apply i)
  let embed : c.1 ↪ Label :=
    ⟨fun a ↦ (en.2.symm a.val).val, fun _ _ h ↦ Subtype.ext
      (en.2.symm.injective (Subtype.ext h))⟩
  let H : Finset c.1 := Finset.univ.filter (fun a : c.1 ↦
    torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j x.1 a.val 0) = site ∧ x.2.2 a.val ∈ A)
  have hPhysical :
      canonicalSubperiodPathCellHitCount b hm site A p = (H.card : ℝ) := by
    change (∑ a : c.1, if torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j x.1 a.val 0) =
      site ∧ x.2.2 a.val ∈ A then (1 : ℝ) else 0) = _
    dsimp only [H]
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> norm_num
  have hMap : H.map embed = canonicalSubperiodPathHitLabels b hm site A p := by
    ext i
    constructor
    · intro hi
      obtain ⟨a, ha, he⟩ := Finset.mem_map.mp hi
      subst i
      let k := en.2.symm a.val
      have hk : en.2 k = a.val := en.2.apply_symm_apply _
      have hCompact : a.val ∈ canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) x.1 :=
        a.property
      have hHa := (Finset.mem_filter.mp ha).2
      change k.val ∈ canonicalSubperiodPathHitLabels b hm site A p
      rw [← hk, canonicalSubperiodPhysicalCompactPairs, Finset.mem_filter] at hCompact
      rw [← hk, hIn k, hPos k] at hHa
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.property,
        by simpa only [hIn k, hOut k] using hCompact.2, hHa.1, hHa.2⟩
    · intro hi
      obtain ⟨_, hFree, hCompact, hHome, hHit⟩ := Finset.mem_filter.mp hi
      let k : CanonicalFreeMarks D := ⟨i, hFree⟩
      have ha : en.2 k ∈ c.1 := by
        change en.2 k ∈ canonicalSubperiodPhysicalCompactPairs b j (torusMeshWidth b.side m) x.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [hIn k, hOut k] using hCompact
      let a : c.1 := ⟨en.2 k, ha⟩
      apply Finset.mem_map.mpr
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j x.1 (en.2 k) 0) =
          site ∧ x.2.2 (en.2 k) ∈ A
        rw [hIn k, hPos k]
        exact ⟨hHome, hHit⟩
      · exact congrArg Subtype.val (en.2.symm_apply_apply k)
  rw [hPhysical, ← hMap, Finset.card_map]


/-- Every native hit is a phase-zero mark in the same terminal region. -/
theorem canonicalSubperiodPathHitLabels_subset_local {m : ℕ} (hm : 0 < m) (site : Child m)
    (A : Set (Torus b.side)) (p : Paths) :
    canonicalSubperiodPathHitLabels b hm site A p ⊆ localCellLabels A p.2.1.1.1.2 := by
  intro i hi
  exact (mem_localCellLabels _ _ _).mpr (Finset.mem_filter.mp hi).2.2.2.2

theorem measurable_canonicalSubperiodPathHitLabels_card {m : ℕ} (hm : 0 < m) (site : Child m)
    {A : Set (Torus b.side)} (hA : MeasurableSet A) :
    Measurable (fun p ↦ (canonicalSubperiodPathHitLabels b hm site A p).card) := by
  apply measurable_openArmFinsetCount _
  intro i
  change MeasurableSet[⨅ j, (inferInstance : MeasurableSpace (CanonicalSubperiodPathSelectionFibre b j)).map
    (Sigma.mk j)] _
  rw [MeasurableSpace.measurableSet_iInf]
  intro j
  let I := Fin b.particles
  let F := j.2.val
  let D (s : RemainingArm F → Bool) := subperiodSplitRecordedMarkSet b F s
  let A₀ (z : CanonicalSubperiodPathSelectionFibre b j) (d : Fin 2) :=
    canonicalSubperiodSegmentAnchor j.1.1 j.1.2 z.1.1 i d
  have hA₀ (d : Fin 2) : Measurable (fun z ↦ A₀ z d) :=
    (measurable_pi_apply _).comp ((measurable_subperiodHalfAt d).fst.comp measurable_fst.fst.snd)
  have hDist := (continuous_torusDistance b.side).measurable.comp ((hA₀ 0).prodMk (hA₀ 1))
  have hHome := (measurable_torusRouteHome b.side hm).comp (hA₀ 0)
  have hFree : MeasurableSet {z : CanonicalSubperiodPathSelectionFibre b j | i ∉ D z.2} :=
    measurable_snd (MeasurableSet.of_discrete (s := {s : RemainingArm F → Bool | i ∉ D s}))
  change MeasurableSet {z : CanonicalSubperiodPathSelectionFibre b j |
    i ∈ Finset.univ.filter (fun i' ↦ i' ∉ D z.2 ∧
      torusDistance b.side (canonicalSubperiodSegmentAnchor j.1.1 j.1.2 z.1.1 i' 0)
        (canonicalSubperiodSegmentAnchor j.1.1 j.1.2 z.1.1 i' 1) ≤ torusMeshWidth b.side m ∧
      torusRouteHome b.side hm (canonicalSubperiodSegmentAnchor j.1.1 j.1.2 z.1.1 i' 0) = site ∧
        z.1.1.1.2 i' ∈ A)}
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofPred_and]
  exact hFree.inter ((measurableSet_le hDist measurable_const).inter
    ((measurableSet_eq_fun hHome measurable_const).inter
      (((measurable_pi_apply (i : I)).comp measurable_fst.fst.fst.snd) hA)))

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : CanonicalSubperiodLift b)

local notation "J" => CanonicalSubperiodFrozenStratum b

include fill in
set_option maxHeartbeats 1350000 in
/-- A short hit in a passing site has a native compact pair unless at
least one of its own two arms was recorded. The terminal frozen tag is
the actual physical freeze result. -/
theorem canonicalSubperiodShortUnrecorded_subset_pathHitLabels_ae
    {m : ℕ} (hm : 0 < m) (site : Child m) (hClearance : clearance ≤ torusMeshWidth b.side m)
    {A : Set (Torus b.side)} (hCore : A ⊆ torusTrimmedMeshCell b.side site (1 / 4))
    (P : Measure Paths) :
    let D := canonicalSubperiodFreezeData b r (torusMeshWidth b.side m) regularity clearance anchorCap visitorCap
    (∀ H : J → Lift → Prop, (∀ j, ∀ᵐ p ∂(canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
      {p | (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p = j.2.val},
      H j p) → ∀ᵐ p ∂P, H p.1 p.2.1) →
    ∀ᵐ p ∂P, D.SitePass (canonicalSubperiodFreezeSample b p.2.1) (torusMeshCenter b.side site) →
      ∀ i ∈ canonicalSubperiodShortTerminalMarks b D A p.2.1,
        ¬canonicalSubperiodPathSelectionLost b i p → i ∈ canonicalSubperiodPathHitLabels b hm site A p := by
  intro D hBranch
  let core := torusTrimmedMeshCell b.side site (1 / 4)
  let center := torusMeshCenter b.side site
  let test (j : J) := {p : Lift | (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p = j.2.val}
  let H (j : J) (p : Lift) :=
    p ∈ test j ∧ (D.SitePass (canonicalSubperiodFreezeSample b p) center →
      ∀ i ∈ canonicalSubperiodShortTerminalMarks b D core p,
        i ∉ (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p ∧
        canonicalSubperiodSegmentAnchor j.1.1 j.1.2 p.1 i 0 ∈ torusMeshCell b.side site ∧
        torusDistance b.side (canonicalSubperiodSegmentAnchor j.1.1 j.1.2 p.1 i 0)
          (canonicalSubperiodSegmentAnchor j.1.1 j.1.2 p.1 i 1) ≤ torusMeshWidth b.side m)
  have hH (j : J) : ∀ᵐ p ∂(canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
      (test j), H j p := by
    have hTest : MeasurableSet (test j) := (D.dynamicGeometry baseline).measurableSet_terminalSet_eq
      (Finset.mem_powerset.mp j.2.property) D.markPosition D.measurable_markPositions fill
    have hGeom := canonicalSubperiodShortMarks_survive_at_home_ae v l hr j.1.1 j.1.2 hm site regularity
      clearance hClearance anchorCap visitorCap baseline
    filter_upwards [ae_restrict_mem hTest, ae_restrict_of_ae hGeom] with p hp hg
    refine ⟨hp, fun hPass i hi ↦ ?_⟩
    obtain ⟨hSurv, _, hHome, _, hCompact⟩ := hg hPass i hi
    exact ⟨hSurv, hHome, hCompact⟩
  filter_upwards [hBranch H hH] with p hp
  intro hPass i hi hLost
  obtain ⟨hMark, hShort⟩ := Finset.mem_filter.mp hi
  have hHit : p.2.1.1.1.2 i ∈ A := (mem_localCellLabels _ _ _).mp hMark
  have hi' : i ∈ canonicalSubperiodShortTerminalMarks b D core p.2.1 :=
    Finset.mem_filter.mpr ⟨(mem_localCellLabels _ _ _).mpr (hCore hHit), hShort⟩
  obtain ⟨hSurv, hHome, hCompact⟩ := hp.2 hPass i hi'
  have hF : i ∉ p.1.2.val := by
    have he : (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p.2.1 = p.1.2.val := hp.1
    rwa [← he]
  have hFree : i ∉ subperiodSplitRecordedMarkSet b p.1.2.val p.2.2 := by
    intro h
    have hh := (mem_subperiodSplitRecordedMarkSet_iff_rootSide b i p.1.2.val hF p.2.2).mp h
    exact hLost ⟨hF, hh⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFree, hCompact,
    (torusRouteHome_eq_iff b.side hm _ site).mpr hHome, hHit⟩

end
end BoseEinstein
