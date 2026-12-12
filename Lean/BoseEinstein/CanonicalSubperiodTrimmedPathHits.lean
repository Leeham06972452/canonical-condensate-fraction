import BoseEinstein.CanonicalSubperiodTrimmedDiameter
import BoseEinstein.CanonicalSubperiodPathSelectionHits

/-! # A variable trim suffices for the actual terminal hit readout -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext OpenArmSubperiodFreezeData
open OAI.HardSphere.Wiener (Time)
open scoped ENNReal Classical

open private meshCoordinate meshCoordinate_projects norm_addCircle_coe_le_abs from BoseEinstein.TorusUniformMesh

noncomputable section

/-- Every point in a nonnegatively trimmed cell is within one full side
of its midpoint, including across the periodic seam. -/
theorem torusDistance_meshCenter_le_of_mem_trimmed (L : SideLength) {m : ℕ} (hm : 0 < m)
    (site : Child m) {w : ℝ} (hw : 0 ≤ w) {x : Torus L} (hx : x ∈ torusTrimmedMeshCell L site w) :
    torusDistance L (torusMeshCenter L site) x ≤ torusMeshWidth L m := by
  let R := torusMeshWidth L m
  have hR : 0 ≤ R := (div_pos L.property (Nat.cast_pos.mpr hm)).le
  have hCoord (j : Fin 3) : dist (torusMeshCenter L site j) (x j) ≤ R / 2 := by
    let u := R * ((site j).val + (1 / 2 : ℝ))
    let v := meshCoordinate L (x j)
    have hv := Set.mem_univ_pi.mp hx j
    change v ∈ Ioc (R * ((site j).val + w)) (R * ((site j).val + 1 - w)) at hv
    have hAbs : |u - v| ≤ R / 2 := by
      apply abs_le.mpr
      dsimp only [u]
      constructor <;> nlinarith only [hv.1, hv.2, mul_nonneg hR hw]
    rw [dist_eq_norm, ← meshCoordinate_projects L (x j)]
    change ‖(u : AddCircle L.val) - (v : AddCircle L.val)‖ ≤ R / 2
    rw [← AddCircle.coe_sub]
    exact (norm_addCircle_coe_le_abs L _).trans hAbs
  unfold torusDistance
  calc
    _ ≤ Real.sqrt (∑ _j : Fin 3, (R / 2) ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ dist_nonneg (hCoord j) 2)
    _ ≤ Real.sqrt (R ^ 2) := by
      apply Real.sqrt_le_sqrt
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      nlinarith only [sq_nonneg R]
    _ = _ := Real.sqrt_sq hR

variable (b : Box) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)

local notation "Lift" => CanonicalSubperiodArmArray b
local notation "J" => CanonicalSubperiodFrozenStratum b
local notation "Paths" => CanonicalSubperiodPathSelectionSample b

set_option maxHeartbeats 1300000 in
/-- At a passing site, a mark in a variably trimmed terminal region
survives freezing and its short lifted arms give two anchors in the same
home cell, with a compact pair. -/
theorem canonicalSubperiodShortTerminalMarksAt_survive_at_home_ae
    (τ σ : Equiv.Perm (Fin b.particles)) {m : ℕ} (hm : 0 < m) (site : Child m)
    (hClearance : clearance ≤ torusMeshWidth b.side m)
    {w : ℝ} (hw : 0 < w) {Q : Set (Torus b.side)} (hCore : Q ⊆ torusTrimmedMeshCell b.side site w) :
    let R := torusMeshWidth b.side m
    let a := subperiodTerminalTrimDiameter R w
    let D := canonicalSubperiodFreezeData b r R regularity clearance anchorCap visitorCap
    ∀ᵐ p ∂canonicalSubperiodLiftedBranchMeasure b v l hr τ σ,
      D.SitePass (canonicalSubperiodFreezeSample b p) (torusMeshCenter b.side site) →
      ∀ i ∈ canonicalSubperiodShortTerminalMarksAt b r a Q p,
        i ∉ (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p ∧
        (∀ d, torusDistance b.side (p.1.1.2 i) (canonicalSubperiodSegmentAnchor τ σ p.1 i d) ≤ a) ∧
        canonicalSubperiodSegmentAnchor τ σ p.1 i 0 ∈ torusMeshCell b.side site ∧
        canonicalSubperiodSegmentAnchor τ σ p.1 i 1 ∈ torusMeshCell b.side site ∧
        torusDistance b.side (canonicalSubperiodSegmentAnchor τ σ p.1 i 0)
          (canonicalSubperiodSegmentAnchor τ σ p.1 i 1) ≤ R := by
  intro R a D
  have hAC : canonicalSubperiodLiftedBranchMeasure b v l hr τ σ ≪
      (subperiodOuterRecordLaw b l) ⊗ₘ openArmProductKernel (canonicalSubperiodLiftKernel b hr τ σ) :=
    withDensity_absolutelyContinuous _ _
  filter_upwards [canonicalSubperiodRecordFits_ae b hr τ σ R regularity clearance anchorCap visitorCap _ _ hAC]
    with p hFits
  intro hPass i hi
  obtain ⟨hMark, hShort⟩ := Finset.mem_filter.mp hi
  have hx := hCore ((mem_localCellLabels Q p.1.1.2 i).mp hMark)
  have hR : 0 < R := div_pos b.side.property (Nat.cast_pos.mpr hm)
  let sample := canonicalSubperiodFreezeSample b p
  have hArm (d : Fin 2) (s u : Time) :
      openArmLiftedNorm (D.armPath sample (i, d) s - D.armPath sample (i, d) u) ≤ a :=
    le_of_not_gt fun h ↦ hShort d ⟨s, u, h⟩
  have hFreezeShort : D.shortArmPair sample i :=
    fun d s u ↦ (hArm d s u).trans (min_le_left _ _)
  have hEnds (d : Fin 2) : torusDistance b.side (p.1.1.2 i) (canonicalSubperiodSegmentAnchor τ σ p.1 i d) ≤ a := by
    have hConf : (pinSample sample (i, d)).2.2 ∈ openArmConfined D.duration
        (pinSample sample (i, d)).1 (pinSample sample (i, d)).2.1 a := by
      intro s
      have hs := hArm d s 0
      rwa [D.armPath_zero hFits] at hs
    have hEnd := torusDistance_projected_leg_le_of_confined b.side hConf 1
    change torusDistance b.side (openArmPhysicalAnchor b.side (sample.2 i d).1)
      (localTorusPositionProject b.side (D.armPath sample (i, d) 1)) ≤ a at hEnd
    rw [D.armPath_one hFits, hFits.endpoint i d, hFits.anchor i d, torusDistance_comm] at hEnd
    exact hEnd
  have hMargin : a < w * R := (min_le_right _ _).trans_lt (by nlinarith only [mul_pos hw hR])
  have hHome (d : Fin 2) : canonicalSubperiodSegmentAnchor τ σ p.1 i d ∈ torusMeshCell b.side site :=
    mem_torusMeshCell_of_mem_trimmed_of_distance_lt b.side hm site hx ((hEnds d).trans_lt hMargin)
  have hCompact : torusDistance b.side (canonicalSubperiodSegmentAnchor τ σ p.1 i 0)
      (canonicalSubperiodSegmentAnchor τ σ p.1 i 1) ≤ R := by
    have h₀ := (hEnds 0).trans (min_le_left (R / 8) (w * R / 2))
    have h₁ := (hEnds 1).trans (min_le_left (R / 8) (w * R / 2))
    rw [torusDistance_comm] at h₀
    linarith only [h₀, h₁, hR, torusDistance_triangle b.side
      (canonicalSubperiodSegmentAnchor τ σ p.1 i 0) (p.1.1.2 i)
      (canonicalSubperiodSegmentAnchor τ σ p.1 i 1)]
  have hSurvives : i ∉ (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p :=
    D.not_mem_final_of_sitePass baseline hFits hr hR hClearance hPass Finset.univ
      (fun _ ↦ torusDistance_meshCenter_le_of_mem_trimmed b.side hm site hw.le hx) hFreezeShort
  exact ⟨hSurvives, hEnds, hHome 0, hHome 1, hCompact⟩

variable (fill : CanonicalSubperiodLift b)

include fill in
set_option maxHeartbeats 1300000 in
/-- A variably trimmed short hit is a native hit whenever the physical
site passes and neither arm is recorded. -/
theorem canonicalSubperiodTrimmedShortUnrecorded_subset_pathHitLabels_ae
    {m : ℕ} (hm : 0 < m) (site : Child m) (hClearance : clearance ≤ torusMeshWidth b.side m)
    {w : ℝ} (hw : 0 < w) {Q : Set (Torus b.side)} (hCore : Q ⊆ torusTrimmedMeshCell b.side site w)
    (P : Measure Paths) :
    let R := torusMeshWidth b.side m
    let a := subperiodTerminalTrimDiameter R w
    let D := canonicalSubperiodFreezeData b r R regularity clearance anchorCap visitorCap
    (∀ H : J → Lift → Prop, (∀ j, ∀ᵐ p ∂(canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
      {p | (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p = j.2.val},
      H j p) → ∀ᵐ p ∂P, H p.1 p.2.1) →
    ∀ᵐ p ∂P, D.SitePass (canonicalSubperiodFreezeSample b p.2.1) (torusMeshCenter b.side site) →
      ∀ i ∈ canonicalSubperiodShortTerminalMarksAt b r a Q p.2.1,
        ¬canonicalSubperiodPathSelectionLost b i p → i ∈ canonicalSubperiodPathHitLabels b hm site Q p := by
  intro R a D hBranch
  let center := torusMeshCenter b.side site
  let test (j : J) := {p : Lift | (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p = j.2.val}
  let H (j : J) (p : Lift) :=
    p ∈ test j ∧ (D.SitePass (canonicalSubperiodFreezeSample b p) center →
      ∀ i ∈ canonicalSubperiodShortTerminalMarksAt b r a Q p,
        i ∉ (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p ∧
        canonicalSubperiodSegmentAnchor j.1.1 j.1.2 p.1 i 0 ∈ torusMeshCell b.side site ∧
        torusDistance b.side (canonicalSubperiodSegmentAnchor j.1.1 j.1.2 p.1 i 0)
          (canonicalSubperiodSegmentAnchor j.1.1 j.1.2 p.1 i 1) ≤ R)
  have hH (j : J) : ∀ᵐ p ∂(canonicalSubperiodLiftedBranchMeasure b v l hr j.1.1 j.1.2).restrict
      (test j), H j p := by
    have hTest : MeasurableSet (test j) := (D.dynamicGeometry baseline).measurableSet_terminalSet_eq
      (Finset.mem_powerset.mp j.2.property) D.markPosition D.measurable_markPositions fill
    have hGeom := canonicalSubperiodShortTerminalMarksAt_survive_at_home_ae b v l hr regularity
      clearance anchorCap visitorCap baseline j.1.1 j.1.2 hm site hClearance hw hCore
    filter_upwards [ae_restrict_mem hTest, ae_restrict_of_ae hGeom] with p hp hg
    exact ⟨hp, fun hPass i hi ↦ ⟨(hg hPass i hi).1, (hg hPass i hi).2.2.1, (hg hPass i hi).2.2.2.2⟩⟩
  filter_upwards [hBranch H hH] with p hp
  intro hPass i hi hLost
  have hHit : p.2.1.1.1.2 i ∈ Q := (mem_localCellLabels _ _ _).mp (Finset.mem_filter.mp hi).1
  obtain ⟨hSurv, hHome, hCompact⟩ := hp.2 hPass i hi
  have hF : i ∉ p.1.2.val := by
    have he : (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p.2.1 = p.1.2.val := hp.1
    rwa [← he]
  have hFree : i ∉ subperiodSplitRecordedMarkSet b p.1.2.val p.2.2 := by
    intro h
    exact hLost ⟨hF, (mem_subperiodSplitRecordedMarkSet_iff_rootSide b i p.1.2.val hF p.2.2).mp h⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFree, hCompact,
    (torusRouteHome_eq_iff b.side hm _ site).mpr hHome, hHit⟩

end
end BoseEinstein
