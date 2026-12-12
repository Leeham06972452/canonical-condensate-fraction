import BoseEinstein.CanonicalWholePeriodEligibleDiameter
import BoseEinstein.DeletionTransportGoodSiteCoverage
import BoseEinstein.OpenArmCanonicalSubperiodFreezeLoss
import BoseEinstein.VacancyMeshGeometry

/-! # Short canonical segments and the homes of retained pairs -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting MarkedSegment OpenArmSubperiodFreezeData
open OAI.HardSphere.Wiener (Time)
open private wholePeriodPieceFromHalves from BoseEinstein.CanonicalWholePeriodEligibleDiameter
open private meshCoordinate meshCoordinate_projects norm_addCircle_coe_le_abs from BoseEinstein.TorusUniformMesh
open scoped Classical

noncomputable section

variable {b : Box}

/-- The incoming and outgoing midpoint anchors of the odd-period segment
in the original closed loop. `true` denotes the incoming arm. -/
def canonicalWholePeriodSegmentAnchor (p : CanonicalLoopSample b) (k : ℕ)
    (i : Fin b.particles) (incoming : Bool) : Torus b.side :=
  p.2.1.1 (wholeCut p.1 k i (if incoming then 0 else 2 * halfPieces k)).2

set_option maxHeartbeats 600000 in
private theorem wholePeriodSegmentAnchorDistances (T : Temperature) (k : ℕ)
    (p : CanonicalLoopSample b) (i : Fin b.particles) (R : ℝ)
    (h₀ : pathEndpoints b (canonicalLoopHalfPath b T false p) = (p.2.1.1, p.2.1.2))
    (h₁ : pathEndpoints b (canonicalLoopHalfPath b T true p) =
      (p.2.1.1, relabelConfiguration b p.1 p.2.1.2))
    (hShort : ¬ canonicalWholePeriodDiameterFail b T k R i p) :
    torusDistance b.side (canonicalPhaseZeroPosition b i p) (canonicalWholePeriodSegmentAnchor p k i true) ≤ R ∧
    torusDistance b.side (canonicalPhaseZeroPosition b i p) (canonicalWholePeriodSegmentAnchor p k i false) ≤ R ∧
    torusDistance b.side (canonicalWholePeriodSegmentAnchor p k i true)
      (canonicalWholePeriodSegmentAnchor p k i false) ≤ R := by
  let N := halfPieces k
  have hN : 0 < N := by dsimp [N, halfPieces]; omega
  let first : Fin (2 * N) := ⟨0, by omega⟩
  let center : Fin (2 * N) := ⟨N, by omega⟩
  let last : Fin (2 * N) := ⟨2 * N - 1, by omega⟩
  let point := fun n t ↦ wholePeriodPieceFromHalves b p.1 k i n t (fun a ↦ canonicalLoopHalfPath b T a p)
  have hFirst : point first 0 = canonicalWholePeriodSegmentAnchor p k i true := by
    change canonicalLoopHalfPath b T true p 0 (wholeCut p.1 k i 0).2 = _
    exact congrFun (congrArg Prod.fst h₁) _
  have hCenter : point center 1 = canonicalPhaseZeroPosition b i p := by
    simp only [point, wholePeriodPieceFromHalves, center, N, wholePeriodPieceSlot_center, Bool.not_true]
    exact congrFun (congrArg Prod.snd h₀) _
  have hTag : (wholeCut p.1 k i (2 * N - 1)).1 ≠ 0 := by
    change (2 * N - 1) % 2 ≠ 0
    omega
  have hLastLabel : (wholeCut p.1 k i (2 * N - 1)).2 = (wholeCut p.1 k i (2 * N)).2 := by
    have hNext := nextHalfCut_wholeCut p.1 k i (2 * N - 1)
    rw [show 2 * N - 1 + 1 = 2 * N by omega] at hNext
    simpa only [nextHalfCut, ite_eq_right hTag] using congrArg Prod.snd hNext
  have hLast : point last 0 = canonicalWholePeriodSegmentAnchor p k i false := by
    have hSlot : (wholePeriodPieceSlot p.1 k i (2 * N - 1)).1 = true := decide_eq_true hTag
    change canonicalLoopHalfPath b T (!(wholePeriodPieceSlot p.1 k i (2 * N - 1)).1) p 0
      (wholeCut p.1 k i (2 * N - 1)).2 = p.2.1.1 (wholeCut p.1 k i (2 * N)).2
    rw [hSlot, Bool.not_true]
    exact (congrFun (congrArg Prod.fst h₀) _).trans (congrArg p.2.1.1 hLastLabel)
  have hDist (n n' : Fin (2 * N)) (s t : Time) : torusDistance b.side (point n s) (point n' t) ≤ R :=
    le_of_not_gt fun h ↦ hShort ⟨n, n', s, t, h⟩
  exact ⟨by rw [← hCenter, ← hFirst]; exact hDist center first 1 0,
    by rw [← hCenter, ← hLast]; exact hDist center last 1 0,
    by rw [← hFirst, ← hLast]; exact hDist first last 0 0⟩

/-- The short eligible marks counted by the canonical whole-period law
have both anchors in the home mesh cell, with mutual distance at most
the short-segment cutoff. -/
theorem canonicalWholePeriodShortEligible_anchors_mem_home_ae (v : Interaction) (T : Temperature)
    (α : Icc (0 : ℝ) 1) {m : ℕ} (hm : 0 < m) (site : Child m) (Q k : ℕ) :
    ∀ᵐ p ∂canonicalMarkedLoopMeasure b v T α,
      ∀ i ∈ canonicalTerminalShortDiameterEligibleLabels b T (torusTrimmedMeshCell b.side site (1 / 4))
        Q k (torusMeshWidth b.side m / 8) p,
        canonicalWholePeriodSegmentAnchor p.1 k i true ∈ torusMeshCell b.side site ∧
        canonicalWholePeriodSegmentAnchor p.1 k i false ∈ torusMeshCell b.side site ∧
        torusDistance b.side (canonicalWholePeriodSegmentAnchor p.1 k i true)
          (canonicalWholePeriodSegmentAnchor p.1 k i false) ≤ torusMeshWidth b.side m / 8 := by
  let ν : Measure (Fin b.particles → Bool) := MarkedSegment.markLaw α
  have hEnd (d : Bool) := (Measure.quasiMeasurePreserving_fst (ν := ν)).ae
    (canonicalLoopHalfPath_endpoints_ae b v T d)
  filter_upwards [hEnd false, hEnd true] with p h₀ h₁
  intro i hi
  obtain ⟨hEligible, hShort⟩ := Finset.mem_filter.mp hi
  have hCore : canonicalPhaseZeroPosition b i p.1 ∈ torusTrimmedMeshCell b.side site (1 / 4) :=
    ((Finset.mem_filter.mp ((mem_eligibleCenters.mp hEligible).1)).2).1
  obtain ⟨hIn, hOut, hAnchors⟩ := wholePeriodSegmentAnchorDistances T k p.1 i _ h₀ h₁ hShort
  obtain ⟨hHomeIn, hHomeOut, _⟩ := deletionShortPair_anchors_mem_home b.side hm site hCore hIn hOut
  exact ⟨hHomeIn, hHomeOut, hAnchors⟩

/-- The midpoint of a fine cell is within one mesh width of its central
half-cell, including for cells adjacent to the periodic seam. -/
theorem torusDistance_meshCenter_le_of_mem_centralHalf (L : SideLength) {m : ℕ} (hm : 0 < m)
    (site : Child m) {x : Torus L} (hx : x ∈ torusTrimmedMeshCell L site (1 / 4)) :
    torusDistance L (torusMeshCenter L site) x ≤ torusMeshWidth L m := by
  let r := torusMeshWidth L m
  have hr : 0 ≤ r := (div_pos L.property (Nat.cast_pos.mpr hm)).le
  have hCoord (j : Fin 3) : dist (torusMeshCenter L site j) (x j) ≤ r / 4 := by
    let u := r * ((site j).val + (1 / 2 : ℝ))
    let v := meshCoordinate L (x j)
    have hv := Set.mem_univ_pi.mp hx j
    change v ∈ Ioc (r * ((site j).val + (1 / 4 : ℝ))) (r * ((site j).val + 1 - (1 / 4 : ℝ))) at hv
    have hAbs : |u - v| ≤ r / 4 := by
      apply abs_le.mpr
      dsimp only [u]
      constructor <;> linarith only [hv.1, hv.2]
    rw [dist_eq_norm, ← meshCoordinate_projects L (x j)]
    change ‖(u : AddCircle L.val) - (v : AddCircle L.val)‖ ≤ r / 4
    rw [← AddCircle.coe_sub]
    exact (norm_addCircle_coe_le_abs L _).trans hAbs
  unfold torusDistance
  calc
    _ ≤ Real.sqrt (∑ _j : Fin 3, (r / 4) ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ dist_nonneg (hCoord j) 2)
    _ ≤ Real.sqrt (r ^ 2) := by
      apply Real.sqrt_le_sqrt
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      nlinarith only [sq_nonneg r]
    _ = _ := Real.sqrt_sq hr

/-- Read the genuine observed anchor of one of the two arms at a closed
phase-zero mark. -/
def canonicalSubperiodSegmentAnchor (τ σ : Equiv.Perm (Fin b.particles))
    (z : SubperiodOuterRecord b) (i : Fin b.particles) (d : Fin 2) : Torus b.side :=
  (subperiodHalfAt z.2 d).1 ((subperiodCanonicalAssignment τ σ d).symm i)

set_option synthInstance.maxSize 512 in
/-- On each exact subperiod branch, a short mark in the central half of a
fine site has both anchors in that site, and it survives the physical
freezing protocol whenever the site passes the local tests. -/
theorem canonicalSubperiodShortMarks_survive_at_home_ae (v : Interaction) (l : ℝ)
    {t : ℝ} (ht : 0 < t) (τ σ : Equiv.Perm (Fin b.particles)) {m : ℕ} (hm : 0 < m)
    (site : Child m) (regularity clearance : ℝ) (hClearance : clearance ≤ torusMeshWidth b.side m)
    (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side) :
    let D := canonicalSubperiodFreezeData b t (torusMeshWidth b.side m) regularity clearance anchorCap visitorCap
    let core := torusTrimmedMeshCell b.side site (1 / 4)
    ∀ᵐ p ∂canonicalSubperiodLiftedBranchMeasure b v l ht τ σ,
      D.SitePass (canonicalSubperiodFreezeSample b p) (torusMeshCenter b.side site) →
      ∀ i ∈ canonicalSubperiodShortTerminalMarks b D core p,
        i ∉ (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p ∧
        (∀ d, torusDistance b.side (p.1.1.2 i) (canonicalSubperiodSegmentAnchor τ σ p.1 i d) ≤
          torusMeshWidth b.side m / 8) ∧
        canonicalSubperiodSegmentAnchor τ σ p.1 i 0 ∈ torusMeshCell b.side site ∧
        canonicalSubperiodSegmentAnchor τ σ p.1 i 1 ∈ torusMeshCell b.side site ∧
        torusDistance b.side (canonicalSubperiodSegmentAnchor τ σ p.1 i 0)
          (canonicalSubperiodSegmentAnchor τ σ p.1 i 1) ≤ torusMeshWidth b.side m := by
  intro D core
  have hAC : canonicalSubperiodLiftedBranchMeasure b v l ht τ σ ≪
      (subperiodOuterRecordLaw b l) ⊗ₘ openArmProductKernel (canonicalSubperiodLiftKernel b ht τ σ) :=
    withDensity_absolutelyContinuous _ _
  filter_upwards [canonicalSubperiodRecordFits_ae b ht τ σ (torusMeshWidth b.side m)
    regularity clearance anchorCap visitorCap _ _ hAC] with p hFits
  intro hPass i hi
  let sample := canonicalSubperiodFreezeSample b p
  obtain ⟨hiCore, hShort⟩ := Finset.mem_filter.mp hi
  have hx : p.1.1.2 i ∈ core := (mem_localCellLabels core p.1.1.2 i).mp hiCore
  have hr : 0 < D.r := div_pos b.side.property (Nat.cast_pos.mpr hm)
  have hEnds (d : Fin 2) : torusDistance b.side (p.1.1.2 i) (canonicalSubperiodSegmentAnchor τ σ p.1 i d) ≤
      torusMeshWidth b.side m / 8 := by
    have hConf : (pinSample sample (i, d)).2.2 ∈ openArmConfined D.duration
        (pinSample sample (i, d)).1 (pinSample sample (i, d)).2.1 (D.r / 8) := by
      intro q
      have hq := hShort d q 0
      rwa [D.armPath_zero hFits] at hq
    have hEnd := torusDistance_projected_leg_le_of_confined b.side hConf 1
    change torusDistance b.side (openArmPhysicalAnchor b.side (sample.2 i d).1)
      (localTorusPositionProject b.side (D.armPath sample (i, d) 1)) ≤ D.r / 8 at hEnd
    rw [D.armPath_one hFits, hFits.endpoint i d, hFits.anchor i d, torusDistance_comm] at hEnd
    exact hEnd
  have hSurvives : i ∉ (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p := by
    exact D.not_mem_final_of_sitePass baseline hFits ht hr hClearance hPass Finset.univ
      (fun _ ↦ torusDistance_meshCenter_le_of_mem_centralHalf b.side hm site hx) hShort
  exact ⟨hSurvives, hEnds, deletionShortPair_anchors_mem_home b.side hm site hx (hEnds 0) (hEnds 1)⟩

set_option synthInstance.maxSize 512 in
/-- At a passing subperiod site with enough short marks, a deficit in
the actual survivor count after recording arms identifies a recorded
arm of one of the site's short marks. -/
theorem canonicalSubperiodShortMarks_bad_imp_selectedArm_ae (v : Interaction) (l : ℝ)
    {t : ℝ} (ht : 0 < t) (τ σ : Equiv.Perm (Fin b.particles)) {m : ℕ} (hm : 0 < m)
    (site : Child m) (regularity clearance : ℝ) (hClearance : clearance ≤ torusMeshWidth b.side m)
    (anchorCap visitorCap : ℕ)
    (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side) :
    let D := canonicalSubperiodFreezeData b t (torusMeshWidth b.side m) regularity clearance anchorCap visitorCap
    let core := torusTrimmedMeshCell b.side site (1 / 4)
    ∀ᵐ p ∂canonicalSubperiodLiftedBranchMeasure b v l ht τ σ,
      D.SitePass (canonicalSubperiodFreezeSample b p) (torusMeshCenter b.side site) →
      let C := canonicalSubperiodShortTerminalMarks b D core p
      let before := Finset.univ \ (D.dynamicGeometry baseline).terminalSet Finset.univ D.markPosition p
      ∀ (selected : Fin b.particles × Fin 2 → Bool) (K : ℝ), K ≤ (C.card : ℝ) →
        ((deletionRetainedSiteLabels b.side site (deletionFreePairsAfter before Prod.fst selected)
          (Equiv.refl _) (fun i ↦ canonicalSubperiodSegmentAnchor τ σ p.1 i 0)
          (fun i ↦ canonicalSubperiodSegmentAnchor τ σ p.1 i 1) (torusMeshWidth b.side m)).card : ℝ) < K →
        ∃ a, a.1 ∈ C ∧ selected a = true := by
  intro D core
  filter_upwards [canonicalSubperiodShortMarks_survive_at_home_ae v l ht τ σ hm site regularity clearance
    hClearance anchorCap visitorCap baseline] with p hHomes
  intro hPass C before selected K hSize hBad
  refine deletionRetainedSite_bad_imp_selectedArm b.side hm site before C (Equiv.refl _)
    (fun i ↦ canonicalSubperiodSegmentAnchor τ σ p.1 i 0)
    (fun i ↦ canonicalSubperiodSegmentAnchor τ σ p.1 i 1) p.1.1.2 Prod.fst selected hSize
    (fun i hi ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (hHomes hPass i hi).1⟩) ?_ hBad
  intro i hi
  have hCore := (mem_localCellLabels core p.1.1.2 i).mp (Finset.mem_filter.mp hi).1
  have hEnds := (hHomes hPass i hi).2.1
  exact ⟨hCore, hEnds 0, hEnds 1⟩

end
end BoseEinstein
