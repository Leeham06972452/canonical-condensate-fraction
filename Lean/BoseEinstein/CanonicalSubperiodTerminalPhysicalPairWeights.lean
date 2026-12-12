import BoseEinstein.CanonicalSubperiodTerminalGlobalPairMeasure
import BoseEinstein.CanonicalSubperiodPairCellEnvironment

/-! # Actual terminal unary weights on the measured physical cells -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set GoodSiteRouting OpenArmFreezeContext
open scoped ENNReal Classical

open private namedBath_anchorArray from BoseEinstein.CanonicalSubperiodTerminalPairNameUnary

noncomputable section

variable (b : Box) (j : CanonicalSubperiodPairStratum b)

local notation "F" => Subtype.val (Sigma.fst (Sigma.fst j))
local notation "s" => Sigma.snd (Sigma.fst j)
local notation "D" => subperiodSplitRecordedMarkSet b F s
local notation "τ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd j))
local notation "σ" => canonicalRecordedAnchorRepresentative D (Sigma.fst (Sigma.snd (Sigma.snd j)))
local notation "π" => Sigma.snd (Sigma.snd (Sigma.snd j))
local notation "Anchor" => CanonicalSubperiodPairAnchor b j
local notation "Names" => (CanonicalFreeMarks D ≃ Anchor)
local notation "Pos" => Torus b.side
local notation "Paired" => CanonicalSubperiodPairFibre b j
local notation "Assignments" => canonicalFreeAssignmentPairNames D τ σ
local notation "tag[" n "," a "]" => canonicalSubperiodPairNamedTag b F s τ σ π n a
local notation "named[" n "," a "]" => canonicalSubperiodPairNamedAssignment b F s τ σ π n a
local notation "bath[" n "," a "," p "]" => canonicalSubperiodPairNamedBath b F s τ σ π n a p

set_option maxHeartbeats 1100000 in
/-- The split terminal anchor in any named readout is precisely the
anchor of the same physical pair in the native cell environment. -/
theorem canonicalSubperiodPairNamedAnchor_eq_physical (n : Names) (a : Anchor) (p : Paired) (d : Fin 2) :
    subperiodTerminalPairAnchor tag[n, a] bath[n, a, p] named[n, a] d =
      canonicalSubperiodPhysicalPairAnchor b j p.1 a d := by
  let ac := (Assignments).symm (π, n)
  have he : (Assignments) ac = (π, n) := (Assignments).apply_symm_apply _
  have hLeft : ac.1.val.symm (n.symm a).val = a.val := by
    have h := canonicalFreeAssignmentPairNames_incoming D τ σ ac.1 ac.2 (n.symm a)
    exact h.symm.trans (congrArg (fun x : _ × Names ↦ (x.2 (n.symm a)).val) he |>.trans
      (congrArg Subtype.val (n.apply_symm_apply a)))
  have hRight : ac.2.val.symm (n.symm a).val = (π a).val := by
    have h := canonicalFreeAssignmentPairNames_outgoing D τ σ ac.1 ac.2 (n.symm a)
    exact h.symm.trans (congrArg (fun x : (Anchor ≃ CanonicalAvailableAnchors D σ) × Names ↦
      (x.1 (x.2 (n.symm a))).val) he |>.trans (congrArg (fun k : Anchor ↦ (π k).val) (n.apply_symm_apply a)))
  change (subperiodHalfAt (subperiodTerminalSplitRecord tag[n, a] bath[n, a, p]).1.2 d).1
    ((subperiodCanonicalAssignment ac.1.val ac.2.val d).symm (n.symm a).val) =
    (subperiodHalfAt p.1.1.1.2 d).1 (if d = 0 then a.val else (π a).val)
  rw [namedBath_anchorArray b F s τ σ π n a p]
  fin_cases d
  · change (subperiodHalfAt p.1.1.1.2 0).1 (ac.1.val.symm (n.symm a).val) =
      (subperiodHalfAt p.1.1.1.2 0).1 (if (0 : Fin 2) = 0 then a.val else (π a).val)
    rw [ite_eq_left rfl, hLeft]
  · change (subperiodHalfAt p.1.1.1.2 1).1 (ac.2.val.symm (n.symm a).val) =
      (subperiodHalfAt p.1.1.1.2 1).1 (if (1 : Fin 2) = 0 then a.val else (π a).val)
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hRight]

/-- The actual home-site assignment test is the conjunction of native
compact-pair eligibility and the incoming home cell. -/
theorem canonicalSubperiodPairNamedAtSite_iff_physical (n : Names) (a : Anchor) (p : Paired)
    {m : ℕ} (hm : 0 < m) (site : Child m) :
    subperiodTerminalAssignmentAtSite tag[n, a] site bath[n, a, p] named[n, a] ↔
      torusRouteHome b.side hm (canonicalSubperiodPhysicalPairAnchor b j p.1 a 0) = site ∧
        a ∈ (canonicalSubperiodPairCellCode b j hm p).1 := by
  unfold subperiodTerminalAssignmentAtSite
  rw [canonicalSubperiodPairNamedAnchor_eq_physical b j n a p 0,
    canonicalSubperiodPairNamedAnchor_eq_physical b j n a p 1, torusRouteHome_eq_iff]
  simp only [canonicalSubperiodPairCellCode, canonicalSubperiodPhysicalCompactPairs, Finset.mem_filter,
    Finset.mem_univ, true_and]


local instance physicalPairWeightsEquivMeasurableSpace {A B : Type} : MeasurableSpace (A ≃ B) := ⊤
local instance physicalPairWeightsEquivMeasurableSingleton {A B : Type} :
    MeasurableSingletonClass (A ≃ B) := ⟨fun _ ↦ trivial⟩

variable (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "ν[" q "]" => canonicalSubperiodPairFibreMeasure b v l hr radius regularity clearance
  anchorCap visitorCap baseline fill q j
local notation "initial" => canonicalRepresentativeFreeAnchors D τ
local notation "weight" => canonicalSubperiodPairTerminalUnaryWeight b F s τ σ v hr radius regularity clearance
  anchorCap visitorCap baseline fill
local notation "nameLaw" => (Fintype.card Names : ℝ≥0∞)⁻¹ • (Measure.count : Measure Names)

/-- The actual physical deletion terms within one measured compact-set and
outside-cell stratum, with independently uniform original names. -/
def canonicalSubperiodPairTerminalCellOrbitMeasure (q : ℝ) {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (site : Child m) (denom : ℝ) (Q : Set Pos) :
    Measure (SubperiodRemainder b) :=
  let A : Set Paired := {p | canonicalSubperiodPairCellCode b j hm p = c}
  ∑ a : c.1,
    ((nameLaw).prod (((ν[q]).restrict A).withDensity
      (weight π initial a.val site (torusMeshWidth b.side m) denom Q))).map
        (fun p ↦ canonicalSubperiodPairNamedErase b F s τ σ π p.1 a.val p.2)

private theorem refinedPairMass_eq_fixedPairMass (hl : 0 < l) (q : ℝ) :
    ν[q] = canonicalSubperiodFixedPairEndpointLaw b F τ σ s v l hr radius regularity clearance
      anchorCap visitorCap baseline fill q π initial := by
  let n := canonicalFreeAssignmentAnchorNames D τ (Subtype.mk τ (fun _ _ ↦ rfl))
  let ac := (Assignments).symm (π, n)
  let ac' := (Assignments).symm (π, initial)
  have h : ((Assignments) ac).1 = ((Assignments) ac').1 := by
    simp only [ac, ac', Equiv.apply_symm_apply]
  exact map_canonicalSubperiodClosedSelectionSummand_eq_of_fixedPairing b F τ σ s v l hr radius regularity
    clearance anchorCap visitorCap baseline fill hl q ac.1 ac'.1 ac.2 ac'.2 h

private theorem restrict_pairFibre_sites_sum (q : ℝ) {m : ℕ} (hm : 0 < m) :
    (ν[q]) = ∑ c : CanonicalSubperiodPairCellCode b j m,
      (ν[q]).restrict {p | canonicalSubperiodPairCellCode b j hm p = c} := by
  let A (c : CanonicalSubperiodPairCellCode b j m) : Set Paired :=
    {p | canonicalSubperiodPairCellCode b j hm p = c}
  have hCov : (⋃ c, A c) = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨canonicalSubperiodPairCellCode b j hm p, rfl⟩
  have hd : Pairwise (fun c c' ↦ Disjoint (A c) (A c')) :=
    fun _ _ h ↦ disjoint_left.mpr fun _ he he' ↦ h (he.symm.trans he')
  calc
    _ = (ν[q]).restrict (⋃ c, A c) := by rw [hCov, Measure.restrict_univ]
    _ = _ := by rw [Measure.restrict_iUnion hd (measurableSet_canonicalSubperiodPairCellCode_eq b j hm),
      Measure.sum_fintype]

private theorem pairTerminalCellWeight_ae_zero (q : ℝ) {m : ℕ} (hm : 0 < m)
    (c : CanonicalSubperiodPairCellCode b j m) (a : Anchor) (ha : a ∉ c.1)
    (site : Child m) (denom : ℝ) (Q : Set Pos) :
    weight π initial a site (torusMeshWidth b.side m) denom Q =ᵐ[
      (ν[q]).restrict {p | canonicalSubperiodPairCellCode b j hm p = c}] (0 : Paired → ℝ≥0∞) := by
  filter_upwards [ae_restrict_mem (μ := ν[q]) (measurableSet_canonicalSubperiodPairCellCode_eq b j hm c)]
    with p hp
  have hc : canonicalSubperiodPairCellCode b j hm p = c := hp
  have hNot : ¬ subperiodTerminalAssignmentAtSite tag[initial, a] site bath[initial, a, p] named[initial, a] :=
    fun h ↦ ha (hc ▸ ((canonicalSubperiodPairNamedAtSite_iff_physical b j initial a p hm site).mp h).2)
  unfold canonicalSubperiodPairTerminalUnaryWeight
  let A : Set (SubperiodRemainderFibre b tag[initial, a]) :=
    {y | named[initial, a] ∈ subperiodTerminalSiteRetention site tag[initial, a] y}
  have hn : bath[initial, a, p] ∉ A := fun h ↦ hNot
    ((mem_subperiodTerminalSiteRetention site tag[initial, a] bath[initial, a, p] named[initial, a]).mp h)
  exact indicator_of_notMem hn _


set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The global pairing-orbit component partitions exactly by the native
physical compact pairs and the outside cell record. Each slice uses only
its compact physical labels and independently assigns uniform names. -/
theorem canonicalSubperiodPairTerminalHomeOrbitMeasure_eq_cellOrbitSum
    (hl : 0 < l) (q : ℝ) {m : ℕ} (hm : 0 < m) (site : Child m) (denom : ℝ) (Q : Set Pos) :
    canonicalSubperiodPairTerminalHomeOrbitMeasure b v l hr radius regularity clearance anchorCap
      visitorCap baseline fill F s τ σ π q site (torusMeshWidth b.side m) denom Q =
    ∑ c : CanonicalSubperiodPairCellCode b j m,
      canonicalSubperiodPairTerminalCellOrbitMeasure b j v l hr radius regularity clearance anchorCap
        visitorCap baseline fill q hm c site denom Q := by
  let C := CanonicalSubperiodPairCellCode b j m
  let A (c : C) : Set Paired := {p | canonicalSubperiodPairCellCode b j hm p = c}
  let w (a : Anchor) := weight π initial a site (torusMeshWidth b.side m) denom Q
  let F₀ (a : Anchor) (p : Names × Paired) := canonicalSubperiodPairNamedErase b F s τ σ π p.1 a p.2
  let M (c : C) (a : Anchor) :=
    ((nameLaw).prod (((ν[q]).restrict (A c)).withDensity (w a))).map (F₀ a)
  have hMeas (a : Anchor) : Measurable (F₀ a) := measurable_from_prod_countable_right fun n ↦
    measurable_canonicalSubperiodPairNamedErase b F s τ σ π n a
  have : SFinite ν[q] := by
    let ac := (Assignments).symm (π, initial)
    have : IsFiniteMeasure (subperiodMarkExteriorPrior b l) := subperiodMarkExteriorPrior_isFinite b hl
    let ρ := canonicalSubperiodFrozenMarkPrior b l hr ac.1.val ac.2.val F
    have : IsFiniteMeasure ρ := by unfold ρ canonicalSubperiodFrozenMarkPrior; infer_instance
    let μ := ρ.prod (volume : Measure (UnfrozenMarkPositions b F))
    have : IsFiniteMeasure μ := by unfold μ; infer_instance
    let P := canonicalSubperiodClosedSelectionSummand b v l hr ac.1.val ac.2.val F radius regularity clearance
      anchorCap visitorCap baseline fill q s
    have : SFinite P := by
      change SFinite (μ.withDensity _)
      exact Measure.withDensity.instSFinite
    rw [refinedPairMass_eq_fixedPairMass b j v l hr radius regularity clearance anchorCap visitorCap baseline
      fill hl q]
    exact inferInstanceAs (SFinite (P.map (canonicalSubperiodPairedPositionReadout b F τ s ac.1)))
  have hPart := restrict_pairFibre_sites_sum b j v l hr radius regularity clearance anchorCap visitorCap baseline
    fill q hm
  unfold canonicalSubperiodPairTerminalHomeOrbitMeasure
  dsimp only
  rw [← refinedPairMass_eq_fixedPairMass b j v l hr radius regularity clearance anchorCap visitorCap baseline fill hl q]
  change (∑ a : Anchor, ((nameLaw).prod ((ν[q]).withDensity (w a))).map (F₀ a)) = _
  calc
    _ = ∑ a : Anchor, ∑ c : C, M c a := by
      apply Finset.sum_congr rfl
      intro a _
      conv_lhs => rw [hPart]
      rw [← Measure.sum_fintype, withDensity_sum, Measure.prod_sum_right,
        Measure.map_sum (hMeas a).aemeasurable, Measure.sum_fintype]
    _ = ∑ c : C, ∑ a : Anchor, M c a := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      change (∑ a : Anchor, M c a) = ∑ a : c.1, M c a.val
      rw [← Finset.sum_subtype c.1 (fun _ ↦ Iff.rfl) (M c)]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      have hZero := pairTerminalCellWeight_ae_zero b j v l hr radius regularity clearance anchorCap visitorCap
        baseline fill q hm c a ha site denom Q
      unfold M
      rw [withDensity_congr_ae hZero, withDensity_zero, Measure.prod_zero, Measure.map_zero]

end
end BoseEinstein
