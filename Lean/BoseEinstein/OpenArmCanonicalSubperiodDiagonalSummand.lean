import BoseEinstein.OpenArmCanonicalSubperiodCutoffPositiveLaw
import BoseEinstein.OpenArmCanonicalSubperiodRemainderMeasure

/-! # Diagonal summands in the closed endpoint coordinates -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext CanonicalSubperiodPair
open OAI.HardSphere
open scoped ENNReal

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
  (τ σ : Equiv.Perm (Fin b.particles)) (F : Finset (Fin b.particles)) (hRoot : root ∉ F)
  (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
  (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
  (fill : SubperiodSplitArm b)

local notation "X" => Torus b.side
local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "Obs" => SubperiodFrozenMarkExterior b F
local notation "U" => UnfrozenMarkPositions b F
local notation "K" => canonicalSubperiodLiftKernel b hr τ σ
local notation "Ds" x => subperiodSplitFreezeData b root x x r radius regularity clearance anchorCap visitorCap
local notation "Dc" => canonicalSubperiodFreezeData b r radius regularity clearance anchorCap visitorCap
local notation "closed[" x "]" => subperiodDiagonalClosedRecord b root x
local notation "closedSplit" => splitCanonicalSubperiodFrozenMarks b F
local notation "base" => canonicalSubperiodPhysicalEndpointBase b v l hr τ σ Finset.univ F radius
  regularity clearance anchorCap visitorCap baseline fill

include hRoot in
set_option maxHeartbeats 1000000 in
private theorem diagonal_validRecords_iff (x : X) (z : Z) :
    z ∈ ((Ds x).dynamicGeometry baseline).validRecords Finset.univ F (Ds x).markPosition fill ↔
      (closed[x] z.1, z.2) ∈ ((Dc).dynamicGeometry baseline).validRecords Finset.univ F (Dc).markPosition fill := by
  let S := (Finset.univ : Finset (Fin b.particles))
  let D := Dc
  let D' := Ds x
  let G := D.dynamicGeometry baseline
  let G' := D'.dynamicGeometry baseline
  let q := closed[x] z.1
  have hPin : D.markPosition q = D'.markPosition z.1 :=
    canonicalSubperiodDiagonalMarkPositions_eq b root x r radius regularity clearance anchorCap visitorCap z.1
  let f := splitArmRecord F (D'.markPosition z.1) z.2 (fun _ ↦ fill)
  change ((G'.context z.1 f).rules.final F f = F ∧ (G'.context z.1 f).EndsSeparated S F f
    (D'.markPosition z.1)) ↔ _
  have he : (q, z.2) ∈ G.validRecords S F D.markPosition fill ↔
      ((G.context q f).rules.final F f = F ∧ (G.context q f).EndsSeparated S F f (D'.markPosition z.1)) := by
    change ((_ ∧ _) ↔ _)
    rw [hPin]
    rfl
  rw [he, ← G'.final_eq_context, ← G.final_eq_context]
  have hRun := canonicalSubperiodDiagonalReplay_eq b root x r radius regularity clearance anchorCap visitorCap
    baseline z.1 hRoot f F.card
  exact and_congr (congrArg (· = F) hRun.symm).to_iff Iff.rfl

set_option maxHeartbeats 1400000 in
/-- The exact split diagonal base at fixed assignments, with its root
position reinserted, is the physical closed subperiod endpoint base. -/
theorem subperiodSplitPositiveBranchBase_diagonal_eq_closed (x : X) (z : Z) :
    subperiodSplitPositiveBranchBase b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot x x z =
      base (closedSplit (closed[x] z.1, z.2)) := by
  let q := (closed[x] z.1, z.2)
  let p := closedSplit q
  let V := ((Dc).dynamicGeometry baseline).validRecords Finset.univ F (Dc).markPosition fill
  let V' := ((Ds x).dynamicGeometry baseline).validRecords Finset.univ F (Ds x).markPosition fill
  let c := canonicalSubperiodFrozenRecordWeight b v l (r := r) τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill
  let A (j : RemainingArm F) := canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius
    regularity clearance anchorCap visitorCap baseline fill j (p.1, p.2 (canonicalSubperiodRemainingPair b F j))
  let H (j : RemainingArm F) := canonicalSubperiodArmHeat b r τ σ p.1.1.1 j.val
    (p.2 (canonicalSubperiodRemainingPair b F j))
  let B (j : RemainingArm F) := subperiodSplitTestedArmMeasure b root v τ σ F hr x x radius regularity
    clearance anchorCap visitorCap baseline Finset.univ fill z j univ
  let C := canonicalSubperiodMarkSeparation b Finset.univ F clearance
  have hq : (closedSplit).symm p = q := (closedSplit).symm_apply_apply _
  have hAB (j : RemainingArm F) : A j = H j * B j := by
    have hMass := congrArg (fun μ : Measure (CanonicalSubperiodLift b) ↦ μ univ)
      (canonicalSubperiodRecordedArmDensity_smul b v hr τ σ Finset.univ F radius regularity clearance
        anchorCap visitorCap baseline fill j (p.1, p.2 (canonicalSubperiodRemainingPair b F j)))
    have hW := canonicalSubperiodRecordedArmKernel_withDensity_eq_actual b v hr τ σ Finset.univ F radius
      regularity clearance anchorCap visitorCap baseline fill j p.1 p.2
    dsimp only at hW
    rw [hq] at hW
    have hT := subperiodSplitTestedArmMeasure_diagonal_eq b root v hr τ σ Finset.univ F radius regularity
      clearance anchorCap visitorCap baseline fill z x hRoot j
    rw [← hT] at hW
    have hW' : ((canonicalSubperiodRecordedArmKernel b hr τ σ F j)
        (p.1, p.2 (canonicalSubperiodRemainingPair b F j))).withDensity
          (fun a ↦ canonicalSubperiodRecordedArmWeight b v (r := r) τ σ Finset.univ F radius
            regularity clearance anchorCap visitorCap baseline fill j
              ((p.1, p.2 (canonicalSubperiodRemainingPair b F j)), a)) =
      subperiodSplitTestedArmMeasure b root v τ σ F hr x x radius regularity
        clearance anchorCap visitorCap baseline Finset.univ fill z j := hW
    rw [hW'] at hMass
    simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using hMass
  let q₀ := (closedSplit).symm (p.1, 0)
  let V₀ := ((Dc).dynamicGeometry baseline).validRecords F F (Dc).markPosition fill
  have hV : q ∈ V ↔ q₀ ∈ V₀ ∧ p ∈ C := by
    have hMark (u : U) (i : F) : ((closedSplit).symm (p.1, u)).1.1.2 i.val = p.1.1.2 i := by
      change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin b.particles ↦ Torus b.side)
        (fun i ↦ i ∈ F)).symm (p.1.1.2, u) i.val = _
      simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
    let d := splitArmRecord F ((Dc).markPosition q.1) p.1.2 (fun _ ↦ fill)
    let d₀ := splitArmRecord F ((Dc).markPosition q₀.1) p.1.2 (fun _ ↦ fill)
    have hF (i : Fin b.particles) (hi : i ∈ F) (s : Fin 2) :
        (Dc).markPosition q.1 i s = (Dc).markPosition q₀.1 i s := by
      rw [← hq]
      exact (hMark p.2 ⟨i, hi⟩).trans (hMark 0 ⟨i, hi⟩).symm
    have hHistory : (((Dc).dynamicGeometry baseline).rules q.1).final F d =
        (((Dc).dynamicGeometry baseline).rules q₀.1).final F d₀ :=
      (Dc).frozenHistory_on_recorded_congr baseline F fill (ω := q.1) (ω' := q₀.1)
        (fun _ ↦ rfl) hF p.1.2 F.card
    have hV₀ : q₀ ∈ V₀ ↔ (((Dc).dynamicGeometry baseline).rules q₀.1).final F d₀ = F := by
      have he := canonicalSubperiod_validRecords_iff_history_and_separation b r radius regularity clearance
        anchorCap visitorCap baseline F F fill q₀
      change q₀ ∈ V₀ ↔ (((Dc).dynamicGeometry baseline).rules q₀.1).final F d₀ = F ∧ _ at he
      simpa only [Finset.sdiff_self, Finset.notMem_empty, false_implies, implies_true, and_true] using he
    have he := canonicalSubperiod_validRecords_iff_history_and_separation b r radius regularity clearance
      anchorCap visitorCap baseline Finset.univ F fill q
    change q ∈ V ↔ (((Dc).dynamicGeometry baseline).rules q.1).final F d = F ∧
      (∀ i ∈ Finset.univ \ F, ∀ j ∈ Finset.univ, j ≠ i →
        clearance < torusDistance b.side (q.1.1.2 i) (q.1.1.2 j)) at he
    rw [he, hHistory, ← hV₀]
    exact and_congr_right fun _ ↦ by
      have hu : (splitSubperiodMarkExterior b F).symm (p.1.1, p.2) = q.1 := congrArg Prod.fst hq
      change (∀ i ∈ Finset.univ \ F, ∀ j ∈ Finset.univ, j ≠ i → _) ↔ _
      have hC : (splitConfinedGroups (fun _ : Fin b.particles ↦ Torus b.side) F).symm
          (p.2, p.1.1.2) = q.1.1.2 := congrArg (fun s : SubperiodOuterRecord b ↦ s.1.2) hu
      unfold C canonicalSubperiodMarkSeparation
      change _ ↔ (∀ i ∈ Finset.univ \ F, ∀ j ∈ Finset.univ, j ≠ i →
        clearance < torusDistance b.side
          ((splitConfinedGroups (fun _ : Fin b.particles ↦ Torus b.side) F).symm (p.2, p.1.1.2) i)
          ((splitConfinedGroups (fun _ : Fin b.particles ↦ Torus b.side) F).symm (p.2, p.1.1.2) j))
      rw [hC]
  have hValid' : z ∈ V' ↔ q ∈ V :=
    diagonal_validRecords_iff b root F hRoot radius regularity clearance anchorCap visitorCap baseline fill x z
  let h := canonicalSubperiodFrozenHeat b l r τ σ F p.1.1
  let w := subperiodSplitFrozenInteraction b root r fill τ σ v l z
  have hHeat : subperiodSplitHeat b root τ σ x x l r z.1 = h * ∏ j, H j := by
    change subperiodOuterHeat b l r τ σ q.1 = _
    rw [← hq]
    exact subperiodOuterHeat_eq_frozen_mul_arms b l r τ σ F p.1.1 p.2
  have hRec : c p.1 = V₀.indicator
      (fun _ ↦ h * w) q₀ := by
    let z₀ := canonicalSubperiodArmRecord b F (p.1, 0)
    have hz₀ : z₀ = q₀ := rfl
    let C₀ : Set Obs := {e | canonicalSubperiodArmRecord b F (e, 0) ∈ V₀}
    have hSame : p.1 ∈ C₀ ↔ q₀ ∈ V₀ := by
      change z₀ ∈ V₀ ↔ _
      rw [hz₀]
    unfold c canonicalSubperiodFrozenRecordWeight
    change C₀.indicator _ p.1 = _
    by_cases hv : q₀ ∈ V₀
    · rw [indicator_of_mem (hSame.mpr hv), indicator_of_mem hv]
      rw [mul_assoc]
      rfl
    · rw [indicator_of_notMem (hSame.not.mpr hv), indicator_of_notMem hv]
  have hBase := subperiodSplitPositiveBranchBase_eq_actual b root v l hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill hRoot x x z
  rw [hBase]
  change V'.indicator (fun z' ↦ subperiodSplitHeat b root τ σ x x l r z'.1 *
    subperiodSplitFrozenInteraction b root r fill τ σ v l z') z * (∏ j, B j) =
    c p.1 * C.indicator (fun p ↦ ∏ j : RemainingArm F,
      canonicalSubperiodRecordedArmDensity b v hr τ σ Finset.univ F radius regularity clearance
        anchorCap visitorCap baseline fill j (p.1, p.2 (canonicalSubperiodRemainingPair b F j))) p
  rw [hRec]
  by_cases h₀ : q₀ ∈ V₀
  · by_cases hc : p ∈ C
    · rw [indicator_of_mem h₀, indicator_of_mem hc, indicator_of_mem (hValid'.mpr (hV.mpr ⟨h₀, hc⟩))]
      change subperiodSplitHeat b root τ σ x x l r z.1 * w * (∏ j, B j) = h * w * ∏ j, A j
      simp_rw [hHeat, hAB, Finset.prod_mul_distrib]
      ac_rfl
    · rw [indicator_of_notMem hc, indicator_of_notMem (fun h ↦ hc (hV.mp (hValid'.mp h)).2), mul_zero, zero_mul]
  · rw [indicator_of_notMem h₀, indicator_of_notMem (fun h ↦ h₀ (hV.mp (hValid'.mp h)).1), zero_mul, zero_mul]

set_option maxHeartbeats 1200000 in
/-- At fixed original assignments, the diagonal split summand is the
closed cutoff summand at the reconstructed physical marks. -/
theorem subperiodSplitPositiveBranchWeight_diagonal_eq_closed (q : ℝ) (s : RemainingArm F → Bool)
    (x : X) (z : Z) :
    let p := closedSplit (closed[x] z.1, z.2)
    let m := canonicalSubperiodCutoffEndpointModel b v hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill
    subperiodSplitPositiveBranchWeight b root v l hr τ σ F radius regularity clearance
      anchorCap visitorCap baseline fill hRoot q s x x z =
      base p * ENNReal.ofReal ((m p.1).selectionWeight q s p.2) := by
  intro p m
  let J := subperiodSplitObservedCutoff b root (r := r) τ σ F radius regularity clearance anchorCap visitorCap z
  let C := canonicalSubperiodEndpointModel b v hr τ σ Finset.univ F radius regularity clearance
    anchorCap visitorCap baseline fill p.1
  have hSplit := subperiodSplitEndpointModel_diagonal_selectionWeight_eq b root v hr τ σ Finset.univ F
    radius regularity clearance anchorCap visitorCap baseline fill J z x hRoot q s
  change (subperiodSplitCutoffModel b root v hr τ σ F radius regularity clearance
    anchorCap visitorCap baseline fill z).selectionWeight q s (subperiodSplitObservedEndpoints b root F x x z) =
      ({ C with edges := J }).selectionWeight q s p.2 at hSplit
  have hEq : (m p.1).edges = J := by
    change canonicalSubperiodClosedCutoffEdges b (r := r) τ σ F radius regularity
      clearance anchorCap visitorCap p.1 = J
    rw [← cutoffEdges_canonicalSubperiodRecord_eq b (r := r) τ σ F radius regularity
      clearance anchorCap visitorCap p.1 p.2, show (closedSplit).symm p = (closed[x] z.1, z.2)
        from (closedSplit).symm_apply_apply _]
    unfold J subperiodSplitObservedCutoff
    ext e
    rw [mem_cutoffEdges, mem_cutoffEdges]
    rfl
  have hm : m p.1 = { C with edges := J } := by
    change { C with edges := (m p.1).edges } = _
    rw [hEq]
  unfold subperiodSplitPositiveBranchWeight
  rw [subperiodSplitPositiveBranchBase_diagonal_eq_closed b root v l hr τ σ F hRoot
    radius regularity clearance anchorCap visitorCap baseline fill, hSplit, ← hm]

end
end BoseEinstein
