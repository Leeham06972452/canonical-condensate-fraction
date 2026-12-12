import BoseEinstein.WarmTransportClosedTerminalRetention

/-! The candidate terminal mass is the actual lifted population after freezing. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "X" => Torus b.side
local notation "Y" => s.LiftedFreezeSample
local notation "Tags" => Finset.powerset (Finset.univ : Finset s.Active)

/-- The original lifted sample's mark and two phase-one anchor positions. -/
def warmTransportLiftedTerminalHit (r : ℝ) (home U : Set X) (i : s.Active) : Set Y :=
  {p | s.physicalFreezeEnds p.1 i 0 ∈ U ∧
    (s.freezePins (s.freezeArmIndex (i, 0)) p.1.1).1 0 ∈ home ∧
    torusDistance b.side ((s.freezePins (s.freezeArmIndex (i, 0)) p.1.1).1 0)
      ((s.freezePins (s.freezeArmIndex (i, 1)) p.1.1).1 0) ≤ r}

private theorem preimage_warmTransportClosedTerminalEvent (F : Finset s.Active) {i : s.Active} (hi : i ∉ F)
    (r : ℝ) (home U : Set X) :
    (Prod.fst ∘ (exposeFrozenArmArray F : Y ≃ᵐ s.PhysicalFreezeBranchSample F)) ⁻¹'
      (s.warmTransportClosedTerminalEvent F r home U ⟨i, hi⟩) = s.warmTransportLiftedTerminalHit r home U i := by
  rfl

theorem measurableSet_warmTransportLiftedTerminalHit (r : ℝ) (home U : Set X) (i : s.Active)
    (hHome : MeasurableSet home) (hU : MeasurableSet U) : MeasurableSet (s.warmTransportLiftedTerminalHit r home U i) := by
  let F : Finset s.Active := ∅
  have hi : i ∉ F := Finset.notMem_empty _
  rw [← s.preimage_warmTransportClosedTerminalEvent F hi r home U]
  exact (measurable_fst.comp (exposeFrozenArmArray F).measurable)
    (s.measurableSet_warmTransportClosedTerminalEvent F r home U hHome hU ⟨i, hi⟩)

variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "μ" => s.fullyLiftedFreezeMeasure v
local notation "term" => s.physicalFreezeTerminal r reg clearance cap visitors fill
local notation "hit" => s.warmTransportLiftedTerminalHit r

/-- A candidate is counted in the original lifted sample exactly when its
mark hits the terminal set and freezing leaves the mark available. -/
def warmTransportLiftedUnfrozenTerminalHit (home U : Set X) (i : s.Active) : Set Y :=
  hit home U i ∩ {p | i ∉ term p}

set_option maxHeartbeats 1800000 in
/-- Summing the closed candidate count over all actual freezing outcomes
reads the same count directly on the original lifted loop law. -/
theorem sum_warmTransportClosedCandidateTerminalMass_eq_lifted (home U : Set X)
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    (∑ F : Tags, s.warmTransportClosedCandidateTerminalMass F.val v r reg clearance cap visitors fill home U) =
      ∑ i : s.Active, μ (s.warmTransportLiftedUnfrozenTerminalHit r reg clearance cap visitors fill home U i) := by
  let E (F : Tags) : Set Y := {p | term p = F.val}
  let C (i : s.Active) (F : Tags) := if i ∉ F.val then hit home U i ∩ E F else ∅
  have hHit (i : s.Active) := s.measurableSet_warmTransportLiftedTerminalHit r home U i hHome hU
  have hE (F : Tags) : MeasurableSet (E F) :=
    (s.physicalFreezeGeometry r reg clearance cap visitors fill).measurableSet_terminalSet_eq
      (Finset.subset_univ F.val) s.physicalFreezeEnds s.measurable_physicalFreezeEnds fill
  have hC (i : s.Active) (F : Tags) : MeasurableSet (C i F) := by
    by_cases hi : i ∉ F.val
    · simp only [C, ite_eq_left hi]
      exact (hHit i).inter (hE F)
    · simp only [C, ite_eq_right hi, MeasurableSet.empty]
  have hDis (i : s.Active) : (↑(Finset.univ : Finset Tags) : Set Tags).PairwiseDisjoint (C i) := by
    intro F _ G _ hFG
    apply disjoint_left.mpr
    intro p hF hG
    by_cases hiF : i ∉ F.val
    · by_cases hiG : i ∉ G.val
      · simp only [C, ite_eq_left hiF, ite_eq_left hiG, mem_inter_iff] at hF hG
        exact hFG (Subtype.ext (hF.2.symm.trans hG.2))
      · simp only [C, ite_eq_right hiG, mem_empty_iff_false] at hG
    · simp only [C, ite_eq_right hiF, mem_empty_iff_false] at hF
  have hUnion (i : s.Active) : (⋃ F ∈ (Finset.univ : Finset Tags), C i F) =
      s.warmTransportLiftedUnfrozenTerminalHit r reg clearance cap visitors fill home U i := by
    ext p
    simp only [mem_iUnion, Finset.mem_univ, exists_const]
    constructor
    · rintro ⟨F, hF⟩
      by_cases hf : i ∉ F.val
      · have hp : p ∈ hit home U i ∩ E F := by simpa only [C, ite_eq_left hf] using hF
        exact ⟨hp.1, fun hi ↦ hf (show i ∈ F.val from hp.2 ▸ hi)⟩
      · simp only [C, ite_eq_right hf, mem_empty_iff_false] at hF
    · rintro ⟨hp, hi⟩
      let F : Tags := ⟨term p, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      exact ⟨F, by simpa only [C, ite_eq_left (show i ∉ F.val from hi)] using
        (show p ∈ hit home U i ∩ E F from ⟨hp, rfl⟩)⟩
  have hRead (F : Tags) (i : {i : s.Active // i ∉ F.val}) :
      ((s.physicalFreezeBranchLaw v r reg clearance cap visitors F.val fill).map Prod.fst)
        (s.warmTransportClosedTerminalEvent F.val r home U i) = μ (hit home U i.val ∩ E F) := by
    let A := s.warmTransportClosedTerminalEvent F.val r home U i
    let e : Y ≃ᵐ s.PhysicalFreezeBranchSample F.val := exposeFrozenArmArray F.val
    have hA : MeasurableSet A := s.measurableSet_warmTransportClosedTerminalEvent F.val r home U hHome hU i
    rw [← s.map_restrict_physicalFreezeBranchLaw, Measure.map_map measurable_fst e.measurable,
      Measure.map_apply (measurable_fst.comp e.measurable) hA]
    change ((μ).restrict (E F)) ((Prod.fst ∘ e) ⁻¹' A) = _
    rw [show (Prod.fst ∘ e) ⁻¹' A = hit home U i.val from
      s.preimage_warmTransportClosedTerminalEvent F.val i.property r home U, Measure.restrict_apply (hHit i.val)]
  have hCount (F : Tags) : s.warmTransportClosedCandidateTerminalMass F.val v r reg clearance cap visitors fill home U =
      ∑ i : s.Active, μ (C i F) := by
    unfold warmTransportClosedCandidateTerminalMass
    simp_rw [hRead]
    let f (i : s.Active) := μ (hit home U i ∩ E F)
    change (∑ i : {i : s.Active // i ∉ F.val}, f i.val) = _
    rw [← Finset.subtype_univ (p := fun i : s.Active ↦ i ∉ F.val),
      Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun i : s.Active ↦ i ∉ F.val) f, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change (if i ∉ F.val then f i else 0) = μ (if i ∉ F.val then hit home U i ∩ E F else ∅)
      by_cases hi : i ∉ F.val
      · simp only [ite_eq_left hi]
        rfl
      · simp only [ite_eq_right hi, measure_empty]
  simp_rw [hCount]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← measure_biUnion_finset (hDis i) (fun F _ ↦ hC i F), hUnion i]

end
end BoseEinstein.OpenArmWholePeriodStitch
