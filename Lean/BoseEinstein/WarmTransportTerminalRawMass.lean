import BoseEinstein.WarmTransportTerminalSummandMass

/-! The grouped terminal deletion mass is the sum over actual physical free roots. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {T : Temperature} {k : ℕ}
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "X" => Torus b.side
local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "norm" => wholePeriodCanonicalNormalization b v T
local notation "mark" => wholePeriodCanonicalMarkWeight b

private def warmTransportFreeRootTerminalMass (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
    (fill : s.FreezeArm) (q : ℝ) (home U : Set X) : ℝ≥0∞ :=
  s.warmTransportPhysicalClosedRecordLaw t.frozen v r reg clearance cap visitors fill q t.selection
    (s.warmTransportClosedTerminalEvent t.frozen r home U ⟨t.root, t.root_unfrozen⟩)

local notation "mass" => warmTransportFreeRootTerminalMass v r reg clearance cap visitors

set_option maxHeartbeats 1000000 in
private theorem warmTransportFreeRootTerminalMass_fill_eq (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
    (fill fill' : s.FreezeArm) (q : ℝ) (home U : Set X) :
    mass s t fill q home U = mass s t fill' q home U := by
  unfold warmTransportFreeRootTerminalMass OpenArmWholePeriodStitch.warmTransportPhysicalClosedRecordLaw
  congr 2
  funext z
  exact s.warmTransportClosedSelectionWeight_fill_eq t.frozen v r reg clearance cap visitors fill fill' q t.selection z

private theorem warmTransportFreeRootTerminalMass_stitch_congr {s s' : OpenArmWholePeriodStitch b k}
    (h : s = s') (t : s.FreeRootTag) (q : ℝ) (home U : Set X) :
    mass s t (s.canonicalFreezeFill t.root) q home U =
      let t' : s'.FreeRootTag := h ▸ t
      mass s' t' (s'.canonicalFreezeFill t'.root) q home U := by
  subst s'
  rfl

/-- The retained terminal contribution attached to one original physical
crossing and root, with its exact Bernoulli intensity weight. -/
def wholePeriodCanonicalRawTerminalMass (α q : ℝ) (home U : Set X) (p : Raw) : ℝ≥0∞ :=
  mark α p.2.2.1 * mass p.stitch p.tag (p.stitch.canonicalFreezeFill p.tag.root) q home U

local notation "rawMass" => wholePeriodCanonicalRawTerminalMass v r reg clearance cap visitors

set_option maxHeartbeats 1500000 in
private theorem mark_mul_wholePeriodCanonicalTerminalDeletionSummand_univ_eq_raw
    (α q : ℝ) (home U : Set X) (p : Raw) (a : p.Left) (c : p.Right) :
    mark α p.2.2.1 *
      wholePeriodCanonicalTerminalDeletionSummand v r reg clearance cap visitors p a c q home U univ =
        rawMass α q home U (p.relink a c) := by
  rw [wholePeriodCanonicalTerminalDeletionSummand_univ_eq_closed]
  let s := p.crossedStitch a c
  let t := p.crossedTag a c
  change mark α p.2.2.1 * mass s t (p.stitch.canonicalFreezeFill p.tag.root) q home U = _
  have hFill := warmTransportFreeRootTerminalMass_fill_eq v r reg clearance cap visitors s t
    (p.stitch.canonicalFreezeFill p.tag.root) (s.canonicalFreezeFill t.root) q home U
  have h := warmTransportFreeRootTerminalMass_stitch_congr v r reg clearance cap visitors (p.rawFibre_stitch_eq a c) t
    q home U
  exact congrArg (mark α p.2.2.1 * ·) (hFill.trans h)

variable (b T k)

local notation "Tag" => WholePeriodCanonicalRecordTag b T k
local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k

set_option maxHeartbeats 2200000 in
/-- The canonical grouped terminal deletion has exactly the total
retained terminal mass of the original physical rooted branches. -/
theorem wholePeriodCanonicalTerminalDeletion_univ_eq_sum_rawTerminalMass
    (α q : ℝ) (home U : Set X) :
    wholePeriodCanonicalTerminalDeletion b T k v r reg clearance cap visitors α q home U univ =
      norm * ∑ p : Raw, rawMass α q home U p := by
  rw [wholePeriodCanonicalTerminalDeletion, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  congr 1
  rw [← (wholePeriodCanonicalRecordAssignmentsEquiv b T k).sum_comp (rawMass α q home U)]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, wholePeriodCanonicalRecordAssignmentsEquiv_apply,
    Measure.smul_apply, smul_eq_mul]
  apply Finset.sum_congr (by ext i; simp)
  intro i _
  have hMap : Measurable (Sigma.mk i : WholePeriodCanonicalRemainderFibre b T k i →
      WholePeriodCanonicalRemainder b T k) :=
    (measurableEmbedding_deletionSigmaMk i).measurable
  rw [Measure.map_apply hMap MeasurableSet.univ, preimage_univ]
  simp only [Measure.finsetSum_apply, Finset.mul_sum]
  apply Finset.sum_congr (by ext a; exact ⟨fun _ ↦ Finset.mem_univ a, fun _ ↦ Finset.mem_univ a⟩)
  intro a _
  apply Finset.sum_congr (by ext c; exact ⟨fun _ ↦ Finset.mem_univ c, fun _ ↦ Finset.mem_univ c⟩)
  intro c _
  exact mark_mul_wholePeriodCanonicalTerminalDeletionSummand_univ_eq_raw v r reg clearance cap visitors α q home U (rep i) a c

end
end BoseEinstein
