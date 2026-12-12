import BoseEinstein.OpenArmWholePeriodComparablePins

/-! The physical record supplies the pin hypothesis of the crossed edge bound. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open scoped ENNReal Classical

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior] [Fintype s.Exposed]
variable (v : Interaction) (x y : Torus b.side) (r u clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "tested" => s.openRootTestedArmKernel t.root v x y r u clearance cap visitors F fill
local notation "edges" => s.openRootObservedCutoff t.root x r cap F
local notation "base" => s.openRootPositiveFrozenBase t v x y r u clearance cap visitors fill
local notation "geom" => s.openRootPhysicalFreezeGeometry t.root x r u clearance cap visitors fill
local notation "ends" => s.openRootPhysicalFreezeEnds t.root x y
local notation "valid" => OpenArmLocalVertexFreezeGeometry.validRecords geom Finset.univ F ends fill

omit [Fintype s.Exposed] in
theorem validRecord_of_openRootPositiveFrozenBase_ne_zero (z : Z) (hBase : base z ≠ 0) : z ∈ valid := by
  by_contra h
  unfold openRootPositiveFrozenBase at hBase
  rw [indicator_of_notMem h, zero_mul] at hBase
  exact hBase rfl

omit [Fintype s.Exposed] in
theorem testedArm_ne_zero_of_openRootPositiveFrozenBase_ne_zero (z : Z) (hBase : base z ≠ 0) (j : RemainingArm F) :
    tested j z univ ≠ 0 := by
  intro h
  unfold openRootPositiveFrozenBase at hBase
  rw [Finset.prod_eq_zero (Finset.mem_univ j) h, mul_zero] at hBase
  exact hBase rfl

omit [Fintype s.Exposed] in
set_option maxHeartbeats 1450000 in
/-- The pin-clearance requirement of the synchronized contact mesh follows
from the actual crossed initial and record tests on the nonzero base. -/
theorem wholePeriodMutualPinGap_of_openRootPositiveFrozenBase_ne_zero (z : Z) (hBase : base z ≠ 0)
    (e : s.MutualEdge F) {buffer : ℝ} (hBuffer : 2 * buffer < s.halfTime.val) :
    s.WholePeriodMutualPinGap F e (s.openRootAcceptedPins t x y z e.out.1) (s.openRootAcceptedPins t x y z e.out.2)
      buffer clearance := by
  intro n p hp a c ha hc
  obtain ⟨hSame, hNames⟩ := s.freezeMutualTimes_nearPins_same_kind F e n p hp a c hBuffer ha hc
  subst c
  cases a
  · change clearance ≤ torusDistance b.side ((s.openRootAcceptedPins t x y z e.out.1).1 0)
      ((s.openRootAcceptedPins t x y z e.out.2).1 0)
    exact (s.openRootAcceptedPins_anchor_separated t x y v r u clearance cap visitors fill z e.out.1 e.out.2
      (fun h ↦ hNames (congrArg (fun j : RemainingArm F ↦ j.val.1) h))
      (s.testedArm_ne_zero_of_openRootPositiveFrozenBase_ne_zero t v x y r u clearance cap visitors fill z hBase _)).le
  · change clearance ≤ torusDistance b.side ((s.openRootAcceptedPins t x y z e.out.1).2 0)
      ((s.openRootAcceptedPins t x y z e.out.2).2 0)
    exact (s.openRootAcceptedPins_mark_separated t x y r u clearance cap visitors fill z e.out.1 e.out.2 hNames
      (s.validRecord_of_openRootPositiveFrozenBase_ne_zero t v x y r u clearance cap visitors fill z hBase)).le

/-- All contact geometry is supplied by the crossed support. The remaining
record estimate is the proportion of free mass retained by each tested
unary bridge at the actual pins. -/
theorem openRootSupportedMeanBound_of_halfMass
    (hSide : 2 * (31 * r) ≤ b.side.val / 2)
    (hu : 0 < u) (hu₁ : u ≤ 1) (hBuffer : 2 * u ^ (1 / 4 : ℝ) < s.halfTime.val)
    (hCap : u ^ (1 / 4 : ℝ) ≤ s.armDuration.val / 4)
    (hFine : u ^ (7 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) / 4)
    (hRange : confinementRange v ≤ u ^ (4 / 5 : ℝ)) {ε : ℝ}
    (hGap : confinementRange v + 2 * (u ^ (1 / 16 : ℝ) / 10) < clearance)
    (hε : s.wholePeriodDiluteEdgeMean u ≤ ε)
    (hHalf : ∀ᵐ z ∂s.rootRemovedFreezeRecordMeasure F t.root,
      base z ≠ 0 → ∀ e ∈ edges z, ∀ j ∈ e.toFinset, (2 : ℝ≥0∞)⁻¹ ≤ tested j z univ) :
    s.OpenRootSupportedMeanBound t v x y r u clearance cap visitors fill ε := by
  have hBuffer' : u ^ (1 / 4 : ℝ) < s.halfTime.val := by linarith only [hBuffer, s.halfTime.property]
  apply s.openRootSupportedMeanBound_of_dilute_geometry t v x y r u clearance cap visitors fill hSide
    hu hu₁ hBuffer' hCap hFine hRange hGap hε
  filter_upwards [hHalf] with z h hz e he
  exact ⟨h hz e he, s.wholePeriodMutualPinGap_of_openRootPositiveFrozenBase_ne_zero
    t v x y r u clearance cap visitors fill z hz e hBuffer⟩

end
end BoseEinstein.OpenArmWholePeriodStitch
