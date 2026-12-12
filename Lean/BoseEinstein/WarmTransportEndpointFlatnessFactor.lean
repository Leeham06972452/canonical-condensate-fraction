import BoseEinstein.WarmTransportEndpointKernel
import BoseEinstein.WarmTransportDeletionDensity
import BoseEinstein.WarmTransportTaggedDeletionMeasurable
import BoseEinstein.DeletionTransportPhysicalTerminalPair

/-! The actual whole-period diagonal endpoint factors on each retained assignment. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext
open scoped ENNReal Classical BigOperators

open private measurable_openRootTestedArmMass_diagonal from BoseEinstein.WarmTransportTaggedDeletionMeasurable

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
variable [Fintype s.Exterior]

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "X" => Torus b.side
local notation "K" => s.warmTransportRootArmKernel t v r reg clearance cap visitors fill
local notation "A" => fun z ↦ deletionRetainedFixedAllowed b.side (Finset.univ.erase t.root)
  (s.openRootDeletionCenter t z) clearance

set_option maxHeartbeats 300000 in
/-- The finite-window root density is measurable in the proposed position
and in the actual observed data. -/
theorem measurable_warmTerminalRootArmKernel [DiscreteMeasurableSpace s.Arm] (d : Fin 2) :
    Measurable (fun p : Z × X ↦ K p.1 d p.2) := by
  let heat (p : Z × X) := freeTorusHeatKernel b.side s.armDuration.val (s.rootRecordAnchor t d p.1) p.2
  let j : RemainingArm t.frozen := ⟨(t.root, d), t.root_unfrozen⟩
  let mass (p : Z × X) := s.openRootTestedArmKernel t.root v p.2 p.2 r reg clearance cap visitors
    t.frozen fill j p.1 univ
  have hFst : Measurable (Prod.fst : Z × X → Z) := measurable_fst
  have hSnd : Measurable (Prod.snd : Z × X → X) := measurable_snd
  have hRead := ((s.measurable_rootRecordAnchor t d).comp hFst).prodMk hSnd
  have hHeat := (measurable_freeTorusHeatKernel b.side s.armDuration.val).comp hRead
  change Measurable heat at hHeat
  have hMass : Measurable mass := measurable_openRootTestedArmMass_diagonal s t v r reg clearance cap visitors fill j
  have hEq (p : Z × X) : K p.1 d p.2 = heat p * mass p := by
    change s.openRootOneArmHeat t p.2 p.2 p.1 (t.root, d) * mass p = heat p * mass p
    exact congrArg (fun h : ℝ≥0∞ ↦ h * mass p) (s.openRootOneArmHeat_eq_anchorHeat t p.1 d p.2)
  have h : Measurable (fun p : Z × X ↦ heat p * mass p) := hHeat.mul hMass
  exact (funext hEq).symm ▸ h

theorem measurable_warmTerminalRootArmKernel_at [DiscreteMeasurableSpace s.Arm] (z : Z) (d : Fin 2) :
    Measurable (K z d) := by
  have hz : Measurable (Prod.mk z : X → Z × X) := measurable_prodMk_left
  have h := (s.measurable_warmTerminalRootArmKernel t v r reg clearance cap visitors fill d).comp hz
  change Measurable (K z d) at h
  exact h

/-- The real summand factors into the endpoint-independent coefficient and the two
physical root kernels, with one exclusion for each of the other observed marks. -/
theorem openRootPositiveBranchWeight_toReal_eq_warmTerminalPair (q : ℝ) (z : Z) (x : X) :
    (s.openRootPositiveBranchWeight t v x x r reg clearance cap visitors fill q t.selection z).toReal =
      (s.openRootCommonPositiveWeight t v r reg clearance cap visitors fill q z).toReal *
        deletionTerminalPairedSummand b.side (A z) (K z) x := by
  rw [s.openRootPositiveBranchWeight_eq_warmTransportPair t v r reg clearance cap visitors fill q z x,
    s.openRootEndpointClearance_eq_fixedAllowed t clearance z, ENNReal.toReal_mul]
  unfold deletionTerminalPairedSummand
  by_cases h : x ∈ deletionRetainedFixedAllowed b.side (Finset.univ.erase t.root)
      (s.openRootDeletionCenter t z) clearance
  · rw [indicator_of_mem h, indicator_of_mem h, Fin.prod_univ_two, ENNReal.toReal_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem h, ENNReal.toReal_zero]

/-- A contributing real diagonal term supplies a positive witness for each
of its two actual tested unary kernels at the same old endpoint. -/
theorem warmTransportRootArmKernel_ne_zero_of_branch (q : ℝ) (z : Z) (x : X)
    (hPos : (s.openRootPositiveBranchWeight t v x x r reg clearance cap visitors fill q t.selection z).toReal ≠ 0)
    (d : Fin 2) : K z d x ≠ 0 := by
  intro hZero
  apply hPos
  rw [s.openRootPositiveBranchWeight_toReal_eq_warmTerminalPair t v r reg clearance cap visitors fill q z x]
  have hf : deletionTerminalPairedSummand b.side (A z) (K z) x = 0 := by
    unfold deletionTerminalPairedSummand
    by_cases hx : x ∈ deletionRetainedFixedAllowed b.side (Finset.univ.erase t.root)
        (s.openRootDeletionCenter t z) clearance
    · rw [indicator_of_mem hx]
      exact Finset.prod_eq_zero (Finset.mem_univ d) (by rw [hZero, ENNReal.toReal_zero])
    · rw [indicator_of_notMem hx]
  rw [hf, mul_zero]

end
end BoseEinstein.OpenArmWholePeriodStitch
