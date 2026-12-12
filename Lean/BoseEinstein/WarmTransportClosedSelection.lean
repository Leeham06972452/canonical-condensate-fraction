import BoseEinstein.OpenArmWholePeriodTaggedDiagonal
import BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
import BoseEinstein.WarmTransportTaggedDeletionMeasurable

/-! Every free root reads the same closed positive selection law. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

open private attachFreezeRecord insertOpenRootExterior from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private openRootRecordedContext_diag openRootFreezeRecordDensity_diag openRootFreezeAllowed_diag
  from BoseEinstein.OpenArmWholePeriodTaggedDiagonal
open private openRootNormalizedArmKernel_apply from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (F : Finset s.Active)
variable [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "pTest" => s.physicalFreezeTestedArmMeasure F v r reg clearance cap visitors fill
local notation "pGeom" => s.physicalFreezeGeometry r reg clearance cap visitors fill
local notation "pValid" => OpenArmLocalVertexFreezeGeometry.validRecords (pGeom) Finset.univ F s.physicalFreezeEnds fill

/-- The common closed positive selection density, before a distinguished
free mark has been chosen. -/
def warmTransportClosedSelectionWeight (q : ℝ) (sel : RemainingArm F → Bool) (p : C) : ℝ≥0∞ :=
  (pValid).indicator (s.physicalFreezeRecordDensity F v fill) p * (∏ j, pTest p j univ) *
    ENNReal.ofReal (s.physicalFreezeSelectionWeight F v r reg clearance cap visitors fill p q sel)

variable (t : s.FreeRootTag) (ξ : Torus b.side)

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "close" => attachFreezeRecord s t.root ξ t.frozen
local notation "oTest" => s.openRootTestedArmKernel t.root v ξ ξ r reg clearance cap visitors t.frozen fill
local notation "tested" => s.physicalFreezeTestedArmMeasure t.frozen v r reg clearance cap visitors fill

omit [Fintype s.Exposed] [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm] in
private theorem warm_openRootFreezeArmKernel_diag (z : Z) (j : RemainingArm t.frozen) :
    s.openRootFreezeArmKernel t.root ξ ξ j.val z.1 = s.liftedFreezeArmKernel j.val (close z).1 := by
  simp only [openRootFreezeArmKernel, openRootLiftedArmKernel, Kernel.comap_apply, liftedFreezeArmKernel,
    attachFreezeRecord, insertOpenRootExterior, splitRootLiftedExterior_symm_apply, projectLiftedExterior, ite_self]
  rfl

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
private theorem warm_openRootTestedArmKernel_diag (z : Z) (j : RemainingArm t.frozen) :
    oTest j z = tested (close z) j := by
  rw [s.openRootTestedArmKernel_apply, warm_openRootFreezeArmKernel_diag s t ξ z j]
  have hAllowed := openRootFreezeAllowed_diag s t ξ r reg clearance cap visitors fill (z, fun _ ↦ fill) j
  change _ = ((s.liftedFreezeArmKernel j.val (close z).1).restrict _).withDensity _
  rw [hAllowed]
  rfl

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
private theorem warm_openRootNormalizedArmKernel_diag (z : Z) (j : RemainingArm t.frozen) :
    s.openRootNormalizedArmKernel t.root v ξ ξ r reg clearance cap visitors t.frozen fill j z =
      s.physicalFreezeNormalizedArm t.frozen v r reg clearance cap visitors fill (close z) j := by
  rw [openRootNormalizedArmKernel_apply, warm_openRootTestedArmKernel_diag s v r reg clearance cap visitors fill t ξ z j,
    warm_openRootFreezeArmKernel_diag s t ξ z j, physicalFreezeNormalizedArm]

set_option maxHeartbeats 950000 in
omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem openRootNormalizedProductKernel_eq_closed_diagonal (z : Z) :
    s.openRootNormalizedProductKernel t.root v ξ ξ r reg clearance cap visitors t.frozen fill z =
      s.physicalFreezeNormalizedProduct t.frozen v r reg clearance cap visitors fill (close z) := by
  unfold openRootNormalizedProductKernel physicalFreezeNormalizedProduct
  exact congrArg Measure.pi (funext (warm_openRootNormalizedArmKernel_diag s v r reg clearance cap visitors fill t ξ z))

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
private theorem warm_openRootSelectionWeight_diag (z : Z) (q : ℝ) :
    s.openRootSelectionWeight t.root v ξ ξ r reg clearance cap visitors t.frozen fill z q t.selection =
      s.physicalFreezeSelectionWeight t.frozen v r reg clearance cap visitors fill (close z) q t.selection := by
  unfold openRootSelectionWeight physicalFreezeSelectionWeight
  rw [s.openRootNormalizedProductKernel_eq_closed_diagonal v r reg clearance cap visitors fill t ξ z]
  rfl

set_option maxHeartbeats 1050000 in
omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem openRootPositiveFrozenBase_eq_closed_diagonal (z : Z) :
    s.openRootPositiveFrozenBase t v ξ ξ r reg clearance cap visitors fill z =
      (((pGeom).validRecords Finset.univ t.frozen s.physicalFreezeEnds fill).indicator
        (s.physicalFreezeRecordDensity t.frozen v fill)) (close z) * ∏ j, tested (close z) j univ := by
  let G' := s.openRootPhysicalFreezeGeometry t.root ξ r reg clearance cap visitors fill
  let E' := s.openRootPhysicalFreezeEnds t.root ξ ξ
  let S' := G'.validRecords Finset.univ t.frozen E' fill
  let S := (pGeom).validRecords Finset.univ t.frozen s.physicalFreezeEnds fill
  have hValid : z ∈ S' ↔ close z ∈ S := by
    let p : s.OpenRootFreezeBranch t.root t.frozen := (z, fun _ ↦ fill)
    change p.1 ∈ (s.openRootPhysicalFreezeGeometry t.root ξ r reg clearance cap visitors fill).validRecords
      Finset.univ t.frozen (s.openRootPhysicalFreezeEnds t.root ξ ξ) fill ↔
      (s.closeOpenTaggedSample t ξ p).1 ∈ S
    simp only [S, OpenArmLocalVertexFreezeGeometry.validRecords, mem_ofPred_eq]
    rw [openRootRecordedContext_diag s t ξ r reg clearance cap visitors fill p,
      s.openRootPhysicalFreezeEnds_diag t ξ p.1.1]
    rfl
  unfold openRootPositiveFrozenBase
  change S'.indicator _ z * _ = S.indicator _ (close z) * _
  have hTest : (∏ j, oTest j z univ) = ∏ j, tested (close z) j univ :=
    Finset.prod_congr rfl fun j _ ↦ congrArg (fun μ : Measure s.FreezeArm ↦ μ univ)
      (warm_openRootTestedArmKernel_diag s v r reg clearance cap visitors fill t ξ z j)
  rw [hTest]
  by_cases h : z ∈ S'
  · rw [indicator_of_mem h, indicator_of_mem (hValid.mp h)]
    rw [openRootFreezeRecordDensity_diag s t ξ v fill (z, fun _ ↦ fill)]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (fun h' ↦ h (hValid.mpr h'))]

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
/-- The diagonal weight is the common closed density at the attached
position, for any physical free root carrying the same selection. -/
theorem openRootPositiveBranchWeight_eq_warmTransportClosedSelection (z : Z) (q : ℝ) :
    s.openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors fill q t.selection z =
      s.warmTransportClosedSelectionWeight t.frozen v r reg clearance cap visitors fill q t.selection (close z) := by
  unfold openRootPositiveBranchWeight warmTransportClosedSelectionWeight
  rw [s.openRootPositiveFrozenBase_eq_closed_diagonal v r reg clearance cap visitors fill t ξ z,
    warm_openRootSelectionWeight_diag s v r reg clearance cap visitors fill t ξ z q]

omit [Fintype s.Exposed] [DiscreteMeasurableSpace s.Arm] in
theorem openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed
    (p : s.PhysicalFreezeBranchRecord t.frozen) (q : ℝ) :
    let d := s.splitRootFreezeRecord t.frozen t.root p
    s.openRootPositiveBranchWeight t v d.2 d.2 r reg clearance cap visitors fill q t.selection d.1 =
      s.warmTransportClosedSelectionWeight t.frozen v r reg clearance cap visitors fill q t.selection p := by
  intro d
  have hAttach : attachFreezeRecord s t.root d.2 t.frozen d.1 = p :=
    (s.splitRootFreezeRecord t.frozen t.root).symm_apply_apply p
  rw [s.openRootPositiveBranchWeight_eq_warmTransportClosedSelection v r reg clearance cap visitors fill t d.2 d.1 q,
    hAttach]

omit [Fintype s.Exposed] in
/-- Any available free root can be used to verify joint measurability of
the same closed selected density. -/
theorem measurable_warmTransportClosedSelectionWeight_of_freeRoot (q : ℝ) :
    Measurable (s.warmTransportClosedSelectionWeight t.frozen v r reg clearance cap visitors fill q t.selection) := by
  let e := s.splitRootFreezeRecord t.frozen t.root
  let f (p : Z × Torus b.side) := s.openRootPositiveBranchWeight t v p.2 p.2 r reg clearance cap visitors fill q
    t.selection p.1
  have hF : Measurable f := s.measurable_openRootPositiveBranchWeight_diagonal t v r reg clearance cap visitors fill q
  have hEq : f ∘ e = s.warmTransportClosedSelectionWeight t.frozen v r reg clearance cap visitors fill q t.selection :=
    funext fun p ↦ s.openRootPositiveBranchWeight_splitRootFreezeRecord_eq_closed v r reg clearance cap visitors fill t p q
  exact hEq ▸ hF.comp e.measurable

end
end BoseEinstein.OpenArmWholePeriodStitch
