import BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile
import BoseEinstein.OpenArmWholePeriodTaggedDiagonal
import BoseEinstein.DeletionTransportSigmaEnvironment

/-! The closed root position and tagged warm remainder can be varied jointly. -/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

namespace OpenArmWholePeriodStitch

open private attachFreezeRecord insertOpenRootExterior from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private openRootRecordedContext_diag openRootFreezeRecordDensity_diag openRootFreezeAllowed_diag
  from BoseEinstein.OpenArmWholePeriodTaggedDiagonal

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F

private theorem measurable_attachFreezeRecord_joint :
    Measurable (fun p : Z × X ↦ attachFreezeRecord s t.root p.2 F p.1) := by
  change Measurable (fun p : Z × X ↦ ((s.splitRootLiftedExterior t.root).symm (p.1.1, p.2), p.1.2))
  exact ((s.splitRootLiftedExterior t.root).symm.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    measurable_fst.snd

variable [Fintype s.Exterior] [DiscreteMeasurableSpace s.Arm]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "attach" => (fun p : Z × X ↦ attachFreezeRecord s t.root (Prod.snd p) F (Prod.fst p))
local notation "G" => s.physicalFreezeGeometry r reg clearance cap visitors fill
local notation "ends" => s.physicalFreezeEnds

set_option maxHeartbeats 1100000 in
private theorem measurable_openRootTestedArmMass_diagonal (j : RemainingArm F) :
    Measurable (fun p : Z × X ↦ s.openRootTestedArmKernel t.root v p.2 p.2 r reg clearance cap visitors
      F fill j p.1 univ) := by
  let K := (s.liftedFreezeArmKernel j.val).comap (fun p : Z × X ↦ (attach p).1)
    (measurable_attachFreezeRecord_joint s t).fst
  let S : Set (s.PhysicalFreezeBranchRecord F × s.FreezeArm) :=
    {p | p.2 ∈ (G).allowedArms Finset.univ F ends fill p.1 j}
  let w := S.indicator (s.physicalFreezeUnaryDensity F v j)
  have hS : MeasurableSet S := (G).measurableSet_recordedSectionArmAllowed Finset.univ F ends
    s.measurable_physicalFreezeEnds fill j
  have hw : Measurable w := (s.measurable_physicalFreezeUnaryDensity F v j).indicator hS
  let H (p : (Z × X) × s.FreezeArm) := w (attach p.1, p.2)
  have hH : Measurable H := hw.comp ((measurable_attachFreezeRecord_joint s t).prodMap measurable_id)
  have hMeas : Measurable (fun p : Z × X ↦ ∫⁻ a, H (p, a) ∂K p) := hH.lintegral_kernel_prod_right'
  convert hMeas using 1
  funext p
  rw [s.openRootTestedArmKernel_apply t.root v p.2 p.2 r reg clearance cap visitors F fill p.1 j,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hAllow := openRootFreezeAllowed_diag s t p.2 r reg clearance cap visitors fill
    (p.1, fun _ ↦ fill) j
  change _ = ∫⁻ a, w (attach p, a) ∂K p
  rw [hAllow]
  have hK : K p = s.openRootFreezeArmKernel t.root p.2 p.2 j.val p.1.1 := by
    simp only [K, Kernel.comap_apply, liftedFreezeArmKernel, openRootFreezeArmKernel,
      openRootLiftedArmKernel, ite_self, attachFreezeRecord, insertOpenRootExterior,
      splitRootLiftedExterior_symm_apply, projectLiftedExterior]
    rfl
  rw [← hK]
  have hSp : MeasurableSet ((G).allowedArms Finset.univ F ends fill (attach p) j) :=
    measurable_prodMk_left (x := attach p) hS
  change (∫⁻ a in (G).allowedArms Finset.univ F ends fill (attach p) j,
    s.openRootFreezeUnaryDensity t.root v p.2 F j (p.1, a) ∂K p) = _
  rw [← lintegral_indicator hSp]
  rfl

set_option maxHeartbeats 1200000 in
/-- The selected closed diagonal density is measurable jointly in the
removed root position and the observed frozen remainder. -/
theorem measurable_openRootPositiveBranchWeight_diagonal (q : ℝ) :
    Measurable (fun p : Z × X ↦ s.openRootPositiveBranchWeight t v p.2 p.2 r reg clearance cap visitors
      fill q t.selection p.1) := by
  let S : Set (s.PhysicalFreezeBranchRecord F) := (G).validRecords Finset.univ F ends fill
  let d := S.indicator (s.physicalFreezeRecordDensity F v fill)
  have hS : MeasurableSet S := (G).measurableSet_recordedSectionValid Finset.univ F ends
    s.measurable_physicalFreezeEnds fill
  have hd : Measurable d := (s.measurable_physicalFreezeRecordDensity F v fill).indicator hS
  have hProd : Measurable (fun p : Z × X ↦ ∏ j : RemainingArm F,
      s.openRootTestedArmKernel t.root v p.2 p.2 r reg clearance cap visitors F fill j p.1 univ) :=
    Finset.measurable_prod _ fun j _ ↦ s.measurable_openRootTestedArmMass_diagonal t v r reg clearance cap visitors fill j
  have hSel : Measurable (fun p : Z × X ↦ ENNReal.ofReal
      (s.openRootSelectionWeight t.root v 0 0 r reg clearance cap visitors F fill p.1 q t.selection)) :=
    ((s.measurable_openRootSelectionWeight t.root v 0 0 r reg clearance cap visitors F fill q t.selection).comp
      measurable_fst).ennreal_ofReal
  convert ((hd.comp (measurable_attachFreezeRecord_joint s t)).mul hProd).mul hSel using 1
  funext p
  let sample : s.OpenRootFreezeBranch t.root F := (p.1, fun _ ↦ fill)
  let G' := s.openRootPhysicalFreezeGeometry t.root p.2 r reg clearance cap visitors fill
  let ends' := s.openRootPhysicalFreezeEnds t.root p.2 p.2
  let S' := G'.validRecords Finset.univ F ends' fill
  have hValid : p.1 ∈ S' ↔ attach p ∈ S := by
    change sample.1 ∈ (s.openRootPhysicalFreezeGeometry t.root p.2 r reg clearance cap visitors fill).validRecords
      Finset.univ F (s.openRootPhysicalFreezeEnds t.root p.2 p.2) fill ↔
      (s.closeOpenTaggedSample t p.2 sample).1 ∈ (G).validRecords Finset.univ F ends fill
    simp only [OpenArmLocalVertexFreezeGeometry.validRecords, mem_ofPred_eq]
    rw [openRootRecordedContext_diag s t p.2 r reg clearance cap visitors fill sample,
      s.openRootPhysicalFreezeEnds_diag t p.2 sample.1.1]
    rfl
  unfold openRootPositiveBranchWeight openRootPositiveFrozenBase
  rw [s.openRootSelectionWeight_congr_freeRoot t p.2 p.2 0 0 r reg clearance cap visitors fill v p.1 q]
  have hRecord := openRootFreezeRecordDensity_diag s t p.2 v fill sample
  change S'.indicator _ p.1 * _ * _ = d (attach p) * _ * _
  by_cases h : p.1 ∈ S'
  · rw [indicator_of_mem h, show d (attach p) = _ from indicator_of_mem (hValid.mp h) _]
    rw [hRecord]
    rfl
  · rw [indicator_of_notMem h, show d (attach p) = 0 from indicator_of_notMem (fun h' ↦ h (hValid.mpr h')) _]

end OpenArmWholePeriodStitch

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
  (D : Finset (Fin b.particles)) (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
  (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
  (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
  (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)
  (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

set_option maxHeartbeats 500000 in
theorem measurable_canonicalFibreOpenPositiveWeight_diagonal (q : ℝ) :
    Measurable (fun p : s.OpenRootFreezeRecord t.root t.frozen × Torus b.side ↦
      s.canonicalFibreOpenPositiveWeight D t hFree hFrozen hSelected a c v r reg clearance cap visitors
        fill q p.2 p.2 p.1) := by
  let s' := s.canonicalFibreStitch D a c hFree
  let t' : s'.FreeRootTag := s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
  let Z := s.OpenRootFreezeRecord t.root t.frozen
  let Z' := s'.OpenRootFreezeRecord t'.root t'.frozen
  let e : Z ≃ᵐ Z' := s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
  let f (p : Z × Torus b.side) : Z' × Torus b.side := (e p.1, p.2)
  have hf : Measurable f := (e.measurable.comp (measurable_fst : Measurable (Prod.fst : Z × Torus b.side → Z))).prodMk
    measurable_snd
  let W (p : Z' × Torus b.side) : ℝ≥0∞ :=
    s'.openRootPositiveBranchWeight t' v p.2 p.2 r reg clearance cap visitors fill q t'.selection p.1
  have hW : Measurable W := measurable_openRootPositiveBranchWeight_diagonal s' t' v r reg clearance cap visitors fill q
  change Measurable (W ∘ f)
  exact hW.comp hf

end OpenArmWholePeriodStitch

variable (b : Box) (T : Temperature) (k : ℕ) (v : Interaction)
  (r reg clearance : ℝ) (cap visitors : ℕ)

set_option maxHeartbeats 900000 in
private theorem measurable_wholePeriodCanonicalTerminalProfile_on_fibre (q : ℝ) (home : Set (Torus b.side))
    (hHome : MeasurableSet home) (i : WholePeriodCanonicalRecordTag b T k) :
    Measurable (fun p : WholePeriodCanonicalRemainderFibre b T k i × Torus b.side ↦
      wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors q home p.2 ⟨i, p.1⟩) := by
  let j := wholePeriodCanonicalRecordRepresentative b T k i
  let s := j.stitch
  let t := j.tag
  let D := j.recorded
  let hFree := s.active_of_not_mem_recordedNames t
  let hFrozen := s.mem_recordedNames_of_frozen t
  let hSelected := s.mem_recordedNames_of_selected t
  let fill := s.canonicalFreezeFill t.root
  let Z := WholePeriodCanonicalRemainderFibre b T k i × Torus b.side
  let branch (a : j.Left) (c : j.Right) (p : Z) :=
    s.canonicalFibreOpenPositiveWeight D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill q p.2 p.2 p.1
  change Measurable (fun p : Z ↦ ∑ a : j.Left, ∑ c : j.Right,
    (wholePeriodCanonicalRetainedRootSet b T k r j a c home).indicator
      (fun z ↦ branch a c (z, p.2)) p.1)
  apply Finset.measurable_sum _
  intro a _
  apply Finset.measurable_sum _
  intro c _
  let S := wholePeriodCanonicalRetainedRootSet b T k r j a c home
  have hBranch : Measurable (branch a c) :=
    s.measurable_canonicalFibreOpenPositiveWeight_diagonal t D hFree hFrozen hSelected a c v r reg clearance
      cap visitors fill q
  have hS : MeasurableSet S := measurableSet_wholePeriodCanonicalRetainedRootSet b T k r j a c home hHome
  have hEq : (fun p : Z ↦ S.indicator (fun z ↦ branch a c (z, p.2)) p.1) =
      (Prod.fst ⁻¹' S).indicator (branch a c) := by
    funext p
    simp only [indicator, mem_preimage, Prod.mk.eta]
  rw [hEq]
  exact hBranch.indicator (measurable_fst hS)

set_option maxHeartbeats 1100000 in
/-- Terminal averaging uses a jointly measurable density on the same
canonical remainder and physical terminal coordinate. -/
theorem measurable_wholePeriodCanonicalTerminalProfile_joint (q : ℝ) (home : Set (Torus b.side))
    (hHome : MeasurableSet home) :
    Measurable (fun p : WholePeriodCanonicalRemainder b T k × Torus b.side ↦
      wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors q home p.2 p.1) := by
  let g (p : WholePeriodCanonicalRemainder b T k × Torus b.side) :=
    wholePeriodCanonicalTerminalProfile b T k v r reg clearance cap visitors q home p.2 p.1
  intro A hA
  let e (i : WholePeriodCanonicalRecordTag b T k) :=
    Prod.map (Sigma.mk i : WholePeriodCanonicalRemainderFibre b T k i → WholePeriodCanonicalRemainder b T k)
      (id : Torus b.side → Torus b.side)
  have hMeas (i : WholePeriodCanonicalRecordTag b T k) : Measurable (g ∘ e i) :=
    measurable_wholePeriodCanonicalTerminalProfile_on_fibre b T k v r reg clearance cap visitors q home hHome i
  have hSet : g ⁻¹' A = ⋃ i, e i '' ((g ∘ e i) ⁻¹' A) := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨p.1.1, (p.1.2, p.2), hp, rfl⟩
    · intro hp
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp hp
      exact hu
  change MeasurableSet (g ⁻¹' A)
  rw [hSet]
  apply MeasurableSet.iUnion
  intro i
  exact ((measurableEmbedding_deletionSigmaMk i).prodMap MeasurableEmbedding.id).measurableSet_image.mpr (hMeas i hA)

end
end BoseEinstein
