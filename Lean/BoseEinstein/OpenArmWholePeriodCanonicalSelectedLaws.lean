import BoseEinstein.OpenArmWholePeriodCanonicalGraphTransport

/-! The normalized tested laws of the recorded whole-period arms. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private openRootCommonTrialArm map_canonicalFibreCommonTrialArm
  from BoseEinstein.OpenArmWholePeriodCanonicalTestedArm
open private openRootNormalizedArmKernel_apply from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private openRootTrialArm openRootTestedArmWeight measurable_openRootTestedArmWeight
  from BoseEinstein.OpenArmWholePeriodOpenPositiveExpansion
open private openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private openRootPhysicalFreezeEnds_nonroot_read from BoseEinstein.OpenArmWholePeriodCanonicalFibreClearance

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "t'" => s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
local notation "ρ" => s.fibreClosingRelink D a c
local notation "eA" => s.canonicalFibrePhysicalArmEquiv D a c hFree
local notation "eI" => s.canonicalFibreMarkEquiv D a c hFree
local notation "L" => s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "R" => RemainingArm F
local notation "eR" => s.canonicalFibreSurvivorEquiv D t hFree hFrozen hSelected a c
local notation "tag" => s.canonicalFibreRetagArmEquiv D hFree a c

private theorem canonicalFibrePhysicalArmEquiv_eq_of_recorded (i : s.Arm) (hi : s.first i.1.val ∈ D) : eA i = i := by
  rcases i with ⟨i, d⟩
  cases d
  · rfl
  · have hρ : ρ i.val = i.val := by
      unfold fibreClosingRelink
      rw [Equiv.Perm.mul_apply, s.fibreIncomingLegPerm_eq_of_recorded D c _ hi, s.fibreOutgoingLegPerm_eq_of_recorded D a _ hi]
    exact Prod.ext (Subtype.ext hρ) rfl

/-- The frozen and positively recorded names are fixed by both free
assignments. This is the latter assertion on anchored surviving indices. -/
theorem canonicalFibreSurvivorEquiv_eq_of_selected (j : R) (hj : t.selection j = true) : eR j = j := by
  apply Subtype.ext
  exact ((s').freezeArmIndex).injective ((s.canonicalFibreSurvivorEquiv_arm D t hFree hFrozen hSelected a c j).trans
    (s.canonicalFibrePhysicalArmEquiv_eq_of_recorded D hFree a c (s.freezeArmIndex j.val) (hSelected j hj)))

theorem canonicalFibreSurvivorEquiv_selection (j : R) : t.selection (eR j) = t.selection j := by
  cases hj : t.selection j
  · cases hj' : t.selection (eR j)
    · rfl
    · have h := (eR).injective (s.canonicalFibreSurvivorEquiv_eq_of_selected D t hFree hFrozen hSelected a c (eR j) hj')
      rw [h] at hj'
      exact hj'.symm.trans hj
  · rw [s.canonicalFibreSurvivorEquiv_eq_of_selected D t hFree hFrozen hSelected a c j hj, hj]

private theorem canonicalFibreSelectedAssignedMark (j : R) (hj : t.selection j = true) :
    (eI).symm (eR j).val.1 = j.val.1 := by
  erw [s.canonicalFibreSurvivorEquiv_eq_of_selected D t hFree hFrozen hSelected a c j hj]
  apply (Equiv.symm_apply_eq eI).mpr
  exact (Subtype.ext (s.fibreOutgoingLegPerm_eq_of_recorded D a _ (hSelected j hj))).symm

private theorem openRootCommonTrialArm_eq_selfAtZero (z : Z) (j : R) :
    openRootCommonTrialArm s t z j j.val.1 0 0 = s.openRootFreezeArmKernel t.root 0 0 j.val z.1 := by
  let q := s.freezeArmIndex j.val
  let p := (s.splitRootExposed t.root).symm (0, z.1.1)
  have hp : s.openRootCommonArmPins t z j j.val.1 0 0 = s.freezePins q p := by
    apply Prod.ext
    · funext d
      change (s.freezePins q p).1 0 = (s.freezePins q p).1 d
      simp only [s.freezePins_eq_exposed]
    · funext d
      change s.openRootPhysicalFreezeEnds t.root 0 0 z.1 j.val.1 j.val.2 = (s.freezePins q p).2 d
      rw [s.freezePins_eq_exposed]
      change _ = p (s.rootExposedVertex j.val.1)
      by_cases hj : j.val.1 = t.root
      · rw [hj, openRootPhysicalFreezeEnds, ite_eq_left rfl, ite_self]
        exact (s.insertRootExposed_root t.root 0 z.1.1).symm
      · rw [openRootPhysicalFreezeEnds_nonroot_read s t 0 0 z j.val.1 hj j.val.2]
        exact (s.insertRootExposed_other t.root 0 z.1.1 ⟨s.rootExposedVertex j.val.1, _⟩).symm
  change (openArmTaggedLiftedPinnedKernel q b.side s.armDuration.property) (s.openRootCommonArmPins t z j j.val.1 0 0) =
    (openArmTaggedLiftedPinnedKernel q b.side s.armDuration.property) (s.freezePins q ((s.splitRootExposed t.root).symm ((if q.2 then 0 else 0), z.1.1)))
  rw [ite_self, hp]

variable [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "tested" => s.openRootTestedArmKernel t.root v 0 0 r reg clearance cap visitors F fill
local notation "norm" => s.openRootNormalizedArmKernel t.root v 0 0 r reg clearance cap visitors F fill
local notation "norm'" => openRootNormalizedArmKernel (s.canonicalFibreStitch D a c hFree)
  (FreeRootTag.root t') v 0 0 r reg clearance cap visitors F fill

private theorem openRootCommonTestedArm_eq_selfAtZero (z : Z) (j : R) :
    s.openRootCommonTestedArm t v r reg clearance cap visitors fill z j j.val.1 0 0 = tested j z := by
  let K := openRootTrialArm s t.root 0 0 F j
  let w := openRootTestedArmWeight s t.root v 0 0 r reg clearance cap visitors F fill j
  have hw : Measurable w := measurable_openRootTestedArmWeight s t.root v 0 0 r reg clearance cap visitors F fill j
  have hw' : Measurable (Function.uncurry (Function.curry w)) := by simpa only [Function.uncurry_curry] using hw
  unfold openRootCommonTestedArm openRootTestedArmKernel
  change _ = (K.withDensity (Function.curry w)) z
  rw [Kernel.withDensity_apply K hw', s.openRootCommonTrialArm_eq_selfAtZero t z j]
  apply congrArg (Measure.withDensity _)
  funext p
  let T := ((s.openRootPhysicalFreezeGeometry t.root 0 r reg clearance cap visitors fill).allowedArms
    Finset.univ F (s.openRootPhysicalFreezeEnds t.root 0 0) fill z j)
  let S := {q | ((s.physicalFreezeSampledLayout r reg clearance cap visitors).context (openRootRecordedSample s t 0 0 fill z)).ArmPass
    F (openRootRecordedSample s t 0 0 fill z).2 j.val.1 j.val.2
    (q, s.openRootPhysicalFreezeEnds t.root 0 0 z.1 j.val.1 j.val.2)}
  have hM : p ∈ T ↔ p ∈ S := by
    change (j.val.1 ∈ Finset.univ → _) ↔ _
    simp only [Finset.mem_univ, true_implies]
    rfl
  change S.indicator (fun q ↦ s.openRootFreezeUnaryDensity t.root v 0 F j (z, q)) p = w (z, p)
  unfold w openRootTestedArmWeight
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp, indicator_of_mem (show (z, p) ∈ _ from hM.mpr hp)]
  · rw [indicator_of_notMem hp, indicator_of_notMem (show (z, p) ∉ _ from fun h ↦ hp (hM.mp h))]

/-- The chosen physical arm marginals agree exactly when transported to
the crossed fibre, including the zero-mass fallback of normalization. -/
theorem map_canonicalFibreNormalizedSelectedArm (z : Z) (j : R) (hj : t.selection j = true) :
    (norm j z).map tag = norm' (eR j) (L z) := by
  have hAssign := s.canonicalFibreSelectedAssignedMark D t hFree hFrozen hSelected a c j hj
  have hTest := s.map_openRootCommonTestedArm_eq D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill z j 0 0
  erw [hAssign, s.openRootCommonTestedArm_eq_selfAtZero t v r reg clearance cap visitors fill z j] at hTest
  have hBase := map_canonicalFibreCommonTrialArm s D t hFree hFrozen hSelected a c z j 0 0
  erw [hAssign, s.openRootCommonTrialArm_eq_selfAtZero t z j] at hBase
  have hMass := congrArg (fun μ : Measure (s').FreezeArm ↦ μ Set.univ) hTest
  erw [Measure.map_apply (tag).measurable MeasurableSet.univ, Set.preimage_univ] at hMass
  have hNorm := openRootNormalizedArmKernel_apply s t 0 0 r reg clearance cap visitors fill v z j
  have hNorm' := openRootNormalizedArmKernel_apply (s') (t') 0 0 r reg clearance cap visitors fill v (L z) (eR j)
  erw [hNorm, hNorm', ← hMass]
  by_cases h : tested j z Set.univ = 0
  · erw [ite_eq_left h, ite_eq_left h]
    exact hBase
  · erw [ite_eq_right h, ite_eq_right h, Measure.map_smul _ (tag).measurable.aemeasurable]
    exact congrArg (fun μ : Measure (s').FreezeArm ↦ (tested j z Set.univ)⁻¹ • μ) hTest

end
end BoseEinstein.OpenArmWholePeriodStitch
