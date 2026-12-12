import BoseEinstein.OpenArmWholePeriodCanonicalArmInteractions
import BoseEinstein.OpenArmPinnedPathReverse

/-! The actual tested arm kernel in common anchor and assigned-mark coordinates. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory ProbabilityTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical

open private openRootRecordedSample from BoseEinstein.OpenArmWholePeriodOpenSelectionLocality
open private openRootTrialArm openRootTestedArmWeight measurable_openRootTestedArmWeight
  from BoseEinstein.OpenArmWholePeriodOpenPositiveExpansion
open private openRootPhysicalFreezeEnds_nonroot_read from BoseEinstein.OpenArmWholePeriodCanonicalFibreClearance
open private canonicalFibrePhysicalArmEquiv_side from BoseEinstein.OpenArmWholePeriodCanonicalArmInteractions
open private armStart armEnd from BoseEinstein.OpenArmWholePeriodStitchFibres
open private freezeAnchor_ne_rootExposed from BoseEinstein.OpenArmWholePeriodTaggedRemainderCoordinates

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "t'" => s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
local notation "eA" => s.canonicalFibrePhysicalArmEquiv D a c hFree
local notation "eI" => s.canonicalFibreMarkEquiv D a c hFree
local notation "L" => s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "R" => RemainingArm F
local notation "eR" => s.canonicalFibreSurvivorEquiv D t hFree hFrozen hSelected a c

/-- The anchored change of tag is a measurable equivalence and does not
change the winding or Brownian bridge noise. -/
def canonicalFibreRetagArmEquiv : s.FreezeArm ≃ᵐ (s').FreezeArm :=
  ({ toEquiv := eA
     measurable_toFun := Measurable.of_discrete
     measurable_invFun := Measurable.of_discrete } : s.Arm ≃ᵐ (s').Arm).prodCongr (MeasurableEquiv.refl _)

local notation "tag" => s.canonicalFibreRetagArmEquiv D hFree a c

theorem canonicalFibreSurvivorEquiv_side (j : R) : (eR j).val.2 = j.val.2 := by
  have h := congrArg Prod.snd (s.canonicalFibreSurvivorEquiv_arm D t hFree hFrozen hSelected a c j)
  rw [canonicalFibrePhysicalArmEquiv_side s D hFree a c] at h
  exact finTwoEquiv.injective (Bool.not_injective h)

theorem canonicalFibreSurvivorEquiv_attachedMark (j : R) :
    (eI).symm (eR j).val.1 = s.canonicalFibreAttachedMark D a c hFree (s.freezeArmIndex j.val) :=
  congrArg ((eI).symm ∘ Prod.fst) (s.canonicalFibreSurvivorEquiv_arm D t hFree hFrozen hSelected a c j)

/-- The physical pins for an anchored survivor and an assigned original
mark on the common record. The anchor remains fixed when the mark moves. -/
def openRootCommonArmPins (z : Z) (j : R) (i : s.Active) (x y : Torus b.side) : LabelledEndpoints ⟨1, b.side⟩ :=
  (fun _ ↦ s.observedFreezeAnchor F ((s.splitRootExposed t.root).symm (0, z.1.1)) j,
    fun _ ↦ s.openRootPhysicalFreezeEnds t.root x y z.1 i j.val.2)

private def openRootCommonTrialArm (z : Z) (j : R) (i : s.Active) (x y : Torus b.side) : Measure s.FreezeArm :=
  openArmTaggedLiftedPinnedKernel (s.freezeArmIndex j.val) b.side s.armDuration.property
    (s.openRootCommonArmPins t z j i x y)

set_option maxHeartbeats 1200000 in
private theorem canonicalFibreOpenRootArmPins_eq (z : Z) (j : R) (x y : Torus b.side) :
    let d := (s').freezeArmIndex (eR j).val
    let w := if d.2 then y else x
    (s').freezePins d (((s').splitRootExposed (t').root).symm (w, (L z).1.1)) =
      s.openRootCommonArmPins t z j ((eI).symm (eR j).val.1) x y := by
  intro d w
  let Q := s.freezeArmIndex j.val
  let i := (eI).symm (eR j).val.1
  let z₀ := (s.splitRootExposed t.root).symm (w, z.1.1)
  have ih : d = eA Q := s.canonicalFibreSurvivorEquiv_arm D t hFree hFrozen hSelected a c j
  have hi : s.canonicalFibreAttachedMark D a c hFree Q = i :=
    (s.canonicalFibreSurvivorEquiv_attachedMark D t hFree hFrozen hSelected a c j).symm
  have hInsert := s.canonicalFibreExposed_insertRoot D a c hFree t.root w z.1.1
  change (s').freezePins d (((s').splitRootExposed (eI t.root)).symm (w,
    (MeasurableEquiv.piCongrLeft (fun _ : (s').RootRemovedExposed (eI t.root) ↦ Torus b.side)
      (s.canonicalFibreRootRemovedExposedEquiv D a c hFree t.root)) z.1.1)) = _
  rw [← hInsert, ih, s.canonicalFibrePhysicalArm_freezePins D a c hFree z₀ Q, hi]
  apply Prod.ext
  · funext n
    change z₀ (if Q.2 then armStart s Q else armEnd s Q) = (s.freezePins Q ((s.splitRootExposed t.root).symm (0, z.1.1))).1 0
    have hQ (q : Torus b.side) : ((s.freezePins Q ((s.splitRootExposed t.root).symm (q, z.1.1))).1 0) =
        z.1.1 ⟨if Q.2 then armStart s Q else armEnd s Q, freezeAnchor_ne_rootExposed s t.root Q⟩ := by
      simp only [s.freezePins_insertRootExposed]
    rw [hQ 0]
    exact s.insertRootExposed_other t.root w z.1.1
      ⟨if Q.2 then armStart s Q else armEnd s Q, freezeAnchor_ne_rootExposed s t.root Q⟩
  · funext n
    change z₀ (s.rootExposedVertex i) = s.openRootPhysicalFreezeEnds t.root x y z.1 i j.val.2
    by_cases h : i = t.root
    · change ((s.splitRootExposed t.root).symm (w, z.1.1)) (s.rootExposedVertex i) = _
      rw [h, s.insertRootExposed_root, openRootPhysicalFreezeEnds, ite_eq_left rfl]
      change w = if j.val.2 = 0 then y else x
      have hb : (s.freezeArmIndex j.val).2 = true ↔ j.val.2 = 0 :=
        (show ∀ i : Fin 2, (!(finTwoEquiv i)) = true ↔ i = 0 by decide) j.val.2
      change (if d.2 then y else x) = _
      rw [ih, canonicalFibrePhysicalArmEquiv_side s D hFree a c Q]
      simp only [Q, hb]
    · rw [openRootPhysicalFreezeEnds_nonroot_read s t x y z i h j.val.2]
      exact s.insertRootExposed_other t.root w z.1.1 ⟨s.rootExposedVertex i, _⟩

private theorem map_canonicalFibreCommonTrialArm (z : Z) (j : R) (x y : Torus b.side) :
    (s.openRootCommonTrialArm t z j ((eI).symm (eR j).val.1) x y).map tag =
      (s').openRootFreezeArmKernel (t').root x y (eR j).val (L z).1 := by
  let d := (s').freezeArmIndex (eR j).val
  let w := if d.2 then y else x
  let P := s.openRootCommonArmPins t z j ((eI).symm (eR j).val.1) x y
  let Q := s.freezeArmIndex j.val
  have hPins := s.canonicalFibreOpenRootArmPins_eq D t hFree hFrozen hSelected a c z j x y
  change (openArmTaggedLiftedPinnedKernel Q b.side s.armDuration.property P).map tag =
    openArmTaggedLiftedPinnedKernel d b.side (s').armDuration.property
      ((s').freezePins d (((s').splitRootExposed (t').root).symm (w, (L z).1.1)))
  rw [show (s').freezePins d (((s').splitRootExposed (t').root).symm (w, (L z).1.1)) = P from hPins]
  have hQ : Measurable (Prod.mk Q : OpenArmPinnedSample → s.FreezeArm) := measurable_prodMk_left
  have hd : Measurable (Prod.mk d : OpenArmPinnedSample → (s').FreezeArm) := measurable_prodMk_left
  simp only [openArmTaggedLiftedPinnedKernel, Kernel.map_apply _ hQ, Kernel.map_apply _ hd,
    Measure.map_map (tag).measurable hQ]
  have hMap : tag ∘ Prod.mk Q = Prod.mk d := by
    funext p
    exact congrArg (fun arm ↦ (arm, p)) (s.canonicalFibreSurvivorEquiv_arm D t hFree hFrozen hSelected a c j).symm
  rw [hMap]
  rfl

variable [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "H" => s.physicalFreezeSampledLayout r reg clearance cap visitors
local notation "obs" => fun x y z ↦ openRootRecordedSample s t x y fill z

/-- The tested law of one anchored arm, keeping the rest of the actual
frozen record and assigning just one proposed original mark to this arm. -/
def openRootCommonTestedArm (z : Z) (j : R) (i : s.Active) (x y : Torus b.side) : Measure s.FreezeArm :=
  (s.openRootCommonTrialArm t z j i x y).withDensity
    ({p | ((H).context (obs x y z)).ArmPass F (obs x y z).2 i j.val.2
      (p, s.openRootPhysicalFreezeEnds t.root x y z.1 i j.val.2)}.indicator
        (fun p ↦ s.openRootFreezeUnaryDensity t.root v x F j (z, p)))

set_option maxHeartbeats 1800000 in
/-- The actual crossed tested bridge is the common anchored tested law
with its own assigned name and the transported physical arm tag. -/
theorem map_openRootCommonTestedArm_eq (z : Z) (j : R) (x y : Torus b.side) :
    (s.openRootCommonTestedArm t v r reg clearance cap visitors fill z j ((eI).symm (eR j).val.1) x y).map tag =
      (s').openRootTestedArmKernel (t').root v x y r reg clearance cap visitors F fill (eR j) (L z) := by
  let i := (eI).symm (eR j).val.1
  let μ := s.openRootCommonTrialArm t z j i x y
  let κ := openRootTrialArm (s') (t').root x y F (eR j)
  let _ : IsMarkovKernel κ := by unfold κ openRootTrialArm; infer_instance
  let f := openRootTestedArmWeight (s') (t').root v x y r reg clearance cap visitors F fill (eR j)
  let T := tag
  have hf : Measurable f := measurable_openRootTestedArmWeight (s') (t').root v x y r reg clearance cap visitors F fill (eR j)
  have hμ : MeasurePreserving T μ (κ (L z)) :=
    ⟨T.measurable, s.map_canonicalFibreCommonTrialArm D t hFree hFrozen hSelected a c z j x y⟩
  have hSide := s.canonicalFibreSurvivorEquiv_side D t hFree hFrozen hSelected a c j
  let S : Set s.FreezeArm := {q | ((H).context (obs x y z)).ArmPass F (obs x y z).2 i j.val.2
    (q, s.openRootPhysicalFreezeEnds t.root x y z.1 i j.val.2)}
  let G := (s').openRootPhysicalFreezeGeometry (t').root x r reg clearance cap visitors fill
  let S' : Set ((s').OpenRootFreezeRecord (t').root F × (s').FreezeArm) :=
    {q | q.2 ∈ G.allowedArms Finset.univ F ((s').openRootPhysicalFreezeEnds (t').root x y) fill q.1 (eR j)}
  let u (q : s.FreezeArm) := s.openRootFreezeUnaryDensity t.root v x F j (z, q)
  let u' := (s').openRootFreezeUnaryDensity (t').root v x F (eR j)
  have hW : S.indicator u = (fun p ↦ f (L z, p)) ∘ T := by
    funext p
    have hTest := s.canonicalFibreOpenRootAllowedArm_iff D t hFree hFrozen hSelected a c r reg clearance cap visitors fill x y z (eR j) p
    dsimp only at hTest
    rw [hSide] at hTest
    have hUnary := s.canonicalFibreOpenRootFreezeUnaryDensity_eq D t hFree hFrozen hSelected a c v x x z j p
    have hM : (L z, T p) ∈ S' ↔ p ∈ S := hTest
    change S.indicator u p = S'.indicator u' (L z, T p)
    by_cases h : p ∈ S
    · erw [indicator_of_mem h, indicator_of_mem (hM.mpr h)]
      exact hUnary.symm
    · erw [indicator_of_notMem h, indicator_of_notMem (fun hm ↦ h (hM.mp hm))]
  unfold openRootCommonTestedArm openRootTestedArmKernel
  change (μ.withDensity (S.indicator u)).map T = (κ.withDensity (Function.curry f)) (L z)
  have hfZ : Measurable (fun p ↦ f (L z, p)) := hf.comp measurable_prodMk_left
  erw [hW, map_withDensity_comp_of_preserving hμ hfZ]
  have hff : Measurable (Function.uncurry (Function.curry f)) := by simpa only [Function.uncurry_curry] using hf
  exact (Kernel.withDensity_apply κ hff (L z)).symm

end
end BoseEinstein.OpenArmWholePeriodStitch
