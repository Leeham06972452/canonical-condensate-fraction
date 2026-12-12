import BoseEinstein.OpenArmWholePeriodCanonicalTestedArm

/-! The one-side products depend on the corresponding original canonical assignment alone. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical BigOperators

open private canonicalFibreOpenRootArmPins_eq from BoseEinstein.OpenArmWholePeriodCanonicalTestedArm

noncomputable section

set_option maxHeartbeats 1200000

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (a : CanonicalAssignmentFibre D s.first) (c : CanonicalAssignmentFibre D s.second)

local notation "s'" => s.canonicalFibreStitch D a c hFree
local notation "t'" => s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
local notation "eI" => s.canonicalFibreMarkEquiv D a c hFree
local notation "L" => s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "R" => RemainingArm F
local notation "eR" => s.canonicalFibreSurvivorEquiv D t hFree hFrozen hSelected a c
local notation "tag" => s.canonicalFibreRetagArmEquiv D hFree a c
local notation "assigned" => fun j ↦ Equiv.symm eI (Prod.fst (Subtype.val (eR j)))

private theorem canonicalFibreOneArmHeat_eq (z : Z) (j : R) (x y : Torus b.side) :
    (s').openRootOneArmHeat (t') x y (L z) (eR j).val =
      bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1)
        (s.openRootCommonArmPins t z j (assigned j) x y) := by
  let p := (s').freezeArmIndex (eR j).val
  let E := ((s').splitRootExposed (t').root).symm ((if p.2 then y else x), (L z).1.1)
  have hPins : (s').freezePins p E = s.openRootCommonArmPins t z j (assigned j) x y :=
    canonicalFibreOpenRootArmPins_eq s D t hFree hFrozen hSelected a c z j x y
  rw [← hPins]
  change bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1) ((s').armEndpoints E p) = _
  unfold freezePins
  split
  · rfl
  · exact bridgeEndpointKernel_comp_reverse _ _ _ measurable_const

variable [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "commonSideFactor" => fun z j i ξ ↦
  bridgeEndpointKernel (Box.mk 1 b.side) s.armDuration.val (fun _ ↦ 1) (s.openRootCommonArmPins t z j i ξ ξ) *
    s.openRootCommonTestedArm t v r reg clearance cap visitors fill z j i ξ ξ Set.univ

/-- On the common whole-period record, a side product runs over the
same physical arms, with each name attached by its own assignment. -/
theorem canonicalFibreSurvivingSideWeight_eq_commonProduct (z : Z) (d : Fin 2) (ξ : Torus b.side) :
    s.canonicalFibreSurvivingSideWeight D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill z d ξ =
      if s.openRootEndpointClearance t clearance z ξ then
        ∏ j ∈ (Finset.univ : Finset R).filter (fun j ↦ j.val.2 = d), commonSideFactor z j (assigned j) ξ
      else 0 := by
  have hClear := s.canonicalFibreOpenRootEndpointClearance_iff D t hFree hFrozen hSelected a c clearance z ξ
  let g (j : R) := (s').openRootOneArmHeat (t') ξ ξ (L z) j.val *
    (s').openRootTestedArmKernel (t').root v ξ ξ r reg clearance cap visitors F fill j (L z) Set.univ
  have hSide (j : R) := s.canonicalFibreSurvivorEquiv_side D t hFree hFrozen hSelected a c j
  have hProd : (∏ j ∈ (Finset.univ : Finset R).filter (fun j ↦ j.val.2 = d), g j) =
      ∏ j ∈ (Finset.univ : Finset R).filter (fun j ↦ j.val.2 = d), commonSideFactor z j (assigned j) ξ := by
    rw [Finset.prod_filter]
    erw [← (eR).prod_comp (fun j : RemainingArm ((t').frozen) ↦ if j.val.2 = d then g j else 1)]
    simp only [hSide, ← Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro j _
    have hm := congrArg (fun μ : Measure (s').FreezeArm ↦ μ Set.univ)
      (s.map_openRootCommonTestedArm_eq D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill z j ξ ξ)
    rw [Measure.map_apply (tag).measurable MeasurableSet.univ, Set.preimage_univ] at hm
    exact congrArg₂ (· * ·) (canonicalFibreOneArmHeat_eq s D t hFree hFrozen hSelected a c z j ξ ξ) hm.symm
  change (if (s').openRootEndpointClearance (t') clearance (L z) ξ then _ else 0) = _
  by_cases h : s.openRootEndpointClearance t clearance z ξ
  · rw [ite_eq_left h, ite_eq_left (hClear.mpr h)]
    exact hProd
  · rw [ite_eq_right h, ite_eq_right (fun ht ↦ h (hClear.mp ht))]

omit [Fintype s.Exterior] in
private theorem freezeArmIndex_eq_incoming (j : R) (h : j.val.2 = 0) : s.freezeArmIndex j.val = (j.val.1, true) := by
  rcases j with ⟨⟨i, d⟩, hi⟩
  change d = 0 at h
  subst d
  rfl

omit [Fintype s.Exterior] in
private theorem freezeArmIndex_eq_outgoing (j : R) (h : j.val.2 = 1) : s.freezeArmIndex j.val = (j.val.1, false) := by
  rcases j with ⟨⟨i, d⟩, hi⟩
  change d = 1 at h
  subst d
  rfl

/-- The actual incoming side product is independent of the outgoing
assignment, with all tested path interactions included. -/
theorem canonicalFibreSurvivingSideWeight_incoming_congr (a' : CanonicalAssignmentFibre D s.first) (z : Z) (ξ : Torus b.side) :
    s.canonicalFibreSurvivingSideWeight D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill z 0 ξ =
      s.canonicalFibreSurvivingSideWeight D t hFree hFrozen hSelected a' c v r reg clearance cap visitors fill z 0 ξ := by
  rw [s.canonicalFibreSurvivingSideWeight_eq_commonProduct D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill,
    s.canonicalFibreSurvivingSideWeight_eq_commonProduct D t hFree hFrozen hSelected a' c v r reg clearance cap visitors fill]
  split
  · apply Finset.prod_congr rfl
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    have hMark : (assigned j) = (s.canonicalFibreMarkEquiv D a' c hFree).symm
        (s.canonicalFibreSurvivorEquiv D t hFree hFrozen hSelected a' c j).val.1 := by
      apply Subtype.ext
      change ((eI).symm (eR j).val.1).val = _
      rw [s.canonicalFibreSurvivorEquiv_attachedMark D t hFree hFrozen hSelected a c j,
        s.canonicalFibreSurvivorEquiv_attachedMark D t hFree hFrozen hSelected a' c j,
        s.freezeArmIndex_eq_incoming t j h, s.canonicalFibreAttachedMark_incoming, s.canonicalFibreAttachedMark_incoming]
    exact congrArg (fun i ↦ commonSideFactor z j i ξ) hMark
  · rfl

/-- The actual outgoing side product is independent of the incoming
assignment, with all tested path interactions included. -/
theorem canonicalFibreSurvivingSideWeight_outgoing_congr (c' : CanonicalAssignmentFibre D s.second) (z : Z) (ξ : Torus b.side) :
    s.canonicalFibreSurvivingSideWeight D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill z 1 ξ =
      s.canonicalFibreSurvivingSideWeight D t hFree hFrozen hSelected a c' v r reg clearance cap visitors fill z 1 ξ := by
  rw [s.canonicalFibreSurvivingSideWeight_eq_commonProduct D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill,
    s.canonicalFibreSurvivingSideWeight_eq_commonProduct D t hFree hFrozen hSelected a c' v r reg clearance cap visitors fill]
  split
  · apply Finset.prod_congr rfl
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    have hMark : (assigned j) = (s.canonicalFibreMarkEquiv D a c' hFree).symm
        (s.canonicalFibreSurvivorEquiv D t hFree hFrozen hSelected a c' j).val.1 := by
      apply Subtype.ext
      change ((eI).symm (eR j).val.1).val = _
      rw [s.canonicalFibreSurvivorEquiv_attachedMark D t hFree hFrozen hSelected a c j,
        s.canonicalFibreSurvivorEquiv_attachedMark D t hFree hFrozen hSelected a c' j,
        s.freezeArmIndex_eq_outgoing t j h, s.canonicalFibreAttachedMark_outgoing, s.canonicalFibreAttachedMark_outgoing]
    exact congrArg (fun i ↦ commonSideFactor z j i ξ) hMark
  · rfl

end
end BoseEinstein.OpenArmWholePeriodStitch
