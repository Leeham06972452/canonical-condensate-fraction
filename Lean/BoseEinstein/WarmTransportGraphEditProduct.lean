import BoseEinstein.WarmTransportGraphEditLocality

/-! The actual edited diagonal has a product of one-position weights. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal BigOperators

open private openRootFreezeRecordInteraction from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable (G : Finset s.Active) (x : G → Torus b.side)

local notation "F" => t.frozen
local notation "Z" => s.OpenRootFreezeRecord t.root F
local notation "edit" => s.warmTransportEditRemainder t G x

/-- The free heat of an edited arm depends on its mark's position alone. -/
def warmTransportEditedOneArmHeat (ξ : Torus b.side) (z : Z) (j : s.Active × Fin 2) : ℝ≥0∞ :=
  if hj : j.1 ∈ G then
    s.openRootOneArmHeat t ξ ξ (s.warmTransportEditRemainder t G (fun _ ↦ x ⟨j.1, hj⟩) z) j
  else s.openRootOneArmHeat t ξ ξ z j

theorem openRootOneArmHeat_eq_warmTransportEditedOneArmHeat (hRoot : t.root ∉ G)
    (ξ : Torus b.side) (z : Z) (j : s.Active × Fin 2) :
    s.openRootOneArmHeat t ξ ξ (edit z) j = s.warmTransportEditedOneArmHeat t G x ξ z j := by
  unfold warmTransportEditedOneArmHeat
  split
  · next hj =>
    apply s.openRootOneArmHeat_warmTransportEditRemainder_congr t G hRoot x _ ξ ξ z j
    intro _
    rfl
  · exact s.openRootOneArmHeat_warmTransportEditRemainder_of_notMem t G hRoot x ξ ξ z j ‹_›

variable [Fintype s.Exterior] (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "tested" => fun ξ ↦ s.openRootTestedArmKernel t.root v ξ ξ r reg clearance cap visitors F fill

/-- The tested mass of an edited arm also depends on just its own mark's
new position. The original record supplies all fixed data. -/
def warmTransportEditedTestedMass (ξ : Torus b.side) (z : Z) (j : RemainingArm F) : ℝ≥0∞ :=
  if hj : j.val.1 ∈ G then
    tested ξ j (s.warmTransportEditRemainder t G (fun _ ↦ x ⟨j.val.1, hj⟩) z) univ
  else tested ξ j z univ

theorem openRootTestedArmMass_eq_warmTransportEditedTestedMass (hRoot : t.root ∉ G) (hFrozen : Disjoint G F)
    (ξ : Torus b.side) (z : Z) (j : RemainingArm F) :
    tested ξ j (edit z) univ = s.warmTransportEditedTestedMass t G x v r reg clearance cap visitors fill ξ z j := by
  unfold warmTransportEditedTestedMass
  split
  · next hj =>
    apply congrArg (fun μ : Measure s.FreezeArm ↦ μ univ)
    apply s.openRootTestedArmKernel_warmTransportEditRemainder_congr t v r reg clearance cap visitors fill
      G hRoot hFrozen x _ ξ ξ z j
    intro _
    rfl
  · exact congrArg (fun μ : Measure s.FreezeArm ↦ μ univ)
      (s.openRootTestedArmKernel_warmSeamEditRecord t G x hRoot ξ ξ r reg clearance cap visitors fill v hFrozen z j ‹_›)

set_option maxHeartbeats 1200000 in
/-- The edited physical branch keeps its frozen history, frozen interaction
and selection coefficient. Its phase-zero exclusions multiply the one-position
arm weights, with every frozen or unedited arm evaluated at the original record. -/
theorem openRootPositiveBranchWeight_eq_warmTransportEditedProduct (hRoot : t.root ∉ G)
    (hFrozen : Disjoint G F) (hSelected : ∀ j : RemainingArm F, t.selection j = true → j.val.1 ∉ G)
    (ξ : Torus b.side) (z : Z) (q : ℝ) :
    let H := s.openRootFrozenHistoryValid t r reg clearance cap visitors fill z
    let A := s.openRootBathSeparated t clearance (edit z) ∧ s.openRootEndpointClearance t clearance (edit z) ξ
    let C := openRootFreezeRecordInteraction s t.root ξ v F fill z *
      ENNReal.ofReal (s.openRootSelectionWeight t.root v ξ ξ r reg clearance cap visitors F fill z q t.selection)
    let heat := ∏ j : s.Active × Fin 2, s.warmTransportEditedOneArmHeat t G x ξ z j
    let mass := ∏ j : RemainingArm F, s.warmTransportEditedTestedMass t G x v r reg clearance cap visitors fill ξ z j
    s.openRootPositiveBranchWeight t v ξ ξ r reg clearance cap visitors fill q t.selection (edit z) =
      if H ∧ A then C * (heat * mass) else 0 := by
  intro H A C heat mass
  let geom := s.openRootPhysicalFreezeGeometry t.root ξ r reg clearance cap visitors fill
  let S := geom.validRecords Finset.univ F (s.openRootPhysicalFreezeEnds t.root ξ ξ) fill
  have hValid : edit z ∈ S ↔ H ∧ A := by
    rw [s.openRootValidRecords_iff t ξ ξ r reg clearance cap visitors fill (edit z),
      s.openRootFrozenHistoryValid_warmTransportEditRemainder t G x hRoot r reg clearance cap visitors fill hFrozen z]
    change (_ ∧ _) ∧ _ ∧ _ ↔ _ ∧ _ ∧ _
    tauto
  have hHeat : s.openRootStitchedHeat t.root ξ ξ (edit z).1.1 = heat := by
    unfold openRootStitchedHeat
    rw [← (s.freezeArmIndex.prod_comp (fun a ↦ bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val
      (fun _ ↦ 1) (s.openRootArmPins t.root ξ ξ (edit z).1.1 a)))]
    exact Finset.prod_congr rfl fun j _ ↦ s.openRootOneArmHeat_eq_warmTransportEditedOneArmHeat t G x hRoot ξ z j
  have hMass : (∏ j : RemainingArm F, tested ξ j (edit z) univ) = mass :=
    Finset.prod_congr rfl fun j _ ↦ s.openRootTestedArmMass_eq_warmTransportEditedTestedMass
      t G x v r reg clearance cap visitors fill hRoot hFrozen ξ z j
  unfold openRootPositiveBranchWeight openRootPositiveFrozenBase
  change S.indicator _ (edit z) * _ * _ = _
  by_cases hp : edit z ∈ S
  · rw [indicator_of_mem hp, ite_eq_left (hValid.mp hp), openRootFreezeRecordDensity, hHeat, hMass,
      s.openRootFreezeRecordInteraction_warmSeamEditRecord t G x ξ fill v z,
      s.openRootSelectionWeight_warmSeamEditRecord t G x hRoot ξ ξ r reg clearance cap visitors fill
        v hFrozen hSelected z q]
    dsimp only [C]
    ac_rfl
  · rw [indicator_of_notMem hp, zero_mul, zero_mul, ite_eq_right (fun h ↦ hp (hValid.mpr h))]

end
end BoseEinstein.OpenArmWholePeriodStitch
