import BoseEinstein.OpenArmWholePeriodCanonicalSelectedCoefficient
import BoseEinstein.OpenArmWholePeriodCanonicalFibreAffinity

/-! The actual crossed whole-period masses satisfy the recorded affinity inequality. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical BigOperators

open private openRootFreezeRecordInteraction from BoseEinstein.OpenArmWholePeriodOpenRootFreezeLaw
open private rpow_half_mul_le_arithmeticMean from BoseEinstein.OpenArmSplitSubperiodAssignmentMass

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "F" => t.frozen
local notation "ν" => s.rootRemovedFreezeRecordMeasure F t.root
local notation "First" => CanonicalAssignmentFibre D s.first
local notation "Second" => CanonicalAssignmentFibre D s.second
local notation "s'" => fun a c ↦ s.canonicalFibreStitch D a c hFree
local notation "t'" => fun a c ↦ s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
local notation "L" => fun a c ↦ s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root F

private theorem openRootOneArmHeat_selfAtZero (z : Z) (j : s.Active × Fin 2) :
    s.openRootOneArmHeat t 0 0 z j =
      bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1)
        (s.freezePins (s.freezeArmIndex j) ((s.splitRootExposed t.root).symm (0, z.1.1))) := by
  unfold openRootOneArmHeat openRootArmPins freezePins
  rw [ite_self]
  split
  · rfl
  · exact bridgeEndpointKernel_comp_reverse _ _ _ measurable_const

private theorem canonicalFibreFrozenArmHeat_eq (a : First) (c : Second) (z : Z) (j : FrozenArm F) :
    (s' a c).openRootOneArmHeat (t' a c) 0 0 (L a c z) j.val = s.openRootOneArmHeat t 0 0 z j.val := by
  erw [openRootOneArmHeat_selfAtZero (s' a c) (t' a c) (L a c z) j.val,
    openRootOneArmHeat_selfAtZero s t z j.val]
  let eI := s.canonicalFibreMarkEquiv D a c hFree
  let V₀ := MeasurableEquiv.piCongrLeft (fun _ : (s' a c).RootRemovedExposed (eI t.root) ↦ Torus b.side)
    (s.canonicalFibreRootRemovedExposedEquiv D a c hFree t.root)
  let p := s.freezeArmIndex j.val
  change bridgeEndpointKernel ⟨1, b.side⟩ s.armDuration.val (fun _ ↦ 1)
    ((s' a c).freezePins p (((s' a c).splitRootExposed (eI t.root)).symm (0, V₀ z.1.1))) = _
  rw [← s.canonicalFibreExposed_insertRoot D a c hFree t.root 0 z.1.1,
    s.canonicalFibreFreezePins_eq_recorded D a c hFree p (hFrozen j.val.1 j.property)]

variable [Fintype s.Exposed] [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "C" => s.openRootRecordedPositiveCoefficient t v r reg clearance cap visitors fill
local notation "coeff" => fun a c ↦ s.canonicalFibreRecordedPositiveCoefficient D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill
local notation "side" => fun a c ↦ s.canonicalFibreSurvivingSideWeight D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill
local notation "grouped" => s.canonicalFibreGroupedPositiveWeight D t hFree hFrozen hSelected v r reg clearance cap visitors fill

set_option maxHeartbeats 1400000 in
/-- The exact recorded coefficient is independent of both unrecorded
assignments almost everywhere under the actual root-removed prior. -/
theorem ae_canonicalFibreRecordedPositiveCoefficient_eq (a : First) (c : Second) (q : ℝ) :
    ∀ᵐ z ∂ν, coeff a c q z = C q z := by
  filter_upwards [s.ae_canonicalFibreOpenRootFrozenHistoryValid_iff D t hFree hFrozen hSelected a c r reg clearance cap visitors fill] with z hHistory
  have hGuard := and_congr hHistory (s.canonicalFibreOpenRootBathSeparated_iff D t hFree hFrozen hSelected a c clearance z)
  have hHeat : (∏ j : FrozenArm F, (s' a c).openRootOneArmHeat (t' a c) 0 0 (L a c z) j.val) =
      ∏ j : FrozenArm F, s.openRootOneArmHeat t 0 0 z j.val :=
    Finset.prod_congr rfl fun j _ ↦ s.canonicalFibreFrozenArmHeat_eq D t hFree hFrozen hSelected a c z j
  have hInteraction := s.canonicalFibreOpenRootFreezeRecordInteraction_eq D t hFree hFrozen hSelected a c v fill 0 0 z
  have hSelection := s.canonicalFibreOpenRootSelectionWeight_eq D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill z q
  unfold canonicalFibreRecordedPositiveCoefficient openRootRecordedPositiveCoefficient
  by_cases hValid : s.openRootFrozenHistoryValid t r reg clearance cap visitors fill z ∧ s.openRootBathSeparated t clearance z
  · erw [ite_eq_left (hGuard.mpr hValid), ite_eq_left hValid, hHeat, hInteraction, hSelection]
  · erw [ite_eq_right (fun h ↦ hValid (hGuard.mp h)), ite_eq_right hValid]

private def firstAssignment : First := ⟨s.first, fun _ _ ↦ rfl⟩
private def secondAssignment : Second := ⟨s.second, fun _ _ ↦ rfl⟩

set_option maxHeartbeats 1400000 in
/-- The actual physical assignment sum factors into the two free side
sums on a common set of full prior measure. -/
theorem ae_canonicalFibreGroupedPositiveWeight_eq_mul (q : ℝ) :
    ∀ᵐ z ∂ν, ∀ x y : Torus b.side,
      grouped q x y z = C q z * ((∑ c : Second, side (s.firstAssignment D) c z 0 y) *
        ∑ a : First, side a (s.secondAssignment D) z 1 x) := by
  have hCoeffs : ∀ᵐ z ∂ν, ∀ a : First, ∀ c : Second, coeff a c q z = C q z := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro c
    exact s.ae_canonicalFibreRecordedPositiveCoefficient_eq D t hFree hFrozen hSelected v r reg clearance cap visitors fill a c q
  filter_upwards [hCoeffs] with z hz x y
  exact s.sum_canonicalFibreOpenPositiveWeight_eq_mul_of_transport D t hFree hFrozen hSelected
    v r reg clearance cap visitors fill q x y z (C q z)
      (fun c ξ ↦ side (s.firstAssignment D) c z 0 ξ) (fun a ξ ↦ side a (s.secondAssignment D) z 1 ξ) hz
      (fun a c ↦ s.canonicalFibreSurvivingSideWeight_incoming_congr D t hFree hFrozen hSelected a c
        v r reg clearance cap visitors fill (s.firstAssignment D) z y)
      (fun a c ↦ s.canonicalFibreSurvivingSideWeight_outgoing_congr D t hFree hFrozen hSelected a c
        v r reg clearance cap visitors fill (s.secondAssignment D) z x)

/-- The grouped affinity of the warm whole-period diagonal weights is
bounded by the mean of the two actual crossed positive masses. -/
theorem lintegral_canonicalFibreGroupedPositiveWeight_affinity_le (q : ℝ) (x y : Torus b.side) :
    (∫⁻ z, (grouped q x x z * grouped q y y z) ^ (1 / 2 : ℝ) ∂ν) ≤
      (2 : ℝ≥0∞)⁻¹ * ((∫⁻ z, grouped q x y z ∂ν) + ∫⁻ z, grouped q y x z ∂ν) := by
  have hXY := s.measurable_canonicalFibreGroupedPositiveWeight D t hFree hFrozen hSelected v r reg clearance cap visitors fill q x y
  have hYX := s.measurable_canonicalFibreGroupedPositiveWeight D t hFree hFrozen hSelected v r reg clearance cap visitors fill q y x
  calc
    _ ≤ ∫⁻ z, (2 : ℝ≥0∞)⁻¹ * (grouped q x y z + grouped q y x z) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [s.ae_canonicalFibreGroupedPositiveWeight_eq_mul D t hFree hFrozen hSelected
        v r reg clearance cap visitors fill q] with z hz
      have hPoint : grouped q x x z * grouped q y y z = grouped q x y z * grouped q y x z := by
        simp only [hz]
        ac_rfl
      change (grouped q x x z * grouped q y y z) ^ (1 / 2 : ℝ) ≤ _
      rw [hPoint]
      exact rpow_half_mul_le_arithmeticMean _ _
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ z, grouped q x y z + grouped q y x z ∂ν := lintegral_const_mul _ (hXY.add hYX)
    _ = _ := congrArg ((2 : ℝ≥0∞)⁻¹ * ·) (lintegral_add_left hXY _)

/-- Sum the actual selected branch masses in their original physical
priors over the two independent assignment fibres. -/
def canonicalFibreActualPositiveMass (q : ℝ) (x y : Torus b.side) : ℝ≥0∞ :=
  ∑ a : First, ∑ c : Second,
    ∫⁻ z, (s' a c).openRootPositiveBranchWeight (t' a c) v x y r reg clearance cap visitors fill q (t' a c).selection z
      ∂(s' a c).rootRemovedFreezeRecordMeasure (t' a c).frozen (t' a c).root

/-- Exact physical-fibre Hellinger comparison with the original crossed
selected branch masses on the right-hand side. -/
theorem lintegral_canonicalFibreGroupedPositiveWeight_affinity_le_actual (q : ℝ) (x y : Torus b.side) :
    let mass := s.canonicalFibreActualPositiveMass D t hFree hFrozen hSelected v r reg clearance cap visitors fill q
    (∫⁻ z, (grouped q x x z * grouped q y y z) ^ (1 / 2 : ℝ) ∂ν) ≤
      (2 : ℝ≥0∞)⁻¹ * (mass x y + mass y x) := by
  have h := s.lintegral_canonicalFibreGroupedPositiveWeight_affinity_le D t hFree hFrozen hSelected
    v r reg clearance cap visitors fill q x y
  have hMass (u w : Torus b.side) : (∫⁻ z, grouped q u w z ∂ν) =
      s.canonicalFibreActualPositiveMass D t hFree hFrozen hSelected v r reg clearance cap visitors fill q u w :=
    s.lintegral_canonicalFibreGroupedPositiveWeight_eq_actual D t hFree hFrozen hSelected
      v r reg clearance cap visitors fill q u w
  rw [hMass x y, hMass y x] at h
  exact h

end
end BoseEinstein.OpenArmWholePeriodStitch
