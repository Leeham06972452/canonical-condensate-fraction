import BoseEinstein.OpenArmWholePeriodCanonicalPositiveFibre

/-! Physical grouped whole-period affinity after the side transports. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical BigOperators

open private rpow_half_mul_le_arithmeticMean from BoseEinstein.OpenArmSplitSubperiodAssignmentMass

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (D : Finset (Fin b.particles)) (t : s.FreeRootTag)
variable (hFree : ∀ j ∉ D, s.first.symm j ∈ s.active)
variable (hFrozen : ∀ i ∈ t.frozen, s.first i.val ∈ D)
variable (hSelected : ∀ j : RemainingArm t.frozen, t.selection j = true → s.first j.val.1.val ∈ D)
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "ν" => s.rootRemovedFreezeRecordMeasure t.frozen t.root
local notation "First" => CanonicalAssignmentFibre D s.first
local notation "Second" => CanonicalAssignmentFibre D s.second
local notation "weight" => fun a c ↦ s.canonicalFibreOpenPositiveWeight D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill
local notation "coeff" => fun a c ↦ s.canonicalFibreRecordedPositiveCoefficient D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill
local notation "side" => fun a c ↦ s.canonicalFibreSurvivingSideWeight D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill

/-- Keep the actual frozen/exterior record, and sum both independent
free assignment variables using their original unit counting weights. -/
def canonicalFibreGroupedPositiveWeight (q : ℝ) (x y : Torus b.side) (z : Z) : ℝ≥0∞ :=
  ∑ a : First, ∑ c : Second, weight a c q x y z

local notation "grouped" => s.canonicalFibreGroupedPositiveWeight D t hFree hFrozen hSelected v r reg clearance cap visitors fill

theorem measurable_canonicalFibreOpenPositiveWeight (a : First) (c : Second) (q : ℝ) (x y : Torus b.side) :
    Measurable (weight a c q x y) := by
  let s' := s.canonicalFibreStitch D a c hFree
  let t' := s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
  let E := s.canonicalFibreRootRemovedFreezeRecordEquiv D a c hFree t.root t.frozen
  exact (s'.measurable_openRootPositiveBranchWeight t' v x y r reg clearance cap visitors fill q t'.selection).comp E.measurable

theorem measurable_canonicalFibreGroupedPositiveWeight (q : ℝ) (x y : Torus b.side) : Measurable (grouped q x y) :=
  Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun c _ ↦
    s.measurable_canonicalFibreOpenPositiveWeight D t hFree hFrozen hSelected v r reg clearance cap visitors fill a c q x y

variable [Fintype s.Exposed] [Fintype s.Exterior]

/-- Summing densities over the common physical prior integrates to the
sum of the original selected masses in the actual crossed branches. -/
theorem lintegral_canonicalFibreGroupedPositiveWeight_eq_actual (q : ℝ) (x y : Torus b.side) :
    (∫⁻ z, grouped q x y z ∂ν) =
      ∑ a : First, ∑ c : Second,
        let s' := s.canonicalFibreStitch D a c hFree
        let t' := s.canonicalFibreFreeRootTag D t hFree hFrozen hSelected a c
        ∫⁻ z, s'.openRootPositiveBranchWeight t' v x y r reg clearance cap visitors fill q t'.selection z
          ∂s'.rootRemovedFreezeRecordMeasure t'.frozen t'.root := by
  have hMeas := fun a c ↦ s.measurable_canonicalFibreOpenPositiveWeight D t hFree hFrozen hSelected
    v r reg clearance cap visitors fill a c q x y
  unfold canonicalFibreGroupedPositiveWeight
  rw [lintegral_finsetSum _ (fun a _ ↦ Finset.measurable_sum _ fun c _ ↦ hMeas a c)]
  apply Finset.sum_congr rfl
  intro a _
  rw [lintegral_finsetSum _ (fun c _ ↦ hMeas a c)]
  exact Finset.sum_congr rfl fun c _ ↦ s.lintegral_canonicalFibreOpenPositiveWeight_eq_actual
    D t hFree hFrozen hSelected a c v r reg clearance cap visitors fill q x y

/-- The grouped recorded affinity follows from the three physical
transport equalities on the common frozen prior. -/
theorem lintegral_canonicalFibreGroupedPositiveWeight_affinity_le_of_transport (q : ℝ) (x y : Torus b.side)
    (C : Z → ℝ≥0∞) (incoming : Second → Torus b.side → Z → ℝ≥0∞) (outgoing : First → Torus b.side → Z → ℝ≥0∞)
    (hC : ∀ a c z, coeff a c q z = C z)
    (hI : ∀ a c z ξ, side a c z 0 ξ = incoming c ξ z)
    (hO : ∀ a c z ξ, side a c z 1 ξ = outgoing a ξ z) :
    (∫⁻ z, (grouped q x x z * grouped q y y z) ^ (1 / 2 : ℝ) ∂ν) ≤
      (2 : ℝ≥0∞)⁻¹ * ((∫⁻ z, grouped q x y z ∂ν) + ∫⁻ z, grouped q y x z ∂ν) := by
  have hSum (u w : Torus b.side) (z : Z) :
      grouped q u w z = C z * ((∑ c : Second, incoming c w z) * ∑ a : First, outgoing a u z) :=
    s.sum_canonicalFibreOpenPositiveWeight_eq_mul_of_transport D t hFree hFrozen hSelected
      v r reg clearance cap visitors fill q u w z (C z) (fun c ξ ↦ incoming c ξ z) (fun a ξ ↦ outgoing a ξ z)
      (fun a c ↦ hC a c z) (fun a c ↦ hI a c z w) (fun a c ↦ hO a c z u)
  have hPoint (z : Z) : grouped q x x z * grouped q y y z = grouped q x y z * grouped q y x z := by
    simp only [hSum]
    ac_rfl
  have hXY := s.measurable_canonicalFibreGroupedPositiveWeight D t hFree hFrozen hSelected v r reg clearance cap visitors fill q x y
  have hYX := s.measurable_canonicalFibreGroupedPositiveWeight D t hFree hFrozen hSelected v r reg clearance cap visitors fill q y x
  calc
    _ ≤ ∫⁻ z, (2 : ℝ≥0∞)⁻¹ * (grouped q x y z + grouped q y x z) ∂ν := by
      apply lintegral_mono
      intro z
      change (grouped q x x z * grouped q y y z) ^ (1 / 2 : ℝ) ≤ _
      rw [hPoint]
      exact rpow_half_mul_le_arithmeticMean _ _
    _ = (2 : ℝ≥0∞)⁻¹ * ∫⁻ z, grouped q x y z + grouped q y x z ∂ν := lintegral_const_mul _ (hXY.add hYX)
    _ = _ := congrArg ((2 : ℝ≥0∞)⁻¹ * ·) (lintegral_add_left hXY _)

end
end BoseEinstein.OpenArmWholePeriodStitch
