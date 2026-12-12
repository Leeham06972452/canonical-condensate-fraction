import BoseEinstein.OpenArmWholePeriodCanonicalRawFibre

/-! The canonical sum of the whole-period physical recorded affinities. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical BigOperators

noncomputable section

variable (b : Box) (T : Temperature) (k : ℕ)

local notation "Raw" => WholePeriodCanonicalRawBranch b T k

/-- The finite record tags occurring in the physical raw branch sum. -/
abbrev WholePeriodCanonicalRecordTag := Set.range (WholePeriodCanonicalRawBranch.key : Raw → _)

local notation "Tag" => WholePeriodCanonicalRecordTag b T k

def wholePeriodCanonicalRecordTag (p : Raw) : Tag := ⟨p.key, ⟨p, rfl⟩⟩

/-- A representative fixes coordinates for the common measured record. -/
def wholePeriodCanonicalRecordRepresentative (i : Tag) : Raw := i.property.choose

local notation "rep" => wholePeriodCanonicalRecordRepresentative b T k

theorem wholePeriodCanonicalRecordRepresentative_key (i : Tag) : (rep i).key = i.val := i.property.choose_spec

local notation "D" => fun (p : WholePeriodCanonicalRawBranch b T k) ↦
  OpenArmWholePeriodStitch.recordedNames (WholePeriodCanonicalRawBranch.stitch p) (WholePeriodCanonicalRawBranch.tag p)

/-- Every ungrouped branch occurs once in the canonical sum over recorded
tags and the two independently relinked assignments. -/
def wholePeriodCanonicalRecordAssignmentsEquiv :
    (Σ i : Tag, CanonicalAssignmentFibre (D (rep i)) (rep i).1 × CanonicalAssignmentFibre (D (rep i)) (rep i).2.1) ≃ Raw :=
  (Equiv.sigmaCongrRight fun i ↦ ((rep i).keyFibreEquiv).trans
    (Equiv.subtypeEquivRight fun p ↦ by
      rw [wholePeriodCanonicalRecordRepresentative_key b T k i]
      change (wholePeriodCanonicalRecordTag b T k p).val = i.val ↔ wholePeriodCanonicalRecordTag b T k p = i
      exact Subtype.ext_iff.symm)).trans (Equiv.sigmaFiberEquiv (wholePeriodCanonicalRecordTag b T k))

theorem wholePeriodCanonicalRecordAssignmentsEquiv_apply (i : Tag)
    (a : CanonicalAssignmentFibre (D (rep i)) (rep i).1) (c : CanonicalAssignmentFibre (D (rep i)) (rep i).2.1) :
    wholePeriodCanonicalRecordAssignmentsEquiv b T k ⟨i, a, c⟩ = (rep i).relink a c := rfl

variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "s" => fun p ↦ WholePeriodCanonicalRawBranch.stitch (b := b) (T := T) (k := k) p
local notation "t" => fun p ↦ WholePeriodCanonicalRawBranch.tag (b := b) (T := T) (k := k) p
local notation "ν" => fun p ↦ OpenArmWholePeriodStitch.rootRemovedFreezeRecordMeasure (s p)
  (OpenArmWholePeriodStitch.FreeRootTag.frozen (t p)) (OpenArmWholePeriodStitch.FreeRootTag.root (t p))
local notation "fill" => fun p ↦ OpenArmWholePeriodStitch.canonicalFreezeFill (s p) (OpenArmWholePeriodStitch.FreeRootTag.root (t p))
local notation "hFree" => fun p ↦ OpenArmWholePeriodStitch.active_of_not_mem_recordedNames (s p) (t p)
local notation "hFrozen" => fun p ↦ OpenArmWholePeriodStitch.mem_recordedNames_of_frozen (s p) (t p)
local notation "hSelected" => fun p ↦ OpenArmWholePeriodStitch.mem_recordedNames_of_selected (s p) (t p)
local notation "grouped" => fun p ↦ OpenArmWholePeriodStitch.canonicalFibreGroupedPositiveWeight (s p)
  (D p) (t p) (hFree p) (hFrozen p) (hSelected p) v r reg clearance cap visitors (fill p)
local notation "mass" => fun p ↦ OpenArmWholePeriodStitch.canonicalFibreActualPositiveMass (s p)
  (D p) (t p) (hFree p) (hFrozen p) (hSelected p) v r reg clearance cap visitors (fill p)
local notation "markW" => wholePeriodCanonicalMarkWeight b
local notation "rawMass" => wholePeriodCanonicalRawPositiveMass b v T k r reg clearance cap visitors
local notation "norm" => wholePeriodCanonicalNormalization b v T

private theorem positiveMass_stitch_congr {s₀ s₁ : OpenArmWholePeriodStitch b k} (h : s₀ = s₁)
    (t₀ : s₀.FreeRootTag) (q : ℝ) (x y : Torus b.side) :
    (∫⁻ z, s₀.openRootPositiveBranchWeight t₀ v x y r reg clearance cap visitors (s₀.canonicalFreezeFill t₀.root) q
      t₀.selection z ∂s₀.rootRemovedFreezeRecordMeasure t₀.frozen t₀.root) =
    let t₁ : s₁.FreeRootTag := h ▸ t₀
    ∫⁻ z, s₁.openRootPositiveBranchWeight t₁ v x y r reg clearance cap visitors (s₁.canonicalFreezeFill t₁.root) q
      t₁.selection z ∂s₁.rootRemovedFreezeRecordMeasure t₁.frozen t₁.root := by
  subst s₁
  rfl

set_option maxHeartbeats 1400000 in
private theorem mark_mul_canonicalFibreActualPositiveMass (p : Raw) (α q : ℝ) (x y : Torus b.side) :
    markW α p.2.2.1 * mass p q x y =
      ∑ a : CanonicalAssignmentFibre (D p) p.1, ∑ c : CanonicalAssignmentFibre (D p) p.2.1,
        rawMass α q x y (p.relink a c) := by
  unfold OpenArmWholePeriodStitch.canonicalFibreActualPositiveMass
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  let t₀ := (s p).canonicalFibreFreeRootTag (D p) (t p) (hFree p) (hFrozen p) (hSelected p) a c
  have hg := positiveMass_stitch_congr b k v r reg clearance cap visitors (p.rawFibre_stitch_eq a c) t₀ q x y
  exact congrArg (markW α p.2.2.1 * ·) hg

/-- Summing over the original independent branches gives exactly the
sum of crossed selected masses over recorded tags. -/
theorem sum_canonicalFibreActualPositiveMass_eq_raw (α q : ℝ) (x y : Torus b.side) :
    (∑ i : Tag, markW α (rep i).2.2.1 * mass (rep i) q x y) = ∑ p : Raw, rawMass α q x y p := by
  rw [← (wholePeriodCanonicalRecordAssignmentsEquiv b T k).sum_comp (rawMass α q x y)]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, wholePeriodCanonicalRecordAssignmentsEquiv_apply]
  simp_rw [mark_mul_canonicalFibreActualPositiveMass b T k v r reg clearance cap visitors]
  apply Finset.sum_congr (by ext i; simp)
  intro i _
  apply Finset.sum_congr (by ext a; simp)
  intro a _
  apply Finset.sum_congr (by ext c; simp)
  intro c _
  rfl

/-- Unnormalized physical diagonal affinity, including the exact mark
weight on each recorded tag. -/
def wholePeriodCanonicalRecordedAffinity (α q : ℝ) (x y : Torus b.side) : ℝ≥0∞ :=
  ∑ i : Tag, markW α (rep i).2.2.1 *
    ∫⁻ z, (grouped (rep i) q x x z * grouped (rep i) q y y z) ^ (1 / 2 : ℝ) ∂ν (rep i)

local notation "affinity" => wholePeriodCanonicalRecordedAffinity b T k v r reg clearance cap visitors
local notation "marginals" => WholePeriodCanonicalPositiveMarginals b v T k r reg clearance cap visitors

/-- Whole-period comparison before canonical partition normalization. -/
theorem wholePeriodCanonicalRecordedAffinity_le_survivingMass (α q : ℝ) (x y : Torus b.side)
    (hXY : marginals q x y) (hYX : marginals q y x) :
    affinity α q x y ≤ (2 : ℝ≥0∞)⁻¹ *
      (wholePeriodCanonicalSurvivingMass b v T k r reg clearance cap visitors α x y +
        wholePeriodCanonicalSurvivingMass b v T k r reg clearance cap visitors α y x) := by
  calc
    _ ≤ ∑ i : Tag, markW α (rep i).2.2.1 * ((2 : ℝ≥0∞)⁻¹ * (mass (rep i) q x y + mass (rep i) q y x)) := by
      apply Finset.sum_le_sum
      intro i _
      let p := rep i
      exact mul_le_mul' le_rfl ((s p).lintegral_canonicalFibreGroupedPositiveWeight_affinity_le_actual
        (D p) (t p) (hFree p) (hFrozen p) (hSelected p) v r reg clearance cap visitors (fill p) q x y)
    _ = (2 : ℝ≥0∞)⁻¹ * ((∑ i : Tag, markW α (rep i).2.2.1 * mass (rep i) q x y) +
          ∑ i : Tag, markW α (rep i).2.2.1 * mass (rep i) q y x) := by
      simp_rw [mul_left_comm (markW α _) ((2 : ℝ≥0∞)⁻¹), mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      rw [sum_canonicalFibreActualPositiveMass_eq_raw, sum_canonicalFibreActualPositiveMass_eq_raw]
      exact mul_le_mul' le_rfl (add_le_add
        (sum_wholePeriodCanonicalRawPositiveMass_le b v T k r reg clearance cap visitors α q x y hXY)
        (sum_wholePeriodCanonicalRawPositiveMass_le b v T k r reg clearance cap visitors α q y x hYX))

/-- The normalized physical diagonal affinity is dominated pointwise by
the actual symmetric canonical open-cycle kernel. -/
theorem wholePeriodCanonicalRecordedAffinity_mul_le_openCycleKernel {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (q : ℝ) (x y : Torus b.side) (hXY : marginals q x y) (hYX : marginals q y x) :
    norm * affinity α q x y ≤ canonicalOpenCycleKernel b v T x y := by
  let M := wholePeriodCanonicalSurvivingMass b v T k r reg clearance cap visitors α
  calc
    _ ≤ norm * ((2 : ℝ≥0∞)⁻¹ * (M x y + M y x)) :=
      mul_le_mul' le_rfl (wholePeriodCanonicalRecordedAffinity_le_survivingMass b T k v r reg clearance cap visitors α q x y hXY hYX)
    _ = (2 : ℝ≥0∞)⁻¹ * (norm * M x y + norm * M y x) := by rw [mul_left_comm, mul_add]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (canonicalOpenCycleKernel b v T x y + canonicalOpenCycleKernel b v T y x) :=
      mul_le_mul' le_rfl (add_le_add
        (wholePeriodCanonicalSurvivingMass_mul_le_openCycleKernel b v T k r reg clearance cap visitors hα hα₁ x y)
        (wholePeriodCanonicalSurvivingMass_mul_le_openCycleKernel b v T k r reg clearance cap visitors hα hα₁ y x))
    _ = _ := by
      rw [canonicalOpenCycleKernel_symm b v T y x, ← two_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]

end
end BoseEinstein
