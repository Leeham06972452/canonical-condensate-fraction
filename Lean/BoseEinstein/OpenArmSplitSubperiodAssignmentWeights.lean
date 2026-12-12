import BoseEinstein.OpenArmSplitSubperiodPositiveBranch
import BoseEinstein.OpenArmSplitSubperiodSideFactors
import BoseEinstein.OpenArmSplitSubperiodRecordedSelection
import BoseEinstein.OpenArmSubperiodRelinkFrozen
import BoseEinstein.OpenArmCanonicalFreeAssignments

/-! # Physical split branch factors under the free permutation sum -/

namespace BoseEinstein

open MeasureTheory OpenArmFreezeContext
open scoped ENNReal Classical

noncomputable section

variable (b : Box) (root : Fin b.particles) (v : Interaction) (l : ℝ) {r : ℝ} (hr : 0 < r)
variable (τ σ τ' σ' : Equiv.Perm (Fin b.particles))
variable (F : Finset (Fin b.particles)) (hRoot : root ∉ F)
variable (radius regularity clearance : ℝ) (anchorCap visitorCap : ℕ)
variable (baseline : OpenArmPhysicalFreezeRecord (Fin b.particles) (Fin b.particles × Fin 2) b.side)
variable (fill : SubperiodSplitArm b)

local notation "Z" => SubperiodSplitFrozenArray b root F
local notation "V" => RemainingArm F
local notation "X" => Torus b.side
local notation "arm" => fun a c ↦ subperiodSplitObservedArmFactor b root v hr a c F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "mask" => subperiodSplitRootMask b root clearance

include hRoot in
/-- The physical free heat and accepted mass use just the assignment on the
arm's half and its own endpoint. -/
theorem subperiodSplitObservedArmFactor_eq_of_ownSide (z : Z) (j : V) (x y x' y' : X)
    (hOwn : subperiodCanonicalAssignment τ σ j.val.2 = subperiodCanonicalAssignment τ' σ' j.val.2)
    (hEnd : subperiodSplitMarkPosition b root x y z.1 j.val.1 j.val.2 =
      subperiodSplitMarkPosition b root x' y' z.1 j.val.1 j.val.2) :
    (arm τ σ) x y z j = (arm τ' σ') x' y' z j := by
  simp only [subperiodSplitObservedArmFactor]
  rw [subperiodSplitTestedArmMeasure_eq_of_ownHalf root v r τ σ τ' σ' F x y radius regularity clearance
    anchorCap visitorCap baseline Finset.univ fill hr z j hOwn]
  rw [subperiodSplitTestedArmMeasure_eq b root v τ' σ' F hr x y radius regularity clearance anchorCap
    visitorCap baseline Finset.univ fill x' y' hRoot z j hEnd]
  simp only [subperiodSplitArmFreeHeat, hOwn, hEnd]

/-- Frozen free heat uses only the recorded anchors, even in the split
parametrization. -/
theorem subperiodSplitFrozenHeat_eq_of_recordedAnchors (z : SubperiodSplitRecord b root)
    (hFrozen : ∀ d i, i ∈ F →
      (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i) :
    subperiodSplitFrozenHeat b root l (r := r) τ σ F hRoot z =
      subperiodSplitFrozenHeat b root l (r := r) τ' σ' F hRoot z := by
  unfold subperiodSplitFrozenHeat
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [subperiodSplitArmFreeHeat, hFrozen _ _ j.property]

include hRoot in
/-- At fixed other mark positions, changing the two split root coordinates
changes only the physical root masks and the corresponding half's factors.
The opposite half's canonical assignment can be replaced independently. -/
theorem subperiodSplitObservedArmFactor_separateSides (z : Z) (x y : X) (j : V)
    (τ₀ σ₀ : Equiv.Perm (Fin b.particles)) :
    (arm τ σ) x y z j =
      if j.val.2 = 0 then (arm τ σ₀) x 0 z j else (arm τ₀ σ) 0 y z j := by
  have hSide : j.val.2 = 0 ∨ j.val.2 = 1 := by
    rcases j with ⟨⟨i, d⟩, hi⟩
    fin_cases d <;> simp
  have hEnd (a c a' c' : X)
      (h : subperiodHalfAt (a, c) j.val.2 = subperiodHalfAt (a', c') j.val.2) :
      subperiodSplitMarkPosition b root a c z.1 j.val.1 j.val.2 =
        subperiodSplitMarkPosition b root a' c' z.1 j.val.1 j.val.2 := by
    unfold subperiodSplitMarkPosition
    rw [h]
  rcases hSide with h | h
  · rw [ite_eq_left h]
    refine subperiodSplitObservedArmFactor_eq_of_ownSide b root v hr τ σ τ σ₀ F hRoot
      radius regularity clearance anchorCap visitorCap baseline fill z j x y x 0 ?_ (hEnd _ _ _ _ ?_)
    · rw [h]; rfl
    · rw [h]; rfl
  · rw [ite_eq_right (h.trans_ne (by decide : (1 : Fin 2) ≠ 0))]
    refine subperiodSplitObservedArmFactor_eq_of_ownSide b root v hr τ σ τ₀ σ F hRoot
      radius regularity clearance anchorCap visitorCap baseline fill z j x y 0 y ?_ (hEnd _ _ _ _ ?_)
    · rw [h]; rfl
    · rw [h]; rfl

local notation "selection" => fun a c ↦ subperiodSplitCutoffModel b root v hr a c F radius
  regularity clearance anchorCap visitorCap baseline fill
local notation "weight" => fun a c ↦ subperiodSplitPositiveBranchWeight b root v l hr a c F radius
  regularity clearance anchorCap visitorCap baseline fill

/-- The left factor of one canonical assignment. -/
def subperiodSplitPositiveLeftSide (z : Z) (t : X) : ℝ≥0∞ :=
  mask z.1 t * ∏ j : {j : V // j.val.2 = 0}, (arm τ σ) t 0 z j.val

/-- The right factor of one canonical assignment. -/
def subperiodSplitPositiveRightSide (z : Z) (t : X) : ℝ≥0∞ :=
  mask z.1 t * ∏ j : {j : V // j.val.2 ≠ 0}, (arm τ σ) 0 t z j.val

/-- The physical frozen factors and selected-arm coefficient remain in
the common record, evaluated at the recorded representatives. -/
def subperiodSplitRecordedCoefficient (q : ℝ) (s : V → Bool) (z : Z) : ℝ≥0∞ :=
  (if subperiodSplitCommonValid b root r radius regularity clearance anchorCap visitorCap baseline
        fill Finset.univ F z then
    subperiodSplitFrozenHeat b root l (r := r) τ σ F hRoot z.1 *
      subperiodSplitFrozenInteraction b root r fill τ σ v l z else 0) *
    ENNReal.ofReal (((selection τ σ) z).selectionWeight q s (subperiodSplitObservedEndpoints b root F 0 0 z))

local notation "leftFactor" => fun a c ↦ subperiodSplitPositiveLeftSide b root v hr a c F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "rightFactor" => fun a c ↦ subperiodSplitPositiveRightSide b root v hr a c F radius regularity
  clearance anchorCap visitorCap baseline fill
local notation "recordedCoeff" => fun a c ↦ subperiodSplitRecordedCoefficient b root v l hr a c F hRoot
  radius regularity clearance anchorCap visitorCap baseline fill

/-- With the recorded anchors fixed and the root free, an actual split
selection density factors into a common coefficient and two half-assignment densities. -/
theorem subperiodSplitPositiveBranchWeight_eq_recorded_mul_sides
    (D : Finset (Fin b.particles)) (hFD : F ⊆ D) (hRootD : root ∉ D)
    (hRecorded : ∀ d i, i ∈ D →
      (subperiodCanonicalAssignment τ σ d).symm i = (subperiodCanonicalAssignment τ' σ' d).symm i)
    (q : ℝ) (s : V → Bool) (hIn : ∀ j, s j = true → j.val.1 ∈ D) (z : Z) (x y : X) :
    (weight τ' σ') hRoot q s x y z =
      (recordedCoeff τ σ) q s z * (leftFactor τ' σ) z x * (rightFactor τ σ') z y := by
  classical
  have hFrozen (d : Fin 2) (i : Fin b.particles) (hi : i ∈ F) := hRecorded d i (hFD hi)
  let u := subperiodSplitObservedEndpoints b root F 0 0 z
  let u' := subperiodSplitObservedEndpoints b root F x y z
  have hSame (j : V) (hj : s j = true) :
      u (subperiodSplitEndpointIndex b root F j) = u' (subperiodSplitEndpointIndex b root F j) := by
    have hj' : j.val.1 ≠ root := fun he ↦ hRootD (he ▸ hIn j hj)
    simp only [u, u', subperiodSplitEndpointIndex, hj', dite_false, subperiodSplitObservedEndpoints]
  have hSelect : ((selection τ' σ') z).selectionWeight q s u' = ((selection τ σ) z).selectionWeight q s u :=
    subperiodSplitCutoffSelectionWeight_eq_of_recorded b root v hr F hRoot radius regularity clearance
      anchorCap visitorCap baseline fill τ σ τ' σ' D hFD z u u' q s hRecorded hIn hSame
  have hProd :
      (∏ j : V, (arm τ' σ') x y z j) =
        (∏ j : {j : V // j.val.2 = 0}, (arm τ' σ) x 0 z j.val) *
        ∏ j : {j : V // j.val.2 ≠ 0}, (arm τ σ') 0 y z j.val := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : V ↦ j.val.2 = 0)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j _
      rw [subperiodSplitObservedArmFactor_separateSides b root v hr τ' σ' F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill z x y j.val τ σ, ite_eq_left j.property]
    · apply Finset.prod_congr rfl
      intro j _
      rw [subperiodSplitObservedArmFactor_separateSides b root v hr τ' σ' F hRoot radius regularity clearance
        anchorCap visitorCap baseline fill z x y j.val τ σ, ite_eq_right j.property]
  have hHeat := subperiodSplitFrozenHeat_eq_of_recordedAnchors b root l (r := r) τ σ τ' σ' F hRoot z.1 hFrozen
  have hInt := subperiodSplitFrozenInteraction_relink τ σ τ' σ' F hFrozen v r root l fill z
  simp only [subperiodSplitPositiveBranchWeight, subperiodSplitPositiveBranchBase, subperiodSplitRecordedCoefficient,
    subperiodSplitPositiveLeftSide, subperiodSplitPositiveRightSide]
  rw [← hHeat, hInt, hSelect, hProd]
  ac_rfl

/-- The positive split density summed over both free assignment fibres. -/
def subperiodSplitPositiveFibreWeight (D : Finset (Fin b.particles)) (q : ℝ) (s : V → Bool)
    (x y : X) (z : Z) : ℝ≥0∞ :=
  ∑ a : CanonicalAssignmentFibre D τ, ∑ c : CanonicalAssignmentFibre D σ,
    (weight a.val c.val) hRoot q s x y z

local notation "fibre" => subperiodSplitPositiveFibreWeight b root v l hr τ σ F hRoot
  radius regularity clearance anchorCap visitorCap baseline fill

/-- The physical density summed over the free assignments is a product
of sums on the two respective halves. -/
theorem subperiodSplitPositiveFibreWeight_eq (D : Finset (Fin b.particles)) (hFD : F ⊆ D)
    (hRootD : root ∉ D) (q : ℝ) (s : V → Bool) (hIn : ∀ j, s j = true → j.val.1 ∈ D)
    (z : Z) (x y : X) :
    fibre D q s x y z =
      (recordedCoeff τ σ) q s z *
        (∑ a : CanonicalAssignmentFibre D τ, (leftFactor a.val σ) z x) *
        (∑ c : CanonicalAssignmentFibre D σ, (rightFactor τ c.val) z y) := by
  classical
  have hWeight (a : CanonicalAssignmentFibre D τ) (c : CanonicalAssignmentFibre D σ) :
      (weight a.val c.val) hRoot q s x y z =
        (recordedCoeff τ σ) q s z * (leftFactor a.val σ) z x * (rightFactor τ c.val) z y := by
    have hRecorded (d : Fin 2) (i : Fin b.particles) (hi : i ∈ D) :
        (subperiodCanonicalAssignment τ σ d).symm i =
          (subperiodCanonicalAssignment a.val c.val d).symm i := by
      fin_cases d
      · exact (a.property i hi).symm
      · exact (c.property i hi).symm
    exact subperiodSplitPositiveBranchWeight_eq_recorded_mul_sides b root v l hr τ σ a.val c.val F hRoot
      radius regularity clearance anchorCap visitorCap baseline fill D hFD hRootD hRecorded q s hIn z x y
  simp only [subperiodSplitPositiveFibreWeight, hWeight, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Diagonal products on a fixed recorded branch agree with the crossed
products after the original free permutations are summed. -/
theorem subperiodSplitPositiveFibreWeight_cross_eq (D : Finset (Fin b.particles)) (hFD : F ⊆ D)
    (hRootD : root ∉ D) (q : ℝ) (s : V → Bool) (hIn : ∀ j, s j = true → j.val.1 ∈ D)
    (z : Z) (x y : X) :
    fibre D q s x x z * fibre D q s y y z = fibre D q s x y z * fibre D q s y x z := by
  simp only [subperiodSplitPositiveFibreWeight_eq b root v l hr τ σ F hRoot radius regularity clearance
    anchorCap visitorCap baseline fill D hFD hRootD q s hIn z]
  ac_rfl

/-- The geometric-mean affinity of the actual diagonal branch densities
uses the same physical reference as the crossed branches. -/
theorem lintegral_subperiodSplitPositiveFibreWeight_affinity_eq
    (D : Finset (Fin b.particles)) (hFD : F ⊆ D) (hRootD : root ∉ D)
    (q : ℝ) (s : V → Bool) (hIn : ∀ j, s j = true → j.val.1 ∈ D) (x y : X) :
    (∫⁻ z, (fibre D q s x x z * fibre D q s y y z) ^ (1 / 2 : ℝ)
        ∂subperiodSplitFrozenReference b root l hr τ σ F 0 0) =
      ∫⁻ z, (fibre D q s x y z * fibre D q s y x z) ^ (1 / 2 : ℝ)
        ∂subperiodSplitFrozenReference b root l hr τ σ F 0 0 := by
  apply lintegral_congr
  intro z
  rw [subperiodSplitPositiveFibreWeight_cross_eq b root v l hr τ σ F hRoot radius regularity clearance
    anchorCap visitorCap baseline fill D hFD hRootD q s hIn z x y]

end
end BoseEinstein
