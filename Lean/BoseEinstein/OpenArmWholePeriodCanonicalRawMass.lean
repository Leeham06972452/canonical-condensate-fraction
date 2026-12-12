import BoseEinstein.OpenArmWholePeriodCanonicalAdmissibility

/-! The full finite index of marked and selected whole-period open branches. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical BigOperators

noncomputable section

namespace OpenArmWholePeriodStitch

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

abbrev UnfrozenRootSets (root : s.Active) := {F : Finset s.Active // root ∉ F}

abbrev UnselectedRootLabels (root : s.Active) (F : s.UnfrozenRootSets root) :=
  {sel : RemainingArm F.val → Bool // ∀ d : Fin 2, sel ⟨(root, d), F.property⟩ = false}

/-- The free-root indices are precisely the terminal outcomes and selected
subsets for which both arms at the original root survive unrecorded. -/
def freeRootTagEquiv : s.FreeRootTag ≃ Σ root : s.Active, Σ F : s.UnfrozenRootSets root, s.UnselectedRootLabels root F where
  toFun t := ⟨t.root, ⟨t.frozen, t.root_unfrozen⟩, ⟨t.selection, t.root_unselected⟩⟩
  invFun t := ⟨t.2.1.val, t.2.2.val, t.1, t.2.1.property, t.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeFreeRootTag : Fintype s.FreeRootTag := Fintype.ofEquiv _ s.freeRootTagEquiv.symm

/-- A filler chosen from the fixed active set, independent of the
particular active root used to certify the set is nonempty. -/
def canonicalFreezeFill (root : s.Active) : s.FreezeArm :=
  ⟨(Classical.choice (show Nonempty s.Active from ⟨root⟩), false), 0, 0, 0⟩

theorem canonicalFreezeFill_congr (root root' : s.Active) : s.canonicalFreezeFill root = s.canonicalFreezeFill root' := rfl

variable [Fintype s.Exterior]

private theorem openRootPhysicalTerminal_eq_context (root : s.Active) (x y : Torus b.side) (r reg clearance : ℝ)
    (cap visitors : ℕ) (fill : s.FreezeArm) (p : s.OpenRootFreezeSample root) :
    s.openRootPhysicalTerminal root x y r reg clearance cap visitors fill p =
      ((s.openRootPhysicalFreezeGeometry root x r reg clearance cap visitors fill).context p.1
        (fun i d ↦ (p.2 (i,d), s.openRootPhysicalFreezeEnds root x y p.1 i d))).rules.final Finset.univ
          (fun i d ↦ (p.2 (i,d), s.openRootPhysicalFreezeEnds root x y p.1 i d)) :=
  (s.openRootPhysicalFreezeGeometry root x r reg clearance cap visitors fill).final_eq_context p.1 Finset.univ _

variable [Fintype s.Exposed]

/-- A dummy arm used at an unread coordinate has no effect on the actual
open terminal branch law. -/
theorem openRootFreezeBranchLaw_fill_eq (root : s.Active) (v : Interaction) (x y : Torus b.side) (r reg clearance : ℝ)
    (cap visitors : ℕ) (F : Finset s.Active) (fill fill' : s.FreezeArm) :
    s.openRootFreezeBranchLaw root v x y r reg clearance cap visitors F fill =
      s.openRootFreezeBranchLaw root v x y r reg clearance cap visitors F fill' := by
  have h : s.openRootPhysicalTerminal root x y r reg clearance cap visitors fill =
      s.openRootPhysicalTerminal root x y r reg clearance cap visitors fill' := by
    funext p
    rw [s.openRootPhysicalTerminal_eq_context, s.openRootPhysicalTerminal_eq_context]
    rfl
  rw [← s.map_restrict_openRootFreezeBranchLaw, ← s.map_restrict_openRootFreezeBranchLaw, h]

end OpenArmWholePeriodStitch

variable (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)

local notation "S" => wholePeriodCanonicalStitch b T k
local notation "P" => Equiv.Perm (Fin b.particles)
local notation "Marks" => Fin b.particles → Bool

/-- A raw branch keeps both original permutations, the mark sample, the
free distinguished root, the terminal freezing outcome, and the selection. -/
abbrev WholePeriodCanonicalRawBranch := Σ a : P, Σ c : P, Σ m : Marks, (S a c m).FreeRootTag

namespace WholePeriodCanonicalRawBranch

variable {b T k} (p : WholePeriodCanonicalRawBranch b T k)

def stitch : OpenArmWholePeriodStitch b k := wholePeriodCanonicalStitch b T k p.1 p.2.1 p.2.2.1
def tag : p.stitch.FreeRootTag := p.2.2.2

end WholePeriodCanonicalRawBranch

variable (r reg clearance : ℝ) (cap visitors : ℕ)

local notation "Raw" => WholePeriodCanonicalRawBranch b T k
local notation "markW" => wholePeriodCanonicalMarkWeight b
local notation "norm" => wholePeriodCanonicalNormalization b v T

def wholePeriodCanonicalRawPositiveMass (α q : ℝ) (x y : Torus b.side) (p : Raw) : ℝ≥0∞ :=
  markW α p.2.2.1 * ∫⁻ z, p.stitch.openRootPositiveBranchWeight p.tag v x y r reg clearance cap visitors
    (p.stitch.canonicalFreezeFill p.tag.root) q p.tag.selection z ∂p.stitch.rootRemovedFreezeRecordMeasure p.tag.frozen p.tag.root

local notation "rawMass" => wholePeriodCanonicalRawPositiveMass b v T k r reg clearance cap visitors

/-- The positive selected law has the open marginal on every actual
surviving branch, with the common physical fill convention. -/
def WholePeriodCanonicalPositiveMarginals (q : ℝ) (x y : Torus b.side) : Prop :=
  ∀ (a c : P) (m : Marks) (root : (S a c m).Active) (F : Finset (S a c m).Active) (hRoot : root ∉ F),
    let s := S a c m
    let t := s.emptySelectionRootTag root F hRoot
    let fill := s.canonicalFreezeFill root
    (s.openRootPositiveBranchLaw t v x y r reg clearance cap visitors fill q).map Prod.snd =
      (s.openRootFreezeBranchLaw root v x y r reg clearance cap visitors F fill).map Prod.fst

set_option maxHeartbeats 1500000 in
/-- Restricting the positive expansion to raw free-root indices and
summing them can only decrease the actual crossed canonical branch mass. -/
theorem sum_wholePeriodCanonicalRawPositiveMass_le (α q : ℝ) (x y : Torus b.side)
    (hMap : WholePeriodCanonicalPositiveMarginals b v T k r reg clearance cap visitors q x y) :
    (∑ p : Raw, rawMass α q x y p) ≤ wholePeriodCanonicalSurvivingMass b v T k r reg clearance cap visitors α x y := by
  simp only [WholePeriodCanonicalRawBranch, Fintype.sum_sigma, wholePeriodCanonicalSurvivingMass]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro c _
  apply Finset.sum_le_sum
  intro m _
  let s := S a c m
  let weight (t : s.FreeRootTag) := ∫⁻ z, s.openRootPositiveBranchWeight t v x y r reg clearance cap visitors
    (s.canonicalFreezeFill t.root) q t.selection z ∂s.rootRemovedFreezeRecordMeasure t.frozen t.root
  change (∑ t : s.FreeRootTag, markW α m * weight t) ≤ _
  rw [← Finset.mul_sum]
  apply mul_le_mul' le_rfl
  rw [← s.freeRootTagEquiv.symm.sum_comp weight]
  simp only [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro root _
  let branch (F : Finset s.Active) := s.openRootFreezeBranchLaw root v x y r reg clearance cap visitors F
    (wholePeriodFreezeFill b k s root) univ
  change _ ≤ ∑ F with root ∉ F, branch F
  rw [← Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := fun F : Finset s.Active ↦ root ∉ F) branch,
    Finset.subtype_univ]
  apply Finset.sum_le_sum
  intro F _
  let t := s.emptySelectionRootTag root F.val F.property
  let fill := s.canonicalFreezeFill root
  let mass (sel : RemainingArm F.val → Bool) := ∫⁻ z,
    s.openRootPositiveBranchWeight t v x y r reg clearance cap visitors fill q sel z ∂s.rootRemovedFreezeRecordMeasure F.val root
  calc
    _ = ∑ sel : s.UnselectedRootLabels root F, mass sel.val := rfl
    _ ≤ ∑ sel : RemainingArm F.val → Bool, mass sel := Finset.sum_le_sum_of_injOn Subtype.val
      Subtype.val_injective.injOn (Finset.subset_univ _) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ bot_le)
    _ = s.openRootFreezeBranchLaw root v x y r reg clearance cap visitors F.val fill univ :=
      s.sum_lintegral_openRootPositiveBranchWeight_eq_mass_of_marginal root F.val F.property
        v r reg clearance cap visitors fill q x y (hMap a c m root F.val F.property)
    _ = branch F.val := congrArg (fun μ : Measure (s.OpenRootFreezeBranch root F.val) ↦ μ univ)
      (s.openRootFreezeBranchLaw_fill_eq root v x y r reg clearance cap visitors F.val fill (wholePeriodFreezeFill b k s root))

end
end BoseEinstein
