import BoseEinstein.OpenArmWholePeriodCanonicalGroupedAffinity
import BoseEinstein.CanonicalOpenCycleSymmetry

/-! Canonical normalization of the actual marked whole-period branches. -/

namespace BoseEinstein

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped ENNReal Classical BigOperators

noncomputable section

variable (b : Box) (v : Interaction) (T : Temperature) (k : ℕ)

abbrev wholePeriodCanonicalHalfTime : {t : ℝ // 0 < t} :=
  ⟨T.val⁻¹ / 2, div_pos (inv_pos.mpr T.property) (by norm_num)⟩

/-- The whole-period stitch contains exactly the eligible marked legs of
the two actual canonical permutations. Marks are read by original name. -/
def wholePeriodCanonicalStitch (a c : Equiv.Perm (Fin b.particles))
    (mark : Fin b.particles → Bool) : OpenArmWholePeriodStitch b k where
  first := a
  second := c
  mark := mark ∘ a
  active := Finset.univ.filter (MarkedSegment.Eligible (a.symm * c) (MarkedSegment.halfPieces k) (mark ∘ a))
  eligible := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  halfTime := wholePeriodCanonicalHalfTime T

local notation "S" => wholePeriodCanonicalStitch b T k
local notation "P" => Equiv.Perm (Fin b.particles)

theorem mem_wholePeriodCanonicalStitch_active (a c : P) (mark : Fin b.particles → Bool) (i : Fin b.particles) :
    a.symm i ∈ (S a c mark).active ↔ MarkedSegment.Eligible (c * a.symm) (MarkedSegment.halfPieces k) mark i := by
  simp only [wholePeriodCanonicalStitch, Finset.mem_filter, Finset.mem_univ, true_and]
  exact MarkedSegment.eligible_twoCut_legLabel_iff a c _ mark i

/-- The two permutation factorials and the actual canonical partition. -/
def wholePeriodCanonicalNormalization : ℝ≥0∞ :=
  (ENNReal.ofReal (interactionPartitionFunction b v T))⁻¹ *
    (b.particles.factorial : ℝ≥0∞)⁻¹ * (b.particles.factorial : ℝ≥0∞)⁻¹

/-- The original independent mark law with the distinguished-label factor. -/
def wholePeriodCanonicalMarkWeight (α : ℝ) (mark : Fin b.particles → Bool) : ℝ≥0∞ :=
  (ENNReal.ofReal α)⁻¹ * ENNReal.ofReal (cuttingLabelProbability (fun _ ↦ α) mark)

namespace OpenArmWholePeriodStitch

variable {b k} (s : OpenArmWholePeriodStitch b k) (root : s.Active)
variable (F : Finset s.Active) (hRoot : root ∉ F)

/-- Use the same physical law before retaining any particular selection. -/
def emptySelectionRootTag : s.FreeRootTag :=
  ⟨F, fun _ ↦ false, root, hRoot, fun _ ↦ rfl⟩

variable [Fintype s.Exposed] [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)
variable (q : ℝ) (x y : Torus b.side)

local notation "t" => s.emptySelectionRootTag root F hRoot
local notation "ν" => s.rootRemovedFreezeRecordMeasure F root
local notation "branch" => s.openRootFreezeBranchLaw root v x y r reg clearance cap visitors F fill
local notation "positiveLaw" => s.openRootPositiveBranchLaw t v x y r reg clearance cap visitors fill q

/-- The physical selected summands have exactly the mass of the original
open branch when the positive-law marginal holds. -/
theorem sum_lintegral_openRootPositiveBranchWeight_eq_mass_of_marginal
    (hMap : (positiveLaw).map Prod.snd = (branch).map Prod.fst) :
    (∑ sel : RemainingArm F → Bool,
      ∫⁻ z, s.openRootPositiveBranchWeight t v x y r reg clearance cap visitors fill q sel z ∂ν) = branch univ := by
  let W (sel : RemainingArm F → Bool) : s.OpenRootFreezeRecord root F → ℝ≥0∞ :=
    s.openRootPositiveBranchWeight t v x y r reg clearance cap visitors fill q sel
  have hMeas (sel : RemainingArm F → Bool) : Measurable (W sel) :=
    s.measurable_openRootPositiveBranchWeight t v x y r reg clearance cap visitors fill q sel
  have hSum := s.map_restrict_openRootPositiveBranchLaw_snd t v x y r reg clearance cap visitors fill q (fun _ ↦ True)
  change ((positiveLaw).restrict univ).map Prod.snd = _ at hSum
  simp only [Measure.restrict_univ, ite_true] at hSum
  rw [hMap] at hSum
  have hMass := congrArg (fun μ : Measure (s.OpenRootFreezeRecord root F) ↦ μ univ) hSum
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hMass
  change branch univ = ((ν).withDensity (fun z ↦ ∑ sel, W sel z)) univ at hMass
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_finsetSum _ (fun sel _ ↦ hMeas sel)] at hMass
  exact hMass.symm

end OpenArmWholePeriodStitch

variable (r reg clearance : ℝ) (cap visitors : ℕ)

/-- A filler is used only at unrecorded path slots in the actual geometry. -/
def wholePeriodFreezeFill (s : OpenArmWholePeriodStitch b k) (root : s.Active) : s.FreezeArm :=
  ⟨(root, false), 0, 0, 0⟩

local notation "Frozen" => fun (s : OpenArmWholePeriodStitch b k) (root : OpenArmWholePeriodStitch.Active s) ↦
  Finset.filter (fun (F : Finset (OpenArmWholePeriodStitch.Active s)) ↦ root ∉ F) Finset.univ
local notation "norm" => wholePeriodCanonicalNormalization b v T
local notation "markW" => wholePeriodCanonicalMarkWeight b

/-- The unnormalized crossed mass of the actual surviving branches.
Eligible roots and terminal outcomes are counted exactly once. -/
def wholePeriodCanonicalSurvivingMass (α : ℝ) (x y : Torus b.side) : ℝ≥0∞ :=
  ∑ a : P, ∑ c : P, ∑ m : Fin b.particles → Bool,
    let s := S a c m
    markW α m * ∑ root : s.Active, ∑ F ∈ Frozen s root,
      s.openRootFreezeBranchLaw root v x y r reg clearance cap visitors F (wholePeriodFreezeFill b k s root) univ

set_option maxHeartbeats 1400000 in
/-- The genuine canonical normalization of the surviving frozen branches
is dominated by the original open-cycle kernel. -/
theorem wholePeriodCanonicalSurvivingMass_mul_le_openCycleKernel {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (x y : Torus b.side) :
    norm * wholePeriodCanonicalSurvivingMass b v T k r reg clearance cap visitors α x y ≤
      canonicalOpenCycleKernel b v T x y := by
  let t := wholePeriodCanonicalHalfTime T
  let M (a c : P) (m : Fin b.particles → Bool) (i : Fin b.particles) :=
    (ENNReal.ofReal α)⁻¹ * ENNReal.ofReal (if m i then cuttingLabelProbability (fun _ ↦ α) m else 0) *
      openRootDensityTwoCuts b v t.val i a c x y
  rw [canonicalOpenCycleKernel_eq_marked_twoCuts b v T hα hα₁ x y]
  change norm * _ ≤ norm * ∑ i, ∑ a, ∑ c, ∑ m, M a c m i
  apply mul_le_mul' le_rfl
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin b.particles)))]
  unfold wholePeriodCanonicalSurvivingMass
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin b.particles)))]
  apply Finset.sum_le_sum
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m _
  let s := S a c m
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ root : s.Active, M a c m (a root.val) := by
      apply Finset.sum_le_sum
      intro root _
      have hMark : m (a root.val) = true := (s.eligible root.val root.property).1
      unfold M
      rw [ite_eq_left hMark]
      exact mul_le_mul' le_rfl (s.sum_openRootFreezeBranchLaw_mass_le root v x y r reg clearance cap visitors
        (wholePeriodFreezeFill b k s root) (Frozen s root))
    _ ≤ _ := Finset.sum_le_sum_of_injOn (fun root : s.Active ↦ a root.val)
      (fun _ _ _ _ h ↦ Subtype.ext (a.injective h)) (Finset.subset_univ _)
      (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ bot_le)

end
end BoseEinstein
