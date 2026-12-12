import BoseEinstein.WarmTransportDeletionDensity
import BoseEinstein.WarmTransportEndpointKernel
import BoseEinstein.DeletionTransportNormalizeExterior

/-! # The warm conditional terminal-cell probability on a physical branch -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)
variable [Fintype s.Exterior]
variable (v : Interaction) (r reg clearance : ℝ) (cap visitors : ℕ) (fill : s.FreezeArm)

local notation "Pos" => Torus b.side
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
local notation "K" => s.warmTransportRootArmKernel t v r reg clearance cap visitors fill
local notation "C" => s.openRootCommonPositiveWeight t v r reg clearance cap visitors fill
local notation "W" => fun q z x ↦ ENNReal.toReal
  (s.openRootPositiveBranchWeight t v x x r reg clearance cap visitors fill q t.selection z)

/-- The paired tested arm contribution with only the already exposed
fixed-center exclusions. -/
def warmRootFixedUnaryWeight (fixed : Finset s.Active) (z : Z) : Pos → ℝ :=
  (deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance).indicator
    (fun x ↦ (K z 0 x * K z 1 x).toReal)

local notation "unary" => s.warmRootFixedUnaryWeight t v r reg clearance cap visitors fill

theorem warmRootFixedUnaryWeight_nonneg (fixed : Finset s.Active) (z : Z) (x : Pos) :
    0 ≤ unary fixed z x := Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) x

/-- The exact weight keeps the actual bath coefficient and the extra
clearance against the moving labels. The input inclusion ensures that
each position tested by the unary is also tested by the full branch. -/
theorem openRootPositiveBranchWeight_toReal_eq_clearance_mul_unary
    (fixed : Finset s.Active) (hFixed : fixed ⊆ Finset.univ.erase t.root) (q : ℝ) (z : Z) (x : Pos) :
    W q z x = (C q z).toReal *
      {x : Pos | s.openRootEndpointClearance t clearance z x}.indicator (unary fixed z) x := by
  change (s.openRootPositiveBranchWeight t v x x r reg clearance cap visitors fill q t.selection z).toReal = _
  rw [s.openRootPositiveBranchWeight_eq_warmTransportPair t v r reg clearance cap visitors fill q z x,
    ENNReal.toReal_mul]
  by_cases h : x ∈ {x : Pos | s.openRootEndpointClearance t clearance z x}
  · have hA : x ∈ deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance := by
      rw [s.openRootEndpointClearance_eq_fixedAllowed t clearance z] at h
      simp only [deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion, not_exists] at h ⊢
      exact fun i hi ↦ h i (hFixed hi)
    simp only [indicator_of_mem h, warmRootFixedUnaryWeight, indicator_of_mem hA]
  · simp only [indicator_of_notMem h, ENNReal.toReal_zero]

/-- On a positive physical branch, normalizing the diagonal exactly
cancels the observed bath coefficient and the fixed unary normalizer. -/
theorem openRootPositiveBranchWeight_normalized_eq_clearance
    (fixed : Finset s.Active) (hFixed : fixed ⊆ Finset.univ.erase t.root) (q : ℝ) (z : Z)
    (hUnary : 0 < ∫ x, unary fixed z x) (hBranch : 0 < ∫ x, W q z x) :
    let f := deletionNormalizedDensity volume (unary fixed z)
    let w := {x : Pos | s.openRootEndpointClearance t clearance z x}.indicator f
    deletionNormalizedDensity volume (W q z) = deletionNormalizedDensity volume w := by
  intro f w
  let m := ∫ x, unary fixed z x
  let c := (C q z).toReal
  have hCM (x : Pos) :
      {x : Pos | s.openRootEndpointClearance t clearance z x}.indicator (unary fixed z) x = m * w x := by
    by_cases hx : x ∈ {x : Pos | s.openRootEndpointClearance t clearance z x}
    · simp only [w, f, indicator_of_mem hx, deletionNormalizedDensity]
      rw [mul_comm, div_mul_cancel₀ _ hUnary.ne']
    · simp only [w, indicator_of_notMem hx, mul_zero]
  have hFactor : W q z = fun x ↦ (c * m) * w x := by
    funext x
    rw [s.openRootPositiveBranchWeight_toReal_eq_clearance_mul_unary t v r reg clearance cap visitors fill
      fixed hFixed q z x, hCM, mul_assoc]
  have hNZ : c * m ≠ 0 := by
    rw [hFactor, integral_const_mul] at hBranch
    exact (mul_ne_zero_iff.mp hBranch.ne').1
  rw [hFactor]
  exact funext (deletionNormalizedDensity_const_mul volume w hNZ)

/-- The exact terminal restriction on the positive warm branch differs
from the unary hit probability by at most the physical local clearance cost. -/
theorem openRootPositiveBranchCellProbability_sub_le
    (fixed : Finset s.Active) (hFixed : fixed ⊆ Finset.univ.erase t.root) (q : ℝ) (z : Z) (Q : Set Pos)
    (hClear : 0 ≤ clearance) (hClearR : clearance ≤ r)
    (hUnaryInt : Integrable (unary fixed z) volume) (hUnary : 0 < ∫ x, unary fixed z x)
    (hBranch : 0 < ∫ x, W q z x) {M : ℝ} {d : ℕ}
    (hCount : (((Finset.univ.erase t.root) \ fixed).filter
      fun i ↦ torusDistance b.side (s.rootRecordAnchor t 0 z) (s.openRootDeletionCenter t z i) ≤ 7 * r).card ≤ d)
    (hSmall : M * ((d : ℝ) * (4 * Real.pi * clearance ^ 3)) < 1) :
    let f := deletionNormalizedDensity volume (unary fixed z)
    (∀ x, f x ≤ M) →
    (∀ x, f x ≠ 0 → torusDistance b.side (s.rootRecordAnchor t 0 z) x ≤ 6 * r) →
    |(∫ x in Q, deletionNormalizedDensity volume (W q z) x) - ∫ x in Q, f x| ≤
      M * ((d : ℝ) * (4 * Real.pi * clearance ^ 3)) := by
  intro f hUpper hSupport
  have hIf : Integrable f volume := hUnaryInt.div_const _
  have hf₀ (x : Pos) : 0 ≤ f x :=
    div_nonneg (s.warmRootFixedUnaryWeight_nonneg t v r reg clearance cap visitors fill fixed z x) hUnary.le
  have hf₁ : (∫ x, f x) = 1 := by
    change (∫ x, unary fixed z x / (∫ y, unary fixed z y)) = 1
    rw [integral_div, div_self hUnary.ne']
  have hfFixed (x : Pos) (hx : f x ≠ 0) :
      x ∈ deletionRetainedFixedAllowed b.side fixed (s.openRootDeletionCenter t z) clearance := by
    by_contra! h
    apply hx
    unfold f deletionNormalizedDensity warmRootFixedUnaryWeight
    rw [indicator_of_notMem h, zero_div]
  rw [s.openRootPositiveBranchWeight_normalized_eq_clearance t v r reg clearance cap visitors fill
    fixed hFixed q z hUnary hBranch]
  exact (s.openRootEndpointDeletionMass_bounds t Q hClear hClearR hIf hf₀ hf₁ hUpper
    hSupport hfFixed hCount hSmall).2

end
end BoseEinstein.OpenArmWholePeriodStitch
