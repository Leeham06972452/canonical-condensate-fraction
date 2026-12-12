import BoseEinstein.OpenArmWholePeriodCanonicalTerminalProfile
import BoseEinstein.DeletionTransportRetainedUnary
import BoseEinstein.DeletionTransportEndpointIntensity

/-! # Integrating a deleted whole-period mark over its physical clearance set -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set
open scoped Classical ENNReal

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

local notation "Pos" => Torus b.side
local notation "Z" => s.OpenRootFreezeRecord t.root t.frozen
/-- Read an undeleted physical mark from the root-removed record. -/
def openRootDeletionCenter (z : Z) (i : s.Active) : Pos :=
  s.openRootPhysicalFreezeEnds t.root 0 0 z.1 i 0

local notation "center" => s.openRootDeletionCenter t

/-- Both sides at any undeleted mark refer to the same phase-zero position. -/
theorem openRootPhysicalFreezeEnds_diagonal_shared (x : Pos) (z : Z) (i : s.Active) (d : Fin 2) :
    s.openRootPhysicalFreezeEnds t.root x x z.1 i d =
      s.openRootPhysicalFreezeEnds t.root x x z.1 i 0 := by
  fin_cases d
  · rfl
  · unfold openRootPhysicalFreezeEnds
    by_cases hi : i = t.root
    · simp [hi]
    · simp only [hi, ite_false]
      exact (s.physicalFreezeEnds_shared _ i).symm

/-- The exact whole-period clearance is the complement of a single ball
for each undeleted physical mark. -/
theorem openRootEndpointClearance_eq_fixedAllowed (clearance : ℝ) (z : Z) :
    {x : Pos | s.openRootEndpointClearance t clearance z x} =
      deletionRetainedFixedAllowed b.side (Finset.univ.erase t.root) (center z) clearance := by
  ext x
  simp only [openRootEndpointClearance, deletionRetainedFixedAllowed, mem_ofPred_eq, mem_compl_iff,
    mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, not_exists, deletionTorusExclusionBall,
    openRootDeletionCenter, not_le]
  constructor
  · intro h i hi
    simpa only [torusDistance_comm b.side x] using h i hi 0
  · intro h i hi d
    rw [s.openRootPhysicalFreezeEnds_diagonal_shared t 0 z i d, torusDistance_comm]
    exact h i hi

/-- Once the unary already includes its fixed exclusions, only unfixed
marks with centers within seven mesh widths of the anchor can affect
its exact deletion factor. -/
theorem openRootEndpointClearance_indicator_eq_local (fixed : Finset s.Active) (z : Z) (a : Pos)
    {r clearance : ℝ} {f : Pos → ℝ}
    (hsr : clearance ≤ r)
    (hSupport : ∀ x, f x ≠ 0 → torusDistance b.side a x ≤ 6 * r)
    (hFixed : ∀ x, f x ≠ 0 →
      x ∈ deletionRetainedFixedAllowed b.side fixed (center z) clearance) :
    {x : Pos | s.openRootEndpointClearance t clearance z x}.indicator f =
      (deletionRetainedFixedAllowed b.side
        (((Finset.univ.erase t.root) \ fixed).filter
          fun i ↦ torusDistance b.side a (center z i) ≤ 7 * r)
        (center z) clearance).indicator f := by
  rw [s.openRootEndpointClearance_eq_fixedAllowed t clearance z]
  funext x
  by_cases hx : f x = 0
  · simp [Set.indicator_apply, hx]
  have hFixed' := hFixed x hx
  have hSplit : x ∈ deletionRetainedFixedAllowed b.side (Finset.univ.erase t.root) (center z) clearance ↔
      x ∈ deletionRetainedFixedAllowed b.side (Finset.univ.erase t.root \ fixed) (center z) clearance := by
    simp only [deletionRetainedFixedAllowed, mem_compl_iff, mem_iUnion, not_exists, Finset.mem_sdiff]
      at hFixed' ⊢
    constructor
    · intro h j hj
      exact h j hj.1
    · intro h j hj
      by_cases hMem : j ∈ fixed
      · exact hFixed' j hMem
      · exact h j ⟨hj, hMem⟩
  rw [Set.indicator_apply, Set.indicator_apply, hSplit,
    mem_deletionRetainedFixedAllowed_iff_local b.side (Finset.univ.erase t.root \ fixed)
      (center z) hsr (hSupport x hx)]

/-- The exact deleted-coordinate mass at a whole-period record is close
to one, and its normalized terminal-cell mass differs from the unary
terminal probability by at most the same exclusion budget. -/
theorem openRootEndpointDeletionMass_bounds {fixed : Finset s.Active} {z : Z} {a : Pos}
    {r clearance : ℝ} (T : Set Pos) {f : Pos → ℝ} {M : ℝ} {d : ℕ}
    (hs : 0 ≤ clearance) (hsr : clearance ≤ r)
    (hf : Integrable f volume) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : (∫ x, f x) = 1)
    (hM : ∀ x, f x ≤ M)
    (hSupport : ∀ x, f x ≠ 0 → torusDistance b.side a x ≤ 6 * r)
    (hFixed : ∀ x, f x ≠ 0 →
      x ∈ deletionRetainedFixedAllowed b.side fixed (center z) clearance)
    (hCount : (((Finset.univ.erase t.root) \ fixed).filter
      fun i ↦ torusDistance b.side a (center z i) ≤ 7 * r).card ≤ d)
    (hSmall : M * ((d : ℝ) * (4 * Real.pi * clearance ^ 3)) < 1) :
    let w := {x : Pos | s.openRootEndpointClearance t clearance z x}.indicator f
    let ε := M * ((d : ℝ) * (4 * Real.pi * clearance ^ 3))
    (∫ x, w x) ∈ Icc (1 - ε) 1 ∧
      |(∫ x in T, deletionNormalizedDensity volume w x) - ∫ x in T, f x| ≤ ε := by
  intro w ε
  let near := ((Finset.univ.erase t.root) \ fixed).filter
    fun i ↦ torusDistance b.side a (center z i) ≤ 7 * r
  let B := fun i ↦ deletionTorusExclusionBall b.side (center z i) clearance
  let v := 4 * Real.pi * clearance ^ 3
  have hM₀ : 0 ≤ M := (hf₀ a).trans (hM a)
  have hBudget : M * ((near.card : ℝ) * v) ≤ ε :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hCount) (by dsimp [v]; positivity)) hM₀
  have hLocal : w = (⋃ i ∈ near, B i)ᶜ.indicator f :=
    s.openRootEndpointClearance_indicator_eq_local t fixed z a hsr hSupport hFixed
  have hB (i : s.Active) : MeasurableSet (B i) :=
    measurableSet_deletionTorusExclusionBall b.side (center z i) clearance
  have hVol (i : s.Active) : (volume : Measure Pos).real (B i) ≤ v :=
    volume_deletionTorusExclusionBall_le b.side (center z i) hs
  rw [hLocal]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (sub_le_sub_left hBudget 1).trans
      (deletionSingleSite_partition_ge near B hf hf₁ (fun i _ ↦ hB i) (fun i _ ↦ hVol i)
        hM₀ (Filter.Eventually.of_forall hM))
  · rw [← hf₁]
    exact integral_mono (hf.indicator (MeasurableSet.biUnion near.countable_toSet (fun i _ ↦ hB i)).compl)
      hf (Set.indicator_le' (fun _ _ ↦ le_rfl) (fun x _ ↦ hf₀ x))
  · exact (deletionEndpointSiteMass_sub_le near B T hf (Filter.Eventually.of_forall hf₀) hf₁
      (fun i _ ↦ hB i) (fun i _ ↦ hVol i) hM₀ (Filter.Eventually.of_forall hM)
      (hBudget.trans_lt hSmall)).trans hBudget

end
end BoseEinstein.OpenArmWholePeriodStitch
