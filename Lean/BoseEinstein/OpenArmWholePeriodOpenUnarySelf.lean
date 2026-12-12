import BoseEinstein.OpenArmWholePeriodOpenUnaryUnit
import BoseEinstein.DeletionTransportCanonicalBathMatch

/-! Exact positive-period self-comparisons of an original whole-period arm. -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set MarkedSegment OpenArmFreezeContext OAI.HardSphere OAI.HardSphere.Wiener
open OAI.HardSphere.Bridge OAI.HardSphere.GaussianPacking
open scoped Classical

open private freezePieceOwner from BoseEinstein.OpenArmWholePeriodFreezeSlices
open private wholePeriodCutVertex from BoseEinstein.MarkedSegmentWholePeriodExtraction
open private dist_lift_le_torusDistance from BoseEinstein.DeletionTransportCanonicalBathMatch

noncomputable section

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k)

local notation "T" => s.armDuration.val
local notation "h₀" => s.halfTime.val

/-- A surviving original slot comes from the specified original arm and
one true elementary half-period index. -/
theorem exists_freezeSlot_eq_of_owner (F : Finset s.Active) (c : Bool) (i : Fin b.particles)
    (j : RemainingArm F) (hi : (s.physicalFreezeHalfPieces F c).owner i () = some j) :
    ∃ e : Fin (s.lengths.length + 1), s.edgeIndex.symm (c,i) = .inl (s.freezeArmIndex j.val,e) := by
  change freezePieceOwner s F (s.edgeIndex.symm (c,i)) = some j at hi
  cases hp : s.edgeIndex.symm (c,i) with
  | inr p =>
    simp only [hp, freezePieceOwner, reduceCtorEq] at hi
  | inl p =>
    rcases p with ⟨a,e⟩
    let l := s.freezeArmIndex.symm a
    by_cases hF : l.1 ∈ F
    · simp only [hp, freezePieceOwner, ← show l = s.freezeArmIndex.symm a from rfl, hF, dite_true,
        reduceCtorEq] at hi
    · simp only [hp, freezePieceOwner, ← show l = s.freezeArmIndex.symm a from rfl, hF, dite_false,
        Option.some.injEq] at hi
      have hTag : s.freezeArmIndex j.val = a := by
        rw [← hi]
        exact s.freezeArmIndex.apply_symm_apply a
      exact ⟨e, by rw [hTag]⟩

private theorem samePhase_index_mod_eq (a : s.Arm) (e f : Fin (s.lengths.length + 1))
    (hc : (s.edgeIndex (.inl (a,e))).1 = (s.edgeIndex (.inl (a,f))).1) :
    e.val % 2 = f.val % 2 := by
  rw [s.edgeIndex_arm, s.edgeIndex_arm] at hc
  unfold wholePeriodChronologicalArmSlot wholePeriodPieceSlot wholePeriodCutVertex wholeCut at hc
  dsimp only at hc
  cases ha : a.2
  · simp only [ha, Bool.false_eq_true, ite_false] at hc
    by_contra hn
    rcases Nat.mod_two_eq_zero_or_one (halfPieces k + e.val) with he | he <;>
      rcases Nat.mod_two_eq_zero_or_one (halfPieces k + f.val) with hf | hf
    · omega
    · simp [he,hf] at hc
    · simp [he,hf] at hc
    · omega
  · simp only [ha, ite_true] at hc
    rcases Nat.mod_two_eq_zero_or_one e.val with he | he <;>
      rcases Nat.mod_two_eq_zero_or_one f.val with hf | hf
    · exact he.trans hf.symm
    · simp [he,hf] at hc
    · simp [he,hf] at hc
    · exact he.trans hf.symm

private theorem exists_positive_even_gap {i j : ℕ} (hne : i ≠ j) (hmod : i % 2 = j % 2) :
    ∃ n : ℕ, 0 < n ∧ |(i : ℝ) - j| = 2 * n := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let n := (j - i) / 2
    have hN : 0 < n := by dsimp only [n]; omega
    have hJ : j = i + 2 * n := by dsimp only [n]; omega
    have hJ' : (j : ℝ) = (i : ℝ) + 2 * n := by exact_mod_cast hJ
    refine ⟨n,hN,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hlt.le))]
    linarith only [hJ']
  · let n := (i - j) / 2
    have hN : 0 < n := by dsimp only [n]; omega
    have hJ : i = j + 2 * n := by dsimp only [n]; omega
    have hJ' : (i : ℝ) = (j : ℝ) + 2 * n := by exact_mod_cast hJ
    refine ⟨n,hN,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hgt.le))]
    linarith only [hJ']

/-- Two different labels of the same original half-phase and same arm
are separated by a positive integer number of periods in physical time. -/
theorem freezeSlotClock_self_positive_period (F : Finset s.Active) (j : RemainingArm F)
    (c : Bool) (i l : Fin b.particles) (hil : i ≠ l)
    (hi : (s.physicalFreezeHalfPieces F c).owner i () = some j)
    (hl : (s.physicalFreezeHalfPieces F c).owner l () = some j) (q : Time) :
    ∃ n : ℕ, 0 < n ∧ T * |(s.freezeSlotClock (c,i) q : ℝ) - (s.freezeSlotClock (c,l) q : ℝ)| =
      n * (2 * h₀) := by
  obtain ⟨e, he⟩ := s.exists_freezeSlot_eq_of_owner F c i j hi
  obtain ⟨f, hf⟩ := s.exists_freezeSlot_eq_of_owner F c l j hl
  let a := s.freezeArmIndex j.val
  have hs : s.edgeIndex (.inl (a,e)) = (c,i) := by rw [← he, Equiv.apply_symm_apply]
  have ht : s.edgeIndex (.inl (a,f)) = (c,l) := by rw [← hf, Equiv.apply_symm_apply]
  have hEF : e.val ≠ f.val := by
    intro h
    have hEq : e = f := Fin.ext h
    rw [hEq, ht] at hs
    exact hil (congrArg Prod.snd hs).symm
  obtain ⟨n, hn, hGap⟩ := exists_positive_even_gap hEF (s.samePhase_index_mod_eq a e f (by rw [hs,ht]))
  refine ⟨n,hn,?_⟩
  rw [← abs_of_pos s.armDuration.property, ← abs_mul, mul_sub]
  simp only [freezeSlotClock, he, hf, Sum.elim_inl]
  have hClock (g : Fin (s.lengths.length + 1)) :
      s.freezePieceClock (a,g) q = s.mutualMeshClock (a.2,g) q := by
    unfold freezePieceClock mutualMeshClock
    split <;> rfl
  change |T * (s.freezePieceClock (a,e) q : ℝ) - T * (s.freezePieceClock (a,f) q : ℝ)| = _
  rw [hClock, hClock]
  rw [s.mutualMeshClock_elapsed, s.mutualMeshClock_elapsed]
  cases a.2
  · simp only [Bool.false_eq_true, ite_false]
    rw [show T - ((e.val : ℝ) + (q : ℝ)) * h₀ - (T - ((f.val : ℝ) + (q : ℝ)) * h₀) =
      ((f.val : ℝ) - e.val) * h₀ by ring, abs_mul, abs_of_pos s.halfTime.property, abs_sub_comm, hGap]
    ring
  · simp only [ite_true]
    rw [show ((e.val : ℝ) + (q : ℝ)) * h₀ - ((f.val : ℝ) + (q : ℝ)) * h₀ =
      ((e.val : ℝ) - f.val) * h₀ by ring, abs_mul, abs_of_pos s.halfTime.property, hGap]
    ring

/-- The self-contact part of the actual physical unary tested event
follows from the Euclidean bridge's positive-period self exclusion. -/
theorem freezeSlotClock_self_clear_of_deletionArmGood
    (F : Finset s.Active) (j : RemainingArm F) {r u radius : ℝ} (a a' : Point) (β : Bridge.Noise)
    (hRoom : 20 * r ≤ b.side.val / 2)
    (hGood : β ∈ deletionArmGood T (2 * h₀) a a' r u radius)
    (c : Bool) (i l : Fin b.particles) (hil : i ≠ l)
    (hi : (s.physicalFreezeHalfPieces F c).owner i () = some j)
    (hl : (s.physicalFreezeHalfPieces F c).owner l () = some j) (q : Time) :
    radius < torusDistance b.side
      (openArmPinnedSamplePath b.side T (a,a',β) (s.freezeSlotClock (c,i) q) 0)
      (openArmPinnedSamplePath b.side T (a,a',β) (s.freezeSlotClock (c,l) q) 0) := by
  let x := s.freezeSlotClock (c,i) q
  let y := s.freezeSlotClock (c,l) q
  obtain ⟨n, hn, hGap⟩ := s.freezeSlotClock_self_positive_period F j c i l hil hi hl q
  change T * |(x : ℝ) - (y : ℝ)| = _ at hGap
  rw [openArmPinnedSamplePath_apply, openArmPinnedSamplePath_apply]
  by_contra hHit
  have hCoord (p : Time) (d : Fin 3) : |leg T a a' β p d - a d| ≤ 10 * r :=
    (abs_position_apply_le_norm (WithLp.toLp 2 (leg T a a' β p - a)) d).trans (hGood.1.1.1 p)
  have hBox (d : Fin 3) : |leg T a a' β x d - leg T a a' β y d| ≤ b.side.val / 2 := by
    rw [show leg T a a' β x d - leg T a a' β y d =
      (leg T a a' β x d - a d) - (leg T a a' β y d - a d) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hCoord x d) (hCoord y d)).trans (by linarith only [hRoom]))
  have hLift : dist (leg T a a' β x) (leg T a a' β y) ≤ radius :=
    (dist_lift_le_torusDistance b.side _ _ hBox).trans (le_of_not_gt hHit)
  apply hGood.2
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)] at hGap
    rw [dist_comm] at hLift
    exact ⟨x,y,⟨n,hn,hGap⟩,hLift⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hGap
    exact ⟨y,x,⟨n,hn,hGap⟩,hLift⟩

end
end BoseEinstein.OpenArmWholePeriodStitch
