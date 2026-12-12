import BoseEinstein.WarmTransportObservedTerminalCount
import BoseEinstein.WarmTransportRetainedClosedStratum

/-! # The observed terminal count in the physical held and moving coordinates -/

namespace BoseEinstein.OpenArmWholePeriodStitch

open MeasureTheory Set OpenArmFreezeContext OAI.HardSphere
open scoped Classical ENNReal

noncomputable section

set_option quotPrecheck false

variable {b : Box} {k : ℕ} (s : OpenArmWholePeriodStitch b k) (t : s.FreeRootTag)

local notation "X" => Torus b.side
local notation "F" => t.frozen
local notation "C" => s.PhysicalFreezeBranchRecord F
local notation "A" => s.Active
local notation "I" => {i : A // i ∉ F}
local notation "arm" => fun (i : I) (d : Fin 2) ↦ (Subtype.mk (Subtype.val i, d) (Subtype.property i) : RemainingArm F)
local notation "retain" => s.warmTransportRetainedMovingSet t

/-- Drop the single auxiliary root held outside the moving set and count
the actual retained positions in the terminal cube. -/
def warmTransportMovingObservedTerminalCount (r : ℝ) (home U : Set X) (z : C) : ℝ≥0∞ :=
  ∑ i ∈ retain r home z.1.1, U.indicator 1 (s.physicalFreezeEnds z.1 i 0)

theorem measurable_warmTransportMovingObservedTerminalCount (r : ℝ) {home U : Set X}
    (hHome : MeasurableSet home) (hU : MeasurableSet U) :
    Measurable (s.warmTransportMovingObservedTerminalCount t r home U) := by
  unfold warmTransportMovingObservedTerminalCount
  simp_rw [warmTransportRetainedMovingSet, Finset.sum_filter]
  apply Finset.measurable_fun_sum
  intro i _
  have hSite : MeasurableSet {z : C | i ∈ retain r home z.1.1} :=
    (s.measurableSet_mem_warmTransportRetainedMovingSet t r home hHome i).preimage measurable_fst.fst
  simp only [warmTransportRetainedMovingSet, Finset.mem_filter, Finset.mem_univ, true_and] at hSite
  exact ((measurable_const.indicator hU).comp ((measurable_pi_apply (0 : Fin 2)).comp
    ((measurable_pi_apply i).comp (s.measurable_physicalFreezeEnds.comp measurable_fst)))).ite hSite measurable_const

set_option maxHeartbeats 1300000 in
/-- The original observed count differs from the moving count by at most
the one mark reserved in the held record. -/
theorem warmTransportObservedTerminalCount_moving_bounds (r : ℝ) (home U : Set X) (z : C) :
    s.warmTransportMovingObservedTerminalCount t r home U z ≤
      s.warmTransportObservedTerminalCount F r t.selection home U z ∧
    s.warmTransportObservedTerminalCount F r t.selection home U z ≤
      s.warmTransportMovingObservedTerminalCount t r home U z + 1 := by
  let f (i : A) : ℝ≥0∞ := if hi : i ∉ F then
    if t.selection (arm ⟨i, hi⟩ 0) = true ∨ t.selection (arm ⟨i, hi⟩ 1) = true then 0
    else (s.warmTransportClosedTerminalEvent F r home U ⟨i, hi⟩).indicator 1 z
    else 0
  have hSum : s.warmTransportObservedTerminalCount F r t.selection home U z = ∑ i : A, f i := calc
    _ = ∑ i : I, f i.val := by
      unfold warmTransportObservedTerminalCount
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [f, dite_eq_left i.property]
    _ = ∑ i ∈ Finset.univ.filter (fun i : A ↦ i ∉ F), f i := by
      rw [← Finset.subtype_univ (p := fun i : A ↦ i ∉ F), Finset.sum_subtype_eq_sum_filter]
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hF : i ∈ F := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
      simp only [f, dite_eq_right (not_not_intro hF)]
  let g (i : A) := U.indicator (1 : X → ℝ≥0∞) (s.physicalFreezeEnds z.1 i 0)
  have hTerm (i : A) (hne : i ≠ t.root) :
      f i = if i ∈ retain r home z.1.1 then g i else 0 := by
    by_cases hi : i ∉ F
    · have hset : i ∈ retain r home z.1.1 ↔
          (∀ d : Fin 2, t.selection (arm ⟨i, hi⟩ d) = false) ∧
          s.observedFreezeAnchor F z.1.1 (arm ⟨i, hi⟩ 0) ∈ home ∧
          torusDistance b.side (s.observedFreezeAnchor F z.1.1 (arm ⟨i, hi⟩ 0))
            (s.observedFreezeAnchor F z.1.1 (arm ⟨i, hi⟩ 1)) ≤ r := by
        simp only [warmTransportRetainedMovingSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, _, ha, hb⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨hi, hne, ha, hb⟩⟩
      classical
      simp only [f, dite_eq_left hi, hset, warmTransportClosedTerminalEvent, indicator_apply, mem_ofPred_eq, g]
      cases h0 : t.selection (arm ⟨i, hi⟩ 0) <;> cases h1 : t.selection (arm ⟨i, hi⟩ 1) <;>
        by_cases hHome : s.observedFreezeAnchor F z.1.1 (arm ⟨i, hi⟩ 0) ∈ home <;>
        by_cases hNear : torusDistance b.side (s.observedFreezeAnchor F z.1.1 (arm ⟨i, hi⟩ 0))
            (s.observedFreezeAnchor F z.1.1 (arm ⟨i, hi⟩ 1)) ≤ r <;>
        simp [Fin.forall_fin_two, h0, h1, hHome, hNear]
    · have hnot : i ∉ retain r home z.1.1 := fun hz ↦ hi ((Finset.mem_filter.mp hz).2.choose)
      simp only [f, dite_eq_right hi, hnot, ite_false]
  have hSubset : retain r home z.1.1 ⊆ (Finset.univ : Finset A).erase t.root := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun h ↦ s.warmTransportRetainedMovingSet_root_notMem t r home z.1.1
      (h ▸ hi), Finset.mem_univ i⟩
  have hMove : (∑ i ∈ (Finset.univ : Finset A).erase t.root, f i) =
      s.warmTransportMovingObservedTerminalCount t r home U z := by
    have hFilter : ((Finset.univ : Finset A).erase t.root).filter (fun i ↦ i ∈ retain r home z.1.1) =
        retain r home z.1.1 := by
      ext i
      exact Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hSubset h, h⟩⟩
    rw [Finset.sum_congr rfl (fun i hi ↦ hTerm i (Finset.ne_of_mem_erase hi)), ← Finset.sum_filter, hFilter]
    rfl
  have hOne : f t.root ≤ 1 := by
    dsimp only [f]
    rw [dite_eq_left t.root_unfrozen]
    by_cases hl : t.selection (arm ⟨t.root, t.root_unfrozen⟩ 0) = true ∨
        t.selection (arm ⟨t.root, t.root_unfrozen⟩ 1) = true
    · simp only [hl, ite_true, zero_le]
    · rw [ite_eq_right hl]
      exact indicator_le_self' (fun _ _ ↦ zero_le) _
  rw [hSum, ← Finset.sum_erase_add _ f (Finset.mem_univ t.root), hMove]
  exact ⟨le_self_add, add_le_add le_rfl hOne⟩

/-- The physical moving density and the original observed density differ
by at most the reciprocal marking volume. -/
theorem warmTransportMovingObservedDeviation_le (r : ℝ) (home U : Set X) (z : C)
    {d : ℝ} (hd : 0 < d) (target : ℝ) :
    |(s.warmTransportMovingObservedTerminalCount t r home U z).toReal / d - target| ≤
      |(s.warmTransportObservedTerminalCount F r t.selection home U z).toReal / d - target| + 1 / d := by
  let M := s.warmTransportMovingObservedTerminalCount t r home U z
  let O := s.warmTransportObservedTerminalCount F r t.selection home U z
  obtain ⟨hMA, hAM⟩ := s.warmTransportObservedTerminalCount_moving_bounds t r home U z
  have hE : s.warmTransportEligibleTerminalCount U z.1 ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro i _
    by_cases hi : s.physicalFreezeEnds z.1 i 0 ∈ U
    · simpa only [indicator_of_mem hi, Pi.one_apply] using ENNReal.one_ne_top
    · simpa only [indicator_of_notMem hi] using ENNReal.zero_ne_top
  have hO : O ≠ ∞ :=
    ne_top_of_le_ne_top hE (s.warmTransportObservedTerminalCount_le_eligible F r t.selection home U z)
  have hM : M ≠ ∞ := ne_top_of_le_ne_top hO hMA
  have hMA' : M.toReal / d ≤ O.toReal / d := div_le_div_of_nonneg_right (ENNReal.toReal_mono hO hMA) hd.le
  have hAM' : O.toReal ≤ M.toReal + 1 := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hM, ENNReal.one_ne_top⟩) hAM
    change O.toReal ≤ (M + 1).toReal at h
    rwa [ENNReal.toReal_add hM ENNReal.one_ne_top, ENNReal.toReal_one] at h
  have hDiv : O.toReal / d ≤ M.toReal / d + 1 / d := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hAM' hd.le
  have h := abs_sub_le (M.toReal / d) (O.toReal / d) target
  rw [abs_of_nonpos (sub_nonpos.mpr hMA')] at h
  change |M.toReal / d - target| ≤ |O.toReal / d - target| + 1 / d
  linarith only [h, hDiv]

end
end BoseEinstein.OpenArmWholePeriodStitch
