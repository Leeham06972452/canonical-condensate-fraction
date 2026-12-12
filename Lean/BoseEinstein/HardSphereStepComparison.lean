import BoseEinstein.StepScatteringLength
import BoseEinstein.ConfinementGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Bounded step comparison for a hard core

A positive radial step inside the hard core defines a bounded repulsion.
Its potential expectation vanishes on the zero-extended hard-sphere
space, so the step can be used in the radial lower bound there.
-/

namespace BoseEinstein

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal

noncomputable section

/-- The bounded repulsion of height `M` on the ball of radius `a`. -/
def boundedStepRepulsion (a M : ℝ) (ha : 0 < a) (hM : 0 < M) : BoundedRepulsion where
  value := fun x ↦ if ‖x‖ < a then M else 0
  measurable := measurable_const.ite (measurableSet_lt continuous_norm.measurable measurable_const) measurable_const
  nonnegative := fun x ↦ by split_ifs <;> linarith only [hM]
  bounded := ⟨M, fun x ↦ by split_ifs <;> linarith only [hM]⟩
  radial := fun x y hxy ↦ by rw [hxy]
  range := a
  range_pos := ha
  zero_outside := fun x hx ↦ ite_eq_right hx.not_gt
  nonzero_measure := by
    have hset : {x : Position | 0 < (if ‖x‖ < a then M else 0)} = ball 0 a := by
      ext x
      rw [mem_ofPred_eq, mem_ball, dist_zero_right]
      by_cases hx : ‖x‖ < a <;> simp only [hx, ↓reduceIte, hM, lt_self_iff_false]
    rw [hset]
    exact measure_ball_pos (volume : Measure Position) 0 ha

theorem boundedStepRepulsion_pairEnergy_eq_zero_of_hardSphereDomain (b : Box)
    {a M core : ℝ} (ha : 0 < a) (hM : 0 < M) (hCore : a ≤ core)
    {X : Configuration b} (hX : X ∈ hardSphereDomain b core) :
    (Interaction.bounded (boundedStepRepulsion a M ha hM)).pairEnergy b X = 0 := by
  unfold Interaction.pairEnergy
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j hj
  have hij : i ≠ j := (Finset.mem_filter.1 hj).2.ne
  exact boundedRepulsion_periodize_eq_zero_of_range_lt b.side (boundedStepRepulsion a M ha hM)
    (X i) (X j) (hCore.trans_lt ((mem_hardSphereDomain_iff_ne b core X).1 hX i j hij))

/-- The interior step contributes zero potential energy to every
zero-extended hard-sphere vector. -/
theorem boundedStepRepulsion_expectation_eq_zero_on_hardSphereL2 (b : Box)
    {a M core : ℝ} (ha : 0 < a) (hM : 0 < M) (hCore : a ≤ core)
    (ψ : HardSphereL2 b core) :
    (∫ X, (Interaction.bounded (boundedStepRepulsion a M ha hM)).pairEnergy b X * ‖ψ.val.val X‖ ^ 2) = 0 := by
  have hSupp := (mem_hardSphereSubmodule b core ψ.val).1 ψ.property
  have hZero : (fun X ↦ (Interaction.bounded (boundedStepRepulsion a M ha hM)).pairEnergy b X *
      ‖ψ.val.val X‖ ^ 2) =ᵐ[volume] (fun _ ↦ 0) := by
    filter_upwards [hSupp] with X hX
    by_cases hs : X ∈ hardSphereDomain b core
    · rw [boundedStepRepulsion_pairEnergy_eq_zero_of_hardSphereDomain b ha hM hCore hs, zero_mul]
    · rw [hX hs, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  rw [integral_congr_ae hZero, integral_zero]

end
end BoseEinstein
