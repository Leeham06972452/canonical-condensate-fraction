import BoseEinstein.CuttingMultipliers
import BoseEinstein.LocalExchangeScreening
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Discarded count and integrated screening cost
-/

namespace BoseEinstein

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- The screen amplitude in a retained/discarded assignment. A true mark
routes the auxiliary label into the discarded species. -/
def exchangeScreenAssignmentAmplitude {α : Type*} [Fintype α] (θ : α → ℝ) (s : α → Bool) : ℝ :=
  ∏ a, if s a then Real.sin (θ a) else Real.cos (θ a)

theorem exchangeScreenAssignmentAmplitude_sq {α : Type*} [Fintype α]
    (θ : α → ℝ) (s : α → Bool) : exchangeScreenAssignmentAmplitude θ s ^ 2 =
      cuttingLabelProbability (fun a ↦ Real.sin (θ a) ^ 2) s := by
  rw [exchangeScreenAssignmentAmplitude, cuttingLabelProbability, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro a _
  cases s a
  · simp only [Bool.false_eq_true, ite_false]
    linarith only [Real.sin_sq_add_cos_sq (θ a)]
  · simp

/-- Routing into the two output species preserves the input mass at each
configuration. -/
theorem sum_exchangeScreenAssignmentAmplitude_sq {α : Type*} [Fintype α] [DecidableEq α]
    (θ : α → ℝ) : (∑ s : α → Bool, exchangeScreenAssignmentAmplitude θ s ^ 2) = 1 := by
  simp_rw [exchangeScreenAssignmentAmplitude_sq, sum_cuttingLabelProbability]

/-- The mean number routed to the discarded species is the sum of the
one-label discard probabilities. -/
theorem sum_exchangeScreenAssignmentAmplitude_discarded {α : Type*} [Fintype α] [DecidableEq α]
    (θ : α → ℝ) :
    (∑ s : α → Bool, exchangeScreenAssignmentAmplitude θ s ^ 2 *
      ∑ a, if s a then (1 : ℝ) else 0) = ∑ a, Real.sin (θ a) ^ 2 := by
  simp_rw [exchangeScreenAssignmentAmplitude_sq]
  exact cuttingLabelProbability_mean_retained _

/-- An assignment retaining a fully screened label has zero amplitude. -/
theorem exchangeScreenAssignmentAmplitude_eq_zero {α : Type*} [Fintype α]
    (θ : α → ℝ) (s : α → Bool) (a : α) (hs : s a = false) (hθ : Real.cos (θ a) = 0) :
    exchangeScreenAssignmentAmplitude θ s = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hs, hθ])

/-- Integrate the two pointwise screening bounds against the input
configuration law. An expected collision count at most `D * r³ * (N+V)`
gives the order `r³` loss and the order `r` angular kinetic cost. The two
terms `N` and `V` can come from cross-source intensity and auxiliary
second factorial intensity respectively. -/
theorem exchangeScreenExpectedBudget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (loss gradient count : Ω → ℝ) {D A r N V : ℝ} (hr : 0 < r)
    (hLoss : Integrable loss μ) (hGradient : Integrable gradient μ) (hCount : Integrable count μ)
    (hLossBound : loss ≤ᵐ[μ] count)
    (hGradientBound : ∀ᵐ ω ∂μ, gradient ω ≤ Real.pi ^ 2 * (A / r) ^ 2 * count ω)
    (hCollision : (∫ ω, count ω ∂μ) ≤ D * r ^ 3 * (N + V)) :
    (∫ ω, loss ω ∂μ) ≤ D * r ^ 3 * (N + V) ∧
    (∫ ω, gradient ω ∂μ) ≤ (Real.pi ^ 2 * A ^ 2 * D) * r * (N + V) := by
  refine ⟨(integral_mono_ae hLoss hCount hLossBound).trans hCollision, ?_⟩
  let M := Real.pi ^ 2 * (A / r) ^ 2
  calc
    _ ≤ ∫ ω, M * count ω ∂μ := integral_mono_ae hGradient (hCount.const_mul M) hGradientBound
    _ = M * ∫ ω, count ω ∂μ := integral_const_mul _ _
    _ ≤ M * (D * r ^ 3 * (N + V)) := mul_le_mul_of_nonneg_left hCollision (by dsimp [M]; positivity)
    _ = _ := by
      dsimp only [M]
      field_simp [hr.ne']

end
end BoseEinstein
