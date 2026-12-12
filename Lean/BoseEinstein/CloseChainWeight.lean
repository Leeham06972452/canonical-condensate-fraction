import BoseEinstein.OpenChainIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Volume bounds for close chains

An exponential weight bounds the indicator of a chain with a small total
clearance. The integral then factors into one-step bounds.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- The ordered pair at one step of a chain with fixed starting point. -/
def openChainStep {n : ℕ} (x : α) (z : Fin n → α) (i : Fin n) : α × α :=
  (Fin.cons (α := fun _ : Fin (n + 1) ↦ α) x z i.castSucc, z i)

private theorem measurable_openChainStep {n : ℕ} (i : Fin n) :
    Measurable (fun p : α × (Fin n → α) ↦ openChainStep p.1 p.2 i) := by
  have hC (j : Fin (n + 1)) :
      Measurable (fun p : α × (Fin n → α) ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ α) p.1 p.2 j) := by
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simpa only [Fin.cons_zero] using (measurable_fst : Measurable (Prod.fst : α × (Fin n → α) → α))
    · simpa only [Fin.cons_succ, Function.comp_def] using (measurable_pi_apply k).comp
        (measurable_snd : Measurable (Prod.snd : α × (Fin n → α) → Fin n → α))
  exact (hC i.castSucc).prodMk ((measurable_pi_apply i).comp measurable_snd)

/-- A chain whose steps lie in a prescribed set and whose total step cost is bounded. -/
def closeChainSet {n : ℕ} (S : Set (α × α)) (c : α × α → ℝ) (r : ℝ) (x : α) : Set (Fin n → α) :=
  {z | (∀ i, openChainStep x z i ∈ S) ∧ (∑ i, c (openChainStep x z i)) ≤ r}

theorem measurableSet_closeChainData {n : ℕ} {S : Set (α × α)} (hS : MeasurableSet S)
    {c : α × α → ℝ} (hc : Measurable c) (r : ℝ) :
    MeasurableSet {p : α × (Fin n → α) | p.2 ∈ closeChainSet S c r p.1} := by
  have hEq : {p : α × (Fin n → α) | p.2 ∈ closeChainSet S c r p.1} =
      (⋂ i : Fin n, (fun p : α × (Fin n → α) ↦ openChainStep p.1 p.2 i) ⁻¹' S) ∩
        {p : α × (Fin n → α) | (∑ i : Fin n, c (openChainStep p.1 p.2 i)) ≤ r} := by
    ext p
    simp only [closeChainSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [hEq]
  exact (MeasurableSet.iInter fun i ↦ measurable_openChainStep i hS).inter
    (measurableSet_le (Finset.measurable_fun_sum _ fun i _ ↦ hc.comp (measurable_openChainStep i))
      measurable_const)

/-- The exponentially weighted cost of one allowable step. -/
def closeChainStepWeight (S : Set (α × α)) (c : α × α → ℝ) (rate : ℝ) : α × α → ℝ≥0∞ :=
  S.indicator (fun p ↦ ENNReal.ofReal (Real.exp (-rate * c p)))

set_option maxHeartbeats 600000 in
/-- The volume of allowable continuations from a fixed start is bounded by
the exponential of the budget times a product of one-step integrals. -/
theorem measure_closeChainSet_le {S : Set (α × α)} (hS : MeasurableSet S)
    {c : α × α → ℝ} (hc : Measurable c) (μ : Measure α) [SigmaFinite μ]
    {rate r : ℝ} (hRate : 0 ≤ rate) {C : ℝ≥0∞}
    (hRow : ∀ x, (∫⁻ y, closeChainStepWeight S c rate (x, y) ∂μ) ≤ C) (n : ℕ) (x : α) :
    Measure.pi (fun _ : Fin n ↦ μ) (closeChainSet S c r x) ≤ ENNReal.ofReal (Real.exp (rate * r)) * C ^ n := by
  let ν : Measure (Fin n → α) := Measure.pi (fun _ ↦ μ)
  let K := closeChainStepWeight S c rate
  let M := ENNReal.ofReal (Real.exp (rate * r))
  let F := closeChainSet (n := n) S c r x
  have hF : MeasurableSet F := (measurable_const.prodMk measurable_id)
    (measurableSet_closeChainData (n := n) hS hc r)
  have hK : Measurable K := ((measurable_const.mul hc).exp.ennreal_ofReal).indicator hS
  have hChain : Measurable (openChainWeight (n := n) K x) :=
    (measurable_openChainWeight hK n).comp (measurable_const.prodMk measurable_id)
  have hBound (z : Fin n → α) : F.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤ M * openChainWeight K x z := by
    by_cases hz : z ∈ F
    · rcases hz with ⟨hEdges, hCost⟩
      rw [Set.indicator_of_mem (show z ∈ F from ⟨hEdges, hCost⟩)]
      have hEq : openChainWeight K x z = ENNReal.ofReal (Real.exp (-rate * (∑ i, c (openChainStep x z i)))) := by
        calc
          _ = ∏ i : Fin n, ENNReal.ofReal (Real.exp (-rate * c (openChainStep x z i))) := by
            unfold openChainWeight
            exact Finset.prod_congr rfl (fun i _ ↦ Set.indicator_of_mem (hEdges i) _)
          _ = _ := by
            rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum, ← Finset.mul_sum]
      rw [hEq]
      dsimp only [M]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one, ← Real.exp_zero]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hCost hRate]))
    · rw [Set.indicator_of_notMem hz]
      exact zero_le
  calc
    _ = ∫⁻ z, F.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂ν := by rw [lintegral_indicator_const hF, one_mul]
    _ ≤ ∫⁻ z, M * openChainWeight K x z ∂ν := lintegral_mono hBound
    _ = M * (∫⁻ z, openChainWeight K x z ∂ν) := lintegral_const_mul _ hChain
    _ ≤ _ := mul_le_mul_of_nonneg_left (lintegral_openChainWeight_le μ hK hRow n x) zero_le

/-- The corresponding bound when the starting point is integrated over a set. -/
theorem measure_closeChainStart_le {S : Set (α × α)} (hS : MeasurableSet S)
    {c : α × α → ℝ} (hc : Measurable c) (μ : Measure α) [SigmaFinite μ]
    {Q : Set α} (hQ : MeasurableSet Q) {rate r : ℝ} (hRate : 0 ≤ rate) {C : ℝ≥0∞}
    (hRow : ∀ x, (∫⁻ y, closeChainStepWeight S c rate (x, y) ∂μ) ≤ C) (n : ℕ) :
    (μ.prod (Measure.pi (fun _ : Fin n ↦ μ)))
      {p | p.1 ∈ Q ∧ p.2 ∈ closeChainSet S c r p.1} ≤
        μ Q * (ENNReal.ofReal (Real.exp (rate * r)) * C ^ n) := by
  let ν : Measure (Fin n → α) := Measure.pi (fun _ ↦ μ)
  let E : Set (α × (Fin n → α)) := {p | p.1 ∈ Q ∧ p.2 ∈ closeChainSet S c r p.1}
  have hE : MeasurableSet E := (measurable_fst hQ).inter (measurableSet_closeChainData hS hc r)
  rw [Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ x, Q.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (rate * r)) * C ^ n) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Q
      · rw [Set.indicator_of_mem hx]
        have hSection : (fun z : Fin n → α ↦ (x, z)) ⁻¹' E = closeChainSet S c r x := by
          ext z
          change (x ∈ Q ∧ z ∈ closeChainSet S c r x) ↔ z ∈ closeChainSet S c r x
          exact and_iff_right hx
        change ν ((fun z : Fin n → α ↦ (x, z)) ⁻¹' E) ≤ _
        rw [hSection]
        exact measure_closeChainSet_le hS hc μ hRate hRow n x
      · rw [Set.indicator_of_notMem hx]
        simp only [E, preimage_ofPred_eq, hx, false_and, ofPred_false, measure_empty, le_rfl]
    _ = _ := by rw [lintegral_indicator_const hQ, mul_comm]

end
end BoseEinstein
