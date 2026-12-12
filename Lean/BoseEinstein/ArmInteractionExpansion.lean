import BoseEinstein.CuttingMultipliers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bernoulli expansion of the mutual arm interaction

The product of the mutual interaction factors is averaged by
selecting the arm labels independently. The selection probability
of all vertices of an edge set cancels its inverse power of the
Bernoulli parameter.
-/

namespace BoseEinstein

open MeasureTheory

noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- The probability of retaining every label in a fixed subset. -/
theorem sum_bernoulliArmWeight_inclusion (q : ℝ) (R : Finset V) :
    (∑ s : V → Bool, if ∀ i ∈ R, s i = true then cuttingLabelProbability (fun _ ↦ q) s else 0) =
      q ^ R.card := by
  classical
  let f (i : V) (b : Bool) := if i ∈ R ∧ b = false then (0 : ℝ) else if b then q else 1 - q
  have hF (s : V → Bool) : (∏ i, f i (s i)) =
      if ∀ i ∈ R, s i = true then cuttingLabelProbability (fun _ ↦ q) s else 0 := by
    by_cases hs : ∀ i ∈ R, s i = true
    · rw [ite_eq_left hs, cuttingLabelProbability]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ R
      · simp only [f, hi, hs i hi, Bool.true_eq_false, and_false, ite_false, ite_true]
      · simp only [f, hi, false_and, ite_false]
    · rw [ite_eq_right hs]
      push Not at hs
      obtain ⟨i, hi, hsi⟩ := hs
      have hb : s i = false := by cases ht : s i <;> simp_all
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [f, hi, hb, and_self, ite_true])
  calc
    _ = ∑ s : V → Bool, ∏ i, f i (s i) := Finset.sum_congr rfl (fun s _ ↦ (hF s).symm)
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ = ∏ i : V, if i ∈ R then q else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ R <;> simp [f, hi]
    _ = ∏ _i ∈ R, q := by
      symm
      calc
        _ = ∏ i ∈ R, if i ∈ R then q else 1 := Finset.prod_congr rfl (fun i hi ↦ (ite_eq_left hi).symm)
        _ = _ := Finset.prod_subset (Finset.subset_univ _) (fun i _ hi ↦ ite_eq_right hi)
    _ = _ := Finset.prod_const q

/-- The sum of edge moments incident to the selected arm labels. -/
def armInteractionExpansion (edges : Finset E) (incident : Finset E → Finset V)
    (q : ℝ) (moment : Finset E → ℝ) (s : V → Bool) : ℝ :=
  ∑ F ∈ edges.powerset, if ∀ i ∈ incident F, s i = true then
    (-1 : ℝ) ^ F.card * (q ^ (incident F).card)⁻¹ * moment F else 0

/-- Averaging the edge expansion over independent selections removes
the inverse powers of the selection probability. -/
theorem sum_bernoulliArmInteractionExpansion (edges : Finset E) (incident : Finset E → Finset V)
    {q : ℝ} (hq : q ≠ 0) (moment : Finset E → ℝ) :
    (∑ s : V → Bool, cuttingLabelProbability (fun _ ↦ q) s *
        armInteractionExpansion edges incident q moment s) =
      ∑ F ∈ edges.powerset, (-1 : ℝ) ^ F.card * moment F := by
  let P (s : V → Bool) := cuttingLabelProbability (fun _ ↦ q) s
  let A (F : Finset E) := (-1 : ℝ) ^ F.card * (q ^ (incident F).card)⁻¹ * moment F
  have hSwap (s : V → Bool) (F : Finset E) :
      P s * (if ∀ i ∈ incident F, s i = true then A F else 0) =
        (if ∀ i ∈ incident F, s i = true then P s else 0) * A F := by
    split <;> simp
  change (∑ s : V → Bool, P s * (∑ F ∈ edges.powerset,
    if ∀ i ∈ incident F, s i = true then A F else 0)) = _
  simp_rw [Finset.mul_sum, hSwap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  rw [← Finset.sum_mul]
  change (∑ s : V → Bool, if ∀ i ∈ incident F, s i = true then
    cuttingLabelProbability (fun _ ↦ q) s else 0) * A F = _
  rw [sum_bernoulliArmWeight_inclusion]
  dsimp only [A]
  have hP : q ^ (incident F).card ≠ 0 := pow_ne_zero _ hq
  field_simp

/-- The averaged expansion is the full expectation of the mutual weight. -/
theorem sum_bernoulliArmInteractionExpansion_eq_integral [DecidableEq E] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (edges : Finset E) (incident : Finset E → Finset V)
    {q : ℝ} (hq : q ≠ 0) (d : E → Ω → ℝ) (hd : ∀ e, Measurable (d e))
    (hd₀ : ∀ e ω, 0 ≤ d e ω) (hd₁ : ∀ e ω, d e ω ≤ 1) :
    (∑ s : V → Bool, cuttingLabelProbability (fun _ ↦ q) s *
      armInteractionExpansion edges incident q (fun F ↦ ∫ ω, ∏ e ∈ F, d e ω ∂μ) s) =
      ∫ ω, ∏ e ∈ edges, (1 - d e ω) ∂μ := by
  have hInt (F : Finset E) : Integrable (fun ω ↦ ∏ e ∈ F, d e ω) μ := by
    apply (integrable_const (1 : ℝ)).mono' (Finset.measurable_fun_prod _ (fun e _ ↦ hd e)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun e _ ↦ hd₀ e ω)]
      exact Finset.prod_le_one₀ (fun e _ ↦ hd₀ e ω) (fun e _ ↦ hd₁ e ω)
  rw [sum_bernoulliArmInteractionExpansion edges incident hq]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun F _ ↦ (hInt F).const_mul _)]
  apply integral_congr_ae
  filter_upwards with ω
  simpa only [Finset.prod_const_one, mul_one] using (Finset.prod_sub (fun _ ↦ (1 : ℝ)) (fun e ↦ d e ω) edges).symm

end
end BoseEinstein
