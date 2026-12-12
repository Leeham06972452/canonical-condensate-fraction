import BoseEinstein.OpenArmConditionalCoefficients

/-!
# Activity bound from the arm matching moment

At Bernoulli scale `q`, the one-edge deficit bound `q ^ (4 * (Δ + 1))`
turns the matching estimate into two powers of `q` per incident arm.
One power pays for the inverse Bernoulli selection probability.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory

noncomputable section

variable {V E Ω : Type*} [DecidableEq V] [DecidableEq E] [MeasurableSpace Ω]
  {A : V → Type*} [∀ i, MeasurableSpace (A i)] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The arm matching moment leaves one power of `q` per incident arm in the
signed, Bernoulli-rescaled coefficient of any edge family. -/
theorem openArmInteractionCoefficient_abs_le_of_degree_bound
    (ends : E → Finset V) (edges : Finset E)
    (hEnds : ∀ e ∈ edges, (ends e).card = 2) (Δ : ℕ)
    (hDegree : ∀ v, (edges.filter fun e ↦ v ∈ ends e).card ≤ Δ)
    (d : (e : E) → ((i : ends e) → A i.val) → ℝ) (hd : ∀ e, Measurable (d e))
    (X : (i : V) → Ω → A i) (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (h₀ : ∀ e ω, 0 ≤ armDeficit ends d X e ω)
    (h₁ : ∀ e ω, armDeficit ends d X e ω ≤ 1)
    {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hScale : ε ≤ q ^ (4 * (Δ + 1)))
    (hMean : ∀ e ∈ edges, (∫ ω, armDeficit ends d X e ω ∂μ) ≤ ε)
    (F : Finset E) (hF : F ⊆ edges) :
    |openArmInteractionCoefficient ends q
      (fun G ↦ ∫ ω, ∏ e ∈ G, armDeficit ends d X e ω ∂μ) F| ≤
      q ^ (openArmSupport ends F).card := by
  let j := (openArmSupport ends F).card
  let k : ℕ := 4 * (Δ + 1)
  let m := ∫ ω, ∏ e ∈ F, armDeficit ends d X e ω ∂μ
  have hFdegree (v : V) : (F.filter fun e ↦ v ∈ ends e).card ≤ Δ :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hF)).trans (hDegree v)
  have hε₁ : ε ≤ 1 := hScale.trans (pow_le_one₀ hq.le hq₁)
  have hm₀ : 0 ≤ m := integral_nonneg fun ω ↦ Finset.prod_nonneg fun e _ ↦ h₀ e ω
  have hm : m ≤ ε ^ ((j : ℝ) / (2 * ((Δ : ℝ) + 1))) :=
    integral_armDeficit_prod_le_of_degree_bound ends d hd X hX hIndep F
      (fun e he ↦ hEnds e (hF he)) Δ hFdegree h₀ h₁ hε hε₁ (fun e he ↦ hMean e (hF he))
  have hExponent : (k : ℝ) * ((j : ℝ) / (2 * ((Δ : ℝ) + 1))) = ((j * 2 : ℕ) : ℝ) := by
    have hDenom : (Δ : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [k]
    push_cast
    field_simp [hDenom]
    ring
  have hmPow : m ≤ (q ^ j) ^ 2 := calc
    m ≤ ε ^ ((j : ℝ) / (2 * ((Δ : ℝ) + 1))) := hm
    _ ≤ (q ^ k) ^ ((j : ℝ) / (2 * ((Δ : ℝ) + 1))) :=
      Real.rpow_le_rpow hε.le hScale (by positivity)
    _ = (q ^ j) ^ 2 := by
      rw [← Real.rpow_natCast q k, ← Real.rpow_mul hq.le, hExponent,
        Real.rpow_natCast, pow_mul]
  have hqj : 0 < q ^ j := pow_pos hq _
  change |(-1 : ℝ) ^ F.card * (q ^ j)⁻¹ * m| ≤ q ^ j
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (inv_nonneg.mpr hqj.le), abs_of_nonneg hm₀]
  calc
    _ ≤ (q ^ j)⁻¹ * (q ^ j) ^ 2 := mul_le_mul_of_nonneg_left hmPow (inv_nonneg.mpr hqj.le)
    _ = _ := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hqj.ne', one_mul]

/-- At fixed degree, any positive upper limit for `q` is attained once
the positive mean-deficit bound is small enough. -/
theorem exists_openArmMatchingBernoulliParameter (Δ : ℕ) {ε qMax : ℝ}
    (hε : 0 < ε) (hqMax : 0 < qMax) (hSmall : ε ≤ qMax ^ (4 * (Δ + 1))) :
    ∃ q : ℝ, 0 < q ∧ q ≤ qMax ∧ q ^ (4 * (Δ + 1)) = ε := by
  let k : ℕ := 4 * (Δ + 1)
  have hk : 0 < (k : ℝ) := by
    dsimp only [k]
    positivity
  have hRoot (x : ℝ) (hx : 0 ≤ x) : (x ^ k) ^ (1 / (k : ℝ)) = x := by
    rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx, mul_one_div_cancel hk.ne', Real.rpow_one]
  refine ⟨ε ^ (1 / (k : ℝ)), Real.rpow_pos_of_pos hε _, ?_, ?_⟩
  · exact (Real.rpow_le_rpow hε.le hSmall (by positivity)).trans_eq (hRoot qMax hqMax.le)
  · change (ε ^ (1 / (k : ℝ))) ^ k = ε
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, one_div_mul_cancel hk.ne', Real.rpow_one]

end
end BoseEinstein
