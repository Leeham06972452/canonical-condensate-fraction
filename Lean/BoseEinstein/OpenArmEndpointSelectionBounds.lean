import BoseEinstein.OpenArmRecordedPositiveLaw

/-! # A finite-volume uniform bound for the physical selection expansion -/

namespace BoseEinstein.OpenArmEndpointModel

open MeasureTheory ProbabilityTheory

noncomputable section

variable {I X V E : Type*} [MeasurableSpace X] [Fintype V] [DecidableEq V] [Fintype E]
  {A : V → Type*} [∀ v, MeasurableSpace (A v)]

/-- A single endpoint selection weight is uniformly bounded over the
observed endpoints and tested path kernels. This also bounds the weights
on fibres where no small-deficit estimate has been supplied. -/
theorem abs_selectionWeight_le (m : OpenArmEndpointModel I X V E A) {q : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (s : V → Bool) (u : I → X) :
    |m.selectionWeight q s u| ≤ (2 : ℝ) ^ Fintype.card E * (q ^ Fintype.card V)⁻¹ := by
  classical
  let _ : IsMarkovKernel m.sample := m.markov
  let moment (F : Finset E) : ℝ :=
    ∫ a, ∏ e ∈ F, m.deficit e (fun v ↦ a v.val) ∂m.sample u
  let P := cuttingLabelProbability (fun _ : V ↦ q) s
  have hP₀ : 0 ≤ P := cuttingLabelProbability_nonneg _ (fun _ ↦ hq.le) (fun _ ↦ hq₁) _
  have hP₁ : P ≤ 1 := by
    rw [← sum_cuttingLabelProbability (fun _ : V ↦ q)]
    exact Finset.single_le_sum (fun i _ ↦ cuttingLabelProbability_nonneg _
      (fun _ ↦ hq.le) (fun _ ↦ hq₁) i) (Finset.mem_univ s)
  have hMoment (F : Finset E) : |moment F| ≤ 1 := by
    let f (a : (v : V) → A v) := ∏ e ∈ F, m.deficit e (fun v ↦ a v.val)
    have hf₀ (a : (v : V) → A v) : 0 ≤ f a := Finset.prod_nonneg fun i _ ↦ m.deficit_nonneg i _
    have hf₁ (a : (v : V) → A v) : f a ≤ 1 := by
      calc
        f a ≤ ∏ _e ∈ F, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ ↦ m.deficit_nonneg i _) (fun i _ ↦ m.deficit_le_one i _)
        _ = 1 := Finset.prod_const_one
    change |∫ a, f a ∂m.sample u| ≤ 1
    rw [abs_of_nonneg (integral_nonneg hf₀)]
    calc
      _ ≤ ∫ _ : (v : V) → A v, (1 : ℝ) ∂m.sample u :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hf₀) (integrable_const _)
          (Filter.Eventually.of_forall hf₁)
      _ = _ := by simp [probReal_univ]
  let C := (q ^ Fintype.card V)⁻¹
  have hC₀ : 0 ≤ C := inv_nonneg.mpr (pow_nonneg hq.le _)
  let term (F : Finset E) :=
    if ∀ i ∈ openArmSupport m.ends F, s i = true then
      (-1 : ℝ) ^ F.card * (q ^ (openArmSupport m.ends F).card)⁻¹ * moment F else 0
  have hTerm (F : Finset E) : |term F| ≤ C := by
    by_cases hs : ∀ i ∈ openArmSupport m.ends F, s i = true
    · have hPow : q ^ Fintype.card V ≤ q ^ (openArmSupport m.ends F).card :=
        pow_le_pow_of_le_one hq.le hq₁ (Finset.card_le_univ _)
      have hInv := inv_anti₀ (pow_pos hq _) hPow
      have hInv₀ : 0 ≤ (q ^ (openArmSupport m.ends F).card)⁻¹ :=
        inv_nonneg.mpr (pow_nonneg hq.le _)
      simp only [term, ite_eq_left hs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hInv₀]
      exact (mul_le_of_le_one_right hInv₀ (hMoment F)).trans hInv
    · simpa only [term, ite_eq_right hs, abs_zero] using hC₀
  have hExpansion : |∑ F ∈ m.edges.powerset, term F| ≤ (2 : ℝ) ^ Fintype.card E * C := by
    calc
      _ ≤ ∑ F ∈ m.edges.powerset, |term F| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le m.edges.powerset term
      _ ≤ ∑ _F ∈ (Finset.univ : Finset E).powerset, C := by
        refine (Finset.sum_le_sum fun F _ ↦ hTerm F).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.powerset_mono.mpr (Finset.subset_univ _)) (fun _ _ _ ↦ hC₀)
      _ = _ := by simp [nsmul_eq_mul]
  change |P * ∑ F ∈ m.edges.powerset, term F| ≤ _
  rw [abs_mul, abs_of_nonneg hP₀]
  exact (mul_le_of_le_one_left (abs_nonneg _) hP₁).trans hExpansion

end
end BoseEinstein.OpenArmEndpointModel
