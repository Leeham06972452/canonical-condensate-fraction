import BoseEinstein.OpenArmFreezeRecordLaw
import BoseEinstein.OpenArmPhysicalFreezeTests
import BoseEinstein.TerminalRetainedMarkMassLoss

/-! # A finite expected loss bound for the actual terminal frozen marks -/

namespace BoseEinstein

open MeasureTheory Set Filter
open scoped Classical ENNReal

noncomputable section

variable {Ξ I D : Type*} [MeasurableSpace Ξ] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A finite count with measurable membership tests is measurable. -/
theorem measurable_openArmFinsetCount (s : Ξ → Finset I)
    (hs : ∀ i, MeasurableSet {ξ | i ∈ s ξ}) : Measurable (fun ξ ↦ (s ξ).card) := by
  convert measurable_openArmVisitorCount Finset.univ (fun ξ i ↦ i ∈ s ξ) (fun i _ ↦ hs i) using 1
  funext ξ
  congr 1
  ext i
  simp

namespace OpenArmFreezeRules.ObservedTests

variable {R : Ξ → OpenArmFreezeRules I D} {d : Ξ → I → D}
    (hTests : OpenArmFreezeRules.ObservedTests R d)

include hTests in
/-- Eligibility itself may be sampled, as in the independent marking law. -/
theorem measurableSet_mem_final_sampled (S : Ξ → Finset I)
    (hS : ∀ i, MeasurableSet {ξ | i ∈ S ξ}) (i : I) :
    MeasurableSet {ξ | i ∈ (R ξ).final (S ξ) (d ξ)} := by
  have hEq (T : Finset I) : {ξ | S ξ = T} = ⋂ j : I, {ξ | j ∈ S ξ ↔ j ∈ T} := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff]
  have hBranch (T : Finset I) : MeasurableSet {ξ | S ξ = T} := by
    rw [hEq T]
    refine MeasurableSet.iInter fun j ↦ ?_
    by_cases h : j ∈ T
    · simpa only [h, iff_true] using hS j
    · simp only [h, iff_false]
      exact (hS j).compl
  have hFull : {ξ | i ∈ (R ξ).final (S ξ) (d ξ)} =
      ⋃ T : Finset I, {ξ | S ξ = T} ∩ {ξ | i ∈ (R ξ).final T (d ξ)} := by
    ext ξ
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨S ξ, rfl, h⟩
    · rintro ⟨T, hT, hi⟩
      rwa [hT]
  rw [hFull]
  exact MeasurableSet.iUnion fun T ↦ (hBranch T).inter (hTests.measurableSet_mem_frozenAt T T.card i)

end OpenArmFreezeRules.ObservedTests

omit [DecidableEq I] in
private theorem integrable_normalized_openArmCount (μ : Measure Ξ) [IsFiniteMeasure μ]
    (s : Ξ → Finset I) (hs : ∀ i, MeasurableSet {ξ | i ∈ s ξ}) {v : ℝ} (hv : 0 < v) :
    Integrable (fun ξ ↦ ((s ξ).card : ℝ) / v) μ := by
  have hMeas := ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (measurable_openArmFinsetCount s hs)).div_const v
  refine Integrable.of_bound hMeas.aestronglyMeasurable ((Fintype.card I : ℝ) / v) (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (s ξ)) hv.le

private theorem integral_indicator_le_sqrt_secondMoment (μ : Measure Ξ) [IsFiniteMeasure μ]
    (f : Ξ → ℝ) (hfm : Measurable f) (hf₀ : ∀ ξ, 0 ≤ f ξ) {C : ℝ} (hf : ∀ ξ, f ξ ≤ C)
    {bad : Set Ξ} (hBad : MeasurableSet bad) :
    (∫ ξ, bad.indicator f ξ ∂μ) ≤ Real.sqrt (μ.real bad * ∫ ξ, f ξ ^ 2 ∂μ) := by
  let g : Ξ → ℝ := bad.indicator (fun _ ↦ 1)
  have hgM : Measurable g := measurable_const.indicator hBad
  have hg₀ (ξ : Ξ) : 0 ≤ g ξ := indicator_nonneg (fun _ _ ↦ zero_le_one) ξ
  have hfLp : MemLp f (ENNReal.ofReal 2) μ := MemLp.of_bound hfm.aestronglyMeasurable C
    (Eventually.of_forall fun ξ ↦ (Real.norm_of_nonneg (hf₀ ξ)).symm ▸ hf ξ)
  have hgLp : MemLp g (ENNReal.ofReal 2) μ := MemLp.of_bound hgM.aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ by rw [Real.norm_of_nonneg (hg₀ ξ)]; exact indicator_le_self' (fun _ _ ↦ zero_le_one) ξ)
  have hTwo : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hTwo (Eventually.of_forall hg₀) (Eventually.of_forall hf₀) hgLp hfLp
  have hEq (ξ : Ξ) : g ξ * f ξ = bad.indicator f ξ := by
    by_cases hξ : ξ ∈ bad <;> simp [g, hξ]
  have hSq (ξ : Ξ) : g ξ ^ (2 : ℝ) = g ξ := by
    rw [Real.rpow_two]
    by_cases hξ : ξ ∈ bad <;> simp [g, hξ]
  simp_rw [hEq, hSq, Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have hG : (∫ ξ, g ξ ∂μ) = μ.real bad := by
    rw [integral_indicator hBad, setIntegral_const, smul_eq_mul, mul_one]
  rw [hG, ← Real.sqrt_mul measureReal_nonneg] at h
  exact h

/-- The frozen count is dominated by the same count on the neighborhood
failure event. -/
theorem integral_openArmFrozenCount_le_indicator {R : Ξ → OpenArmFreezeRules I D} {d : Ξ → I → D}
    (hTests : OpenArmFreezeRules.ObservedTests R d) (μ : Measure Ξ) [IsFiniteMeasure μ]
    (S cand : Ξ → Finset I) (hS : ∀ i, MeasurableSet {ξ | i ∈ S ξ})
    (hCand : ∀ i, MeasurableSet {ξ | i ∈ cand ξ}) {bad : Set Ξ} (hBad : MeasurableSet bad) {v : ℝ} (hv : 0 < v)
    (hSurvive : ∀ᵐ ξ ∂μ, ξ ∉ bad → ∀ i ∈ cand ξ, i ∉ (R ξ).final (S ξ) (d ξ)) :
    (∫ ξ, (((cand ξ) ∩ (R ξ).final (S ξ) (d ξ)).card : ℝ) / v ∂μ) ≤
      ∫ ξ, bad.indicator (fun ξ ↦ ((cand ξ).card : ℝ) / v) ξ ∂μ := by
  let f (ξ : Ξ) : ℝ := ((cand ξ).card : ℝ) / v
  let lost (ξ : Ξ) := (cand ξ) ∩ (R ξ).final (S ξ) (d ξ)
  have hLI := integrable_normalized_openArmCount μ lost
    (fun i ↦ by
      simp only [lost, Finset.mem_inter]
      exact (hCand i).inter (hTests.measurableSet_mem_final_sampled S hS i)) hv
  have hFI := (integrable_normalized_openArmCount μ cand hCand hv).indicator hBad
  apply integral_mono_ae hLI hFI
  filter_upwards [hSurvive] with ξ hSurviveξ
  by_cases hξ : ξ ∈ bad
  · rw [indicator_of_mem hξ]
    exact div_le_div_of_nonneg_right (by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_left : lost ξ ⊆ cand ξ)) hv.le
  · rw [indicator_of_notMem hξ]
    have hEmpty : lost ξ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hC, hF⟩ := Finset.mem_inter.mp hi
      exact (hSurviveξ hξ i hC) hF
    simp [hEmpty]

/-- The finite freezing loss is bounded by the square root of the failure
probability times the normalized occupancy second moment. -/
theorem integral_openArmFrozenCount_le {R : Ξ → OpenArmFreezeRules I D} {d : Ξ → I → D}
    (hTests : OpenArmFreezeRules.ObservedTests R d) (μ : Measure Ξ) [IsFiniteMeasure μ]
    (S cand : Ξ → Finset I) (hS : ∀ i, MeasurableSet {ξ | i ∈ S ξ})
    (hCand : ∀ i, MeasurableSet {ξ | i ∈ cand ξ}) {bad : Set Ξ} (hBad : MeasurableSet bad) {v : ℝ} (hv : 0 < v)
    (hSurvive : ∀ᵐ ξ ∂μ, ξ ∉ bad → ∀ i ∈ cand ξ, i ∉ (R ξ).final (S ξ) (d ξ)) :
    (∫ ξ, (((cand ξ) ∩ (R ξ).final (S ξ) (d ξ)).card : ℝ) / v ∂μ) ≤
      Real.sqrt (μ.real bad * ∫ ξ, (((cand ξ).card : ℝ) / v) ^ 2 ∂μ) := by
  let f (ξ : Ξ) : ℝ := ((cand ξ).card : ℝ) / v
  have hFM : Measurable f := ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    (measurable_openArmFinsetCount cand hCand)).div_const v
  have hf₀ (ξ : Ξ) : 0 ≤ f ξ := by dsimp [f]; positivity
  have hfBound (ξ : Ξ) : f ξ ≤ (Fintype.card I : ℝ) / v :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (cand ξ)) hv.le
  exact (integral_openArmFrozenCount_le_indicator hTests μ S cand hS hCand hBad hv hSurvive).trans
    (integral_indicator_le_sqrt_secondMoment μ f hFM hf₀ hfBound hBad)

/-- A dominating occupancy with controlled absolute error also suffices
for the freezing bound, even without a uniform second moment. -/
theorem integral_openArmFrozenCount_le_occupancy {R : Ξ → OpenArmFreezeRules I D} {d : Ξ → I → D}
    (hTests : OpenArmFreezeRules.ObservedTests R d) (μ : Measure Ξ) [IsFiniteMeasure μ]
    (S cand : Ξ → Finset I) (hS : ∀ i, MeasurableSet {ξ | i ∈ S ξ})
    (hCand : ∀ i, MeasurableSet {ξ | i ∈ cand ξ}) {bad : Set Ξ} (hBad : MeasurableSet bad) {v : ℝ} (hv : 0 < v)
    (hSurvive : ∀ᵐ ξ ∂μ, ξ ∉ bad → ∀ i ∈ cand ξ, i ∉ (R ξ).final (S ξ) (d ξ))
    (occupancy : Ξ → ℝ) (hOcc : Integrable occupancy μ)
    (hDominates : ∀ᵐ ξ ∂μ, ((cand ξ).card : ℝ) / v ≤ occupancy ξ) (ρ : ℝ) :
    (∫ ξ, (((cand ξ) ∩ (R ξ).final (S ξ) (d ξ)).card : ℝ) / v ∂μ) ≤
      ρ * μ.real bad + ∫ ξ, |occupancy ξ - ρ| ∂μ := by
  have hA := (integrable_normalized_openArmCount μ cand hCand hv).indicator hBad
  have hB : Integrable (bad.indicator (fun _ ↦ ρ)) μ := (integrable_const ρ).indicator hBad
  have hC : Integrable (fun ξ ↦ |occupancy ξ - ρ|) μ := (hOcc.sub (integrable_const ρ)).abs
  refine (integral_openArmFrozenCount_le_indicator hTests μ S cand hS hCand hBad hv hSurvive).trans ?_
  calc
    _ ≤ ∫ ξ, bad.indicator (fun _ ↦ ρ) ξ + |occupancy ξ - ρ| ∂μ := by
      apply integral_mono_ae hA (hB.add hC)
      filter_upwards [hDominates] with ξ hξ
      change bad.indicator (fun x ↦ ((cand x).card : ℝ) / v) ξ ≤
        bad.indicator (fun _ ↦ ρ) ξ + |occupancy ξ - ρ|
      by_cases h : ξ ∈ bad
      · simp only [indicator_of_mem h]
        linarith only [hξ, le_abs_self (occupancy ξ - ρ)]
      · simp only [indicator_of_notMem h, zero_add, abs_nonneg]
    _ = _ := by
      rw [integral_add hB hC, integral_indicator hBad, setIntegral_const, smul_eq_mul, mul_comm (μ.real bad)]

end
end BoseEinstein
