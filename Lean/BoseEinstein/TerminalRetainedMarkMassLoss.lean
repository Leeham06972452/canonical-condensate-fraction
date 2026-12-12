import BoseEinstein.TerminalRetainedMarkMassThinning
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Basic

/-!
# Terminal losses after marking

The retention tests remove marked vertices from the original terminal
population. These comparisons also apply when the auxiliary decisions,
such as the marks discarded by the positive expansion, depend on the paths.
-/

namespace BoseEinstein.MarkedSegment

open MeasureTheory Set

noncomputable section

private theorem integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf₂ : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, |f x| ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  let a := ∫ x, |f x| ∂μ
  have ha : 0 ≤ a := integral_nonneg (fun x ↦ abs_nonneg (f x))
  have hLinear : Integrable (fun x ↦ (2 * a) * |f x|) μ := hf.abs.const_mul _
  have hDiff : Integrable (fun x ↦ f x ^ 2 - 2 * a * |f x|) μ := hf₂.sub hLinear
  have hsq : 0 ≤ ∫ x, (f x) ^ 2 - 2 * a * |f x| + a ^ 2 ∂μ := by
    refine integral_nonneg fun x ↦ ?_
    change 0 ≤ f x ^ 2 - 2 * a * |f x| + a ^ 2
    nlinarith [sq_nonneg (|f x| - a), sq_abs (f x)]
  rw [integral_add hDiff (integrable_const (a ^ 2)),
    integral_sub hf₂ hLinear, integral_const_mul, integral_const, probReal_univ,
    one_smul] at hsq
  have hsq' : a ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by dsimp only [a] at *; nlinarith
  exact (Real.le_sqrt ha (integral_nonneg fun x ↦ sq_nonneg (f x))).mpr hsq'

/-- Integrating the conditional binomial variance over the unmarked paths
gives the normalized mean absolute marking error. -/
theorem integral_abs_terminalMarkingError_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (α : Set.Icc (0 : ℝ) 1)
    (hα : 0 < (α : ℝ)) (candidates : Ω → Finset ι) {v : ℝ} (hv : 0 < v)
    (hError : Integrable (fun p : Ω × (ι → Bool) ↦
      terminalMarkedCount (candidates p.1) p.2 / ((α : ℝ) * v) -
        ((candidates p.1).card : ℝ) / v) (μ.prod (markLaw α)))
    (hErrorSq : Integrable (fun p : Ω × (ι → Bool) ↦
      (terminalMarkedCount (candidates p.1) p.2 / ((α : ℝ) * v) -
        ((candidates p.1).card : ℝ) / v) ^ 2) (μ.prod (markLaw α)))
    (hCount : Integrable (fun ω ↦ ((candidates ω).card : ℝ) / v) μ)
    {D : ℝ} (hDensity : (∫ ω, ((candidates ω).card : ℝ) / v ∂μ) ≤ D) :
    (∫ p : Ω × (ι → Bool), |terminalMarkedCount (candidates p.1) p.2 / ((α : ℝ) * v) -
      ((candidates p.1).card : ℝ) / v| ∂μ.prod (markLaw α)) ≤ Real.sqrt (D / ((α : ℝ) * v)) := by
  let : IsProbabilityMeasure (markLaw (ι := ι) α) := by unfold markLaw; infer_instance
  refine (integral_abs_le_sqrt_integral_sq hError hErrorSq).trans (Real.sqrt_le_sqrt ?_)
  rw [integral_prod _ hErrorSq]
  calc
    _ ≤ ∫ ω, ((candidates ω).card : ℝ) / v / ((α : ℝ) * v) ∂μ :=
      integral_mono hErrorSq.integral_prod_left (hCount.div_const _) fun ω ↦
        integral_terminalMarkedCount_normalized_centered_sq_le α hα (candidates ω) hv
    _ ≤ _ := by rw [integral_div]; exact div_le_div_of_nonneg_right hDensity (by positivity)

/-- The mean count of marked diameter failures is bounded by the mean count
of the long-path candidates failing the diameter test, with the marking
probability canceling exactly at the terminal normalization. -/
theorem integral_terminalMarkedDiameterCount_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (α : Set.Icc (0 : ℝ) 1)
    (hα : 0 < (α : ℝ)) (large : Ω → Finset ι) {v : ℝ} (hv : 0 < v)
    (hCount : Integrable (fun p : Ω × (ι → Bool) ↦
      terminalMarkedCount (large p.1) p.2) (μ.prod (markLaw α))) :
    (∫ p : Ω × (ι → Bool), terminalMarkedCount (large p.1) p.2 / ((α : ℝ) * v)
      ∂μ.prod (markLaw α)) = ∫ ω, ((large ω).card : ℝ) / v ∂μ := by
  let : IsProbabilityMeasure (markLaw (ι := ι) α) := by unfold markLaw; infer_instance
  rw [integral_prod _ (hCount.div_const _)]
  simp_rw [integral_div, integral_terminalMarkedCount, integral_mul_const]
  field_simp

/-- The normalized fixed-path eligibility loss is at most the unmarked
candidate density times `2 * P * α`. This form is convenient for averaging
over the unmarked Gibbs law. -/
theorem integral_terminalEligibilityLoss_normalized_le {ι : Type*} [Fintype ι]
    (α : Set.Icc (0 : ℝ) 1) (hα : 0 < (α : ℝ))
    (σ : Equiv.Perm ι) (P : ℕ) (s : Finset ι)
    (hlong : ∀ i ∈ s, ∀ j : ℕ, 0 < j → j ≤ P → (σ ^ j) i ≠ i) {v : ℝ} (hv : 0 < v) :
    (∫ m, (∑ i ∈ s, (terminalMarkIndicator i m -
        ({m | Eligible σ P m i} : Set (ι → Bool)).indicator (fun _ ↦ (1 : ℝ)) m)) /
        ((α : ℝ) * v) ∂markLaw α) ≤ 2 * (P : ℝ) * (α : ℝ) * ((s.card : ℝ) / v) := by
  rw [integral_div]
  calc
    _ ≤ 2 * (P : ℝ) * (α : ℝ)^2 * s.card / ((α : ℝ) * v) :=
      div_le_div_of_nonneg_right (integral_terminalEligibilityLoss_le α σ P s hlong) (by positivity)
    _ = _ := by field_simp

/-- A diameter test at half the margin puts both cut anchors in the home
site and bounds their separation. -/
theorem terminalAnchors_mem_of_diameter {X T : Type*} [PseudoMetricSpace X]
    {site : Set X} (segment : T → X) (root left right : T) {w : ℝ}
    (hw : 0 < w) (hMargin : Metric.ball (segment root) w ⊆ site)
    (hDiameter : ∀ s t, dist (segment s) (segment t) ≤ w / 2) :
    segment left ∈ site ∧ segment right ∈ site ∧ dist (segment left) (segment right) ≤ w := by
  refine ⟨hMargin ((hDiameter left root).trans_lt (by linarith)),
    hMargin ((hDiameter right root).trans_lt (by linarith)), ?_⟩
  exact (hDiameter left right).trans (by linarith)

/-- Uniformly integrable normalized counts lose little mean mass on a
neighborhood-failure event of small probability. -/
theorem integral_terminalNeighborhoodLoss_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {count : Ω → ℝ} (hcount : Measurable count)
    (hcountI : Integrable count μ) (hcount₀ : ∀ ω, 0 ≤ count ω)
    {bad : Set Ω} (hbad : MeasurableSet bad) {K : ℝ} (hK : 0 ≤ K) :
    (∫ ω, bad.indicator count ω ∂μ) ≤ K * μ.real bad +
      ∫ ω, ({ω | K < count ω} : Set Ω).indicator count ω ∂μ := by
  let tail : Set Ω := {ω | K < count ω}
  have htail : MeasurableSet tail := measurableSet_lt measurable_const hcount
  have hInt : Integrable (bad.indicator (fun _ ↦ K)) μ := (integrable_const K).indicator hbad
  have hBound : (∫ ω, bad.indicator count ω ∂μ) ≤
      ∫ ω, bad.indicator (fun _ ↦ K) ω + tail.indicator count ω ∂μ := by
    apply integral_mono (hcountI.indicator hbad) (hInt.add (hcountI.indicator htail))
    intro ω
    by_cases hb : ω ∈ bad
    · by_cases ht : ω ∈ tail
      · simpa [hb, ht] using hK
      · have hle : count ω ≤ K := le_of_not_gt ht
        simpa [hb, ht] using hle
    · by_cases ht : ω ∈ tail
      · simpa [hb, ht] using hcount₀ ω
      · simp [hb, ht]
  convert hBound using 1
  rw [integral_add hInt (hcountI.indicator htail), integral_indicator hbad, setIntegral_const,
    smul_eq_mul, mul_comm (μ.real bad) K]

/-- If each discarded marked vertex fails at least one of the specified
tests, its loss is bounded by the sum of the counts of test failures. -/
theorem terminalRetainedLoss_le_sum_failedTests {ι J : Type*} [DecidableEq ι]
    (original retained : Finset ι) (tests : Finset J) (failed : J → Finset ι)
    (hSubset : retained ⊆ original)
    (hCover : ∀ i ∈ original, i ∉ retained → ∃ j ∈ tests, i ∈ failed j) :
    (original.card : ℝ) - retained.card ≤ ∑ j ∈ tests, ((failed j).card : ℝ) := by
  classical
  have hss : original \ retained ⊆ tests.biUnion failed := by
    intro i hi
    obtain ⟨hio, hir⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_biUnion.mpr (hCover i hio hir)
  have hCard := (Finset.card_le_card hss).trans (Finset.card_biUnion_le (s := tests) (t := failed))
  rw [Finset.card_sdiff_of_subset hSubset] at hCard
  rw [← Nat.cast_sub (Finset.card_le_card hSubset), ← Nat.cast_sum]
  exact_mod_cast hCard

/-- The observed retained terminal mass differs from its target by at most
the original terminal count error, the marking error, and the losses from
eligibility, diameter, freezing and the positive expansion. -/
theorem integral_abs_terminalRetainedCount_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {longCount marked retained : Ω → ℝ}
    (hLong : Integrable longCount μ) (hMark : Integrable marked μ) (hRet : Integrable retained μ)
    {eligibility diameter freeze expansion : Ω → ℝ}
    (hE : Integrable eligibility μ) (hD : Integrable diameter μ)
    (hF : Integrable freeze μ) (hX : Integrable expansion μ)
    (hSub : retained ≤ᵐ[μ] marked)
    (hLoss : ∀ᵐ ω ∂μ, marked ω - retained ω ≤
      eligibility ω + diameter ω + freeze ω + expansion ω) (e : ℝ) :
    (∫ ω, |retained ω - e| ∂μ) ≤ (∫ ω, |longCount ω - e| ∂μ) +
      (∫ ω, |marked ω - longCount ω| ∂μ) + (∫ ω, eligibility ω ∂μ) +
      (∫ ω, diameter ω ∂μ) + (∫ ω, freeze ω ∂μ) + ∫ ω, expansion ω ∂μ := by
  have hLE : Integrable (fun ω ↦ |longCount ω - e|) μ := (hLong.sub (integrable_const e)).abs
  have hML : Integrable (fun ω ↦ |marked ω - longCount ω|) μ := (hMark.sub hLong).abs
  have hR : Integrable (fun ω ↦ |longCount ω - e| + |marked ω - longCount ω| +
      eligibility ω + diameter ω + freeze ω + expansion ω) μ :=
    ((((hLE.add hML).add hE).add hD).add hF).add hX
  calc
    _ ≤ ∫ ω, |longCount ω - e| + |marked ω - longCount ω| +
        eligibility ω + diameter ω + freeze ω + expansion ω ∂μ := by
      apply integral_mono_ae (hRet.sub (integrable_const e)).abs hR
      filter_upwards [hSub, hLoss] with ω hsub hloss
      have h := abs_sub_le (retained ω) (marked ω) e
      have h' := abs_sub_le (marked ω) (longCount ω) e
      rw [abs_of_nonpos (sub_nonpos.mpr hsub), neg_sub] at h
      change |retained ω - e| ≤ _
      linarith
    _ = _ := by
      have h₁ := integral_add hLE hML
      have h₂ := integral_add (hLE.add hML) hE
      have h₃ := integral_add ((hLE.add hML).add hE) hD
      have h₄ := integral_add (((hLE.add hML).add hE).add hD) hF
      have h₅ := integral_add ((((hLE.add hML).add hE).add hD).add hF) hX
      simp only [Pi.add_apply] at h₁ h₂ h₃ h₄ h₅
      rw [h₅, h₄, h₃, h₂, h₁]

end
end BoseEinstein.MarkedSegment
