import BoseEinstein.SparseFieldTimeCut
import BoseEinstein.SparseFieldPressureCanonical

/-!
# Static pressure and the cold conditional cut moment

For a repulsive field the inner indicator gives a lower bound on the
free-energy cost of the squared probe. Jensen's bound at the time cut
controls the normalization cost in the small-temperature limit.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere OAI.HardSphere.Wiener
open scoped Topology

noncomputable section

private theorem staticFieldHalfOccupation_mono (b : Box) {f g : Torus b.side → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x)
    (hg₁ : ∀ x, g x ≤ 1) (ω : ConfigurationPath b.particles b.side) :
    staticFieldHalfOccupation b f ω ≤ staticFieldHalfOccupation b g ω := by
  have hI (h : Torus b.side → ℝ) (hh : Measurable h) (h₀ : ∀ x, 0 ≤ h x) (h₁ : ∀ x, h x ≤ 1) :
      Integrable (fun u : Time ↦ ∑ i : Fin b.particles, h (ω u i)) := by
    have hm : Measurable (fun u : Time ↦ ∑ i : Fin b.particles, h (ω u i)) :=
      Finset.measurable_fun_sum _ (fun i _ ↦ hh.comp ((measurable_pi_apply i).comp ω.continuous.measurable))
    apply memLp_one_iff_integrable.mp
    refine MemLp.of_bound hm.aestronglyMeasurable b.particles (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ h₀ (ω u i))]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ h₁ (ω u i)))
  exact integral_mono (hI f hf hf₀ (fun x ↦ (hfg x).trans (hg₁ x)))
    (hI g hg (fun x ↦ (hf₀ x).trans (hfg x)) hg₁) (fun _ ↦ Finset.sum_le_sum fun _ _ ↦ hfg _)

/-- A stronger repulsive one-body field has a larger free-energy cost in the
physical closed-path ensemble. -/
theorem canonicalStaticFieldPressure_repulsive_antitone (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {f g : Torus b.side → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x)
    (hg₁ : ∀ x, g x ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    canonicalStaticFieldPressure b v T g (-s) ≤ canonicalStaticFieldPressure b v T f (-s) := by
  let μ := canonicalLoopMeasure b v T
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let A := canonicalStaticFieldOccupation b T f
  let B := canonicalStaticFieldOccupation b T g
  let t := -s / T.val
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) T.property.le
  have hAB (p : CanonicalLoopSample b) : A p ≤ B p := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add (staticFieldHalfOccupation_mono b hf hg hf₀ hfg hg₁ _)
      (staticFieldHalfOccupation_mono b hf hg hf₀ hfg hg₁ _)
  have hAbound : ∀ p, |A p| ≤ (b.particles : ℝ) * 1 :=
    abs_canonicalStaticFieldOccupation_le b T (fun x ↦ by rw [abs_of_nonneg (hf₀ x)]; exact (hfg x).trans (hg₁ x))
  have hBbound : ∀ p, |B p| ≤ (b.particles : ℝ) * 1 :=
    abs_canonicalStaticFieldOccupation_le b T (fun x ↦ by rw [abs_of_nonneg ((hf₀ x).trans (hfg x))]; exact hg₁ x)
  have hInt (C : CanonicalLoopSample b → ℝ) (hm : Measurable C)
      (hC : ∀ p, |C p| ≤ (b.particles : ℝ) * 1) : Integrable (fun p ↦ Real.exp (t * C p)) μ := by
    apply memLp_one_iff_integrable.mp
    refine MemLp.of_bound (hm.const_mul t).exp.aestronglyMeasurable
      (Real.exp (|t| * ((b.particles : ℝ) * 1))) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    calc
      t * C p ≤ |t * C p| := le_abs_self _
      _ = |t| * |C p| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC p) (abs_nonneg _)
  have hmA : Measurable A := measurable_canonicalStaticFieldOccupation b T hf
  have hmB : Measurable B := measurable_canonicalStaticFieldOccupation b T hg
  have hR : staticFieldPartitionRatio μ B t ≤ staticFieldPartitionRatio μ A t :=
    integral_mono (hInt B hmB hBbound) (hInt A hmA hAbound)
      (fun p ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hAB p) ht))
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (staticFieldPartitionRatio_pos μ hmB hBbound t) hR) T.property.le

/-- The inner probe controls the static energy barrier of the squared cutoff. -/
theorem coldProbe_repulsiveBarrier_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {η : Torus b.side → ℝ} (hm : Measurable η)
    {inner : Set (Torus b.side)} (hinnerMeas : MeasurableSet inner)
    (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hinner : ∀ x ∈ inner, η x = 1)
    {s barrier : ℝ} (hs : 0 ≤ s)
    (hBarrier : barrier ≤ -canonicalStaticFieldPressure b v T (inner.indicator fun _ ↦ 1) (-s)) :
    barrier ≤ -canonicalStaticFieldPressure b v T (fun x ↦ η x ^ 2) (-s) := by
  apply hBarrier.trans (neg_le_neg ?_)
  refine canonicalStaticFieldPressure_repulsive_antitone b v T hZ
    (measurable_const.indicator hinnerMeas) (hm.pow_const 2)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one)) ?_
    (fun x ↦ pow_le_one₀ (hη x).1 (hη x).2) hs
  intro x
  by_cases hx : x ∈ inner
  · simp [Set.indicator_of_mem hx, hinner x hx]
  · simpa only [Set.indicator_of_notMem hx, Pi.zero_apply] using sq_nonneg (η x)

/-- The conditional time-cut Laplace estimate with the entropic loss explicit
in temperature units. Here the energetic inputs are the static Gibbs
variational bound and the free-energy bound of the time-cut tilted state. -/
theorem canonicalColdCut_laplace_le (b : Box) (v : Interaction) (T : Temperature)
    (hZ : 0 < interactionPartitionFunction b v T) {η : Torus b.side → ℝ} (hm : Measurable η)
    (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    {barrier excess field gradientCost meanBound : ℝ} (hcost : 0 < field + gradientCost)
    (hTemp : T.val * meanBound ≤ barrier / 2) :
    let μ := canonicalCutLaw b v T
    let S := cutFieldSum b (fun x ↦ η x ^ 2)
    let Zcut := staticFieldPartitionRatio μ S (-1)
    let M := staticFieldTiltedMean μ S (-1)
    (∫ X, S X ∂μ) ≤ meanBound →
    barrier ≤ -canonicalStaticFieldPressure b v T (fun x ↦ η x ^ 2) (-field) →
    -canonicalStaticFieldPressure b v T (fun x ↦ η x ^ 2) (-field) ≤ excess + field * M →
    excess ≤ -T.val * Real.log Zcut + gradientCost * M →
    Zcut ≤ Real.exp (-(barrier / (2 * (field + gradientCost)))) := by
  intro μ S Zcut M hmean hbar hstatic htilt
  let _ : IsProbabilityMeasure (canonicalLoopMeasure b v T) := isProbabilityMeasure_canonicalLoopMeasure b v T hZ
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_canonicalCutConfiguration b).aemeasurable).2 inferInstance
  have hS : ∀ X, |S X| ≤ (b.particles : ℝ) := by
    intro X
    have hS₀ : 0 ≤ S X := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
    rw [abs_of_nonneg hS₀]
    calc
      _ ≤ ∑ _i : Fin b.particles, (1 : ℝ) := Finset.sum_le_sum
        (fun i _ ↦ pow_le_one₀ (hη (X i)).1 (hη (X i)).2)
      _ = _ := by simp
  have hmS : Measurable S := measurable_cutFieldSum b (hm.pow_const 2)
  obtain ⟨hjensen, hlog⟩ := staticFieldPartitionRatio_log_bounds μ hmS hS (-1)
  change (-1 : ℝ) * (∫ X, S X ∂μ) ≤ Real.log Zcut at hjensen
  change Real.log Zcut ≤ -1 * M at hlog
  have hloss : -T.val * Real.log Zcut ≤ T.val * meanBound := by
    have h := mul_le_mul_of_nonneg_left (show -Real.log Zcut ≤ meanBound by linarith) T.property.le
    simpa only [mul_neg, neg_mul] using h
  have hbarrier : barrier ≤ T.val * meanBound + (field + gradientCost) * M := by
    linarith only [hbar, hstatic, htilt, hloss]
  have hMl : barrier / (2 * (field + gradientCost)) ≤ M := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hcost)).mpr
    linarith only [hbarrier, hTemp]
  have hz : 0 < Zcut := staticFieldPartitionRatio_pos μ hmS hS (-1)
  rw [← Real.exp_log hz]
  exact Real.exp_le_exp.mpr (by linarith only [hlog, hMl])

/-- At fixed probe scales the thermal normalization cost is eventually less
than half of any fixed positive static barrier. -/
theorem eventually_coldProbe_thermalLoss_le {ι : Type*} {l : Filter ι}
    (T : ι → Temperature) (hT : Tendsto (fun i ↦ (T i).val) l (𝓝 0))
    (meanBound : ℝ) {barrier : ℝ} (hbarrier : 0 < barrier) :
    ∀ᶠ i in l, (T i).val * meanBound ≤ barrier / 2 := by
  have h := hT.mul_const meanBound
  rw [zero_mul] at h
  exact ((tendsto_order.1 h).2 (barrier / 2) (half_pos hbarrier)).mono (fun _ hi ↦ hi.le)

end
end BoseEinstein
