import BoseEinstein.IdealAnnulusDirichletSines
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth boundary collars for the Dirichlet waves

The boundary collars suppress both endpoints. The sine wave vanishes
linearly at those endpoints, which compensates for the inverse-width
bound on the derivative of a collar.
-/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A collar of width at least `ε` on both ends of the cell interval. -/
def dirichletIntervalCollar (L : SideLength) (ε x : ℝ) : ℝ :=
  Real.smoothTransition (x / ε - 1) * Real.smoothTransition ((L.val - x) / ε - 1)

/-- A sine wave cut off smoothly before both ends of the cell interval. -/
def dirichletSineTrial (L : SideLength) (k : ℤ) (ε x : ℝ) : ℝ :=
  dirichletIntervalCollar L ε x * dirichletSineWave L k x

theorem dirichletIntervalCollar_nonneg (L : SideLength) (ε x : ℝ) :
    0 ≤ dirichletIntervalCollar L ε x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem dirichletIntervalCollar_le_one (L : SideLength) (ε x : ℝ) :
    dirichletIntervalCollar L ε x ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem contDiff_dirichletSineTrial (L : SideLength) (k : ℤ) (ε : ℝ) :
    ContDiff ℝ smoothOrder (dirichletSineTrial L k ε) := by
  unfold dirichletSineTrial dirichletIntervalCollar dirichletSineWave
  exact ((Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (((contDiff_const.sub contDiff_id).div_const _).sub contDiff_const))).mul
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- The topological support of the cutoff sine wave stays in the closed
interval after removing a strip of width `ε` at each end. -/
theorem tsupport_dirichletSineTrial_subset (L : SideLength) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    tsupport (dirichletSineTrial L k ε) ⊆ Icc ε (L.val - ε) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change dirichletSineTrial L k ε x ≠ 0 at hx
  constructor
  · by_contra! h
    have hz : x / ε - 1 ≤ 0 := sub_nonpos.2 ((div_le_iff₀ hε).2 (by simpa only [one_mul] using h.le))
    exact hx (by simp only [dirichletSineTrial, dirichletIntervalCollar,
      Real.smoothTransition.zero_of_nonpos hz, zero_mul])
  · by_contra! h
    have hz : (L.val - x) / ε - 1 ≤ 0 := sub_nonpos.2 ((div_le_iff₀ hε).2 (by linarith))
    exact hx (by simp only [dirichletSineTrial, dirichletIntervalCollar,
      Real.smoothTransition.zero_of_nonpos hz, mul_zero, zero_mul])

theorem hasCompactSupport_dirichletSineTrial (L : SideLength) (k : ℤ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (dirichletSineTrial L k ε) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_dirichletSineTrial_subset L k hε)

theorem dirichletIntervalCollar_eq_one (L : SideLength) {ε x : ℝ} (hε : 0 < ε)
    (hx : 2 * ε ≤ x) (hx' : x ≤ L.val - 2 * ε) :
    dirichletIntervalCollar L ε x = 1 := by
  have h₁ : 1 ≤ x / ε - 1 := by linarith [(le_div_iff₀ hε).2 hx]
  have h₂ : 1 ≤ (L.val - x) / ε - 1 := by
    have h₂' := (le_div_iff₀ hε).2 (show 2 * ε ≤ L.val - x by linarith)
    linarith
  simp only [dirichletIntervalCollar, Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.one_of_one_le h₂, one_mul]

private theorem deriv_smoothTransition_zero_of_lt {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hx] with _ hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rw [h.deriv_eq, deriv_const]

private theorem deriv_smoothTransition_zero_of_gt {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
    filter_upwards [Ioi_mem_nhds hx] with _ hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rw [h.deriv_eq, deriv_const]

private theorem exists_abs_deriv_smoothTransition_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hC : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨C, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hC.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (by simpa only [Real.norm_eq_abs] using hB x hx :
      |deriv Real.smoothTransition x| ≤ C).trans (le_max_left _ _)
  · have hzero : deriv Real.smoothTransition x = 0 := by
      by_cases h₀ : x < 0
      · exact deriv_smoothTransition_zero_of_lt h₀
      · exact deriv_smoothTransition_zero_of_gt (lt_of_not_ge fun h ↦ hx ⟨le_of_not_gt h₀, h⟩)
    rw [hzero, abs_zero]
    exact le_max_right _ _

private theorem deriv_dirichletIntervalCollar (L : SideLength) (ε x : ℝ) :
    deriv (dirichletIntervalCollar L ε) x =
      (deriv Real.smoothTransition (x / ε - 1) * ε⁻¹) * Real.smoothTransition ((L.val - x) / ε - 1) +
      Real.smoothTransition (x / ε - 1) * (deriv Real.smoothTransition ((L.val - x) / ε - 1) * (-ε⁻¹)) := by
  have hL : HasDerivAt (fun y ↦ y / ε - 1) ε⁻¹ x := by
    simpa only [one_div, id_eq] using (((hasDerivAt_id x).div_const ε).sub_const 1)
  have hR : HasDerivAt (fun y ↦ (L.val - y) / ε - 1) (-ε⁻¹) x := by
    simpa only [neg_div, one_div, id_eq] using ((((hasDerivAt_id x).const_sub L.val).div_const ε).sub_const 1)
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  exact (((hd _).hasDerivAt.comp x hL).mul ((hd _).hasDerivAt.comp x hR)).deriv

private theorem abs_scaledTransition_deriv_mul_le {C A ε z y : ℝ} (hC : 0 ≤ C)
    (hD : ∀ x, |deriv Real.smoothTransition x| ≤ C) (hε : 0 < ε) (hA : 0 ≤ A)
    (hy : |y| ≤ A * |z|) :
    |deriv Real.smoothTransition (z / ε - 1) * ε⁻¹ * y| ≤ 2 * A * C := by
  by_cases hzero : deriv Real.smoothTransition (z / ε - 1) = 0
  · rw [hzero, zero_mul, zero_mul, abs_zero]
    positivity
  have h₀ : 0 ≤ z / ε - 1 := le_of_not_gt fun h ↦ hzero (deriv_smoothTransition_zero_of_lt h)
  have h₁ : z / ε - 1 ≤ 1 := le_of_not_gt fun h ↦ hzero (deriv_smoothTransition_zero_of_gt h)
  have hεz : ε ≤ z := by
    simpa only [one_mul] using (le_div_iff₀ hε).1 (show 1 ≤ z / ε by linarith)
  have hz₀ : 0 ≤ z := hε.le.trans hεz
  have hz₁ : z ≤ 2 * ε := (div_le_iff₀ hε).1 (by linarith)
  have hy' : |y| ≤ A * (2 * ε) := by
    rw [abs_of_nonneg hz₀] at hy
    exact hy.trans (mul_le_mul_of_nonneg_left hz₁ hA)
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hε)]
  calc
    _ ≤ (C * ε⁻¹) * (A * (2 * ε)) := mul_le_mul
      (mul_le_mul_of_nonneg_right (hD _) (inv_nonneg.2 hε.le)) hy' (abs_nonneg _) (by positivity)
    _ = _ := by field_simp [hε.ne']

/-- The derivative of the cutoff sine wave has a bound independent of
the positive collar width. -/
theorem exists_norm_deriv_dirichletSineTrial_le (L : SideLength) (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > (0 : ℝ), ∀ x, ‖deriv (dirichletSineTrial L k ε) x‖ ≤ C := by
  obtain ⟨D, hD, hDb⟩ := exists_abs_deriv_smoothTransition_le
  let A := Real.sqrt (2 / L.val) * |dirichletFrequency L k|
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  refine ⟨2 * A * D + 2 * A * D + A, by positivity, fun ε hε x ↦ ?_⟩
  have hcont : ContDiff ℝ smoothOrder (dirichletIntervalCollar L ε) :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (((contDiff_const.sub contDiff_id).div_const _).sub contDiff_const))
  have hdiff := hcont.differentiable (by simp)
  have hMul : deriv (dirichletSineTrial L k ε) x =
      deriv (dirichletIntervalCollar L ε) x * dirichletSineWave L k x +
        dirichletIntervalCollar L ε x * deriv (dirichletSineWave L k) x :=
    ((hdiff x).hasDerivAt.mul (hasDerivAt_dirichletSineWave L k x).differentiableAt.hasDerivAt).deriv
  rw [hMul, deriv_dirichletIntervalCollar]
  let y := dirichletSineWave L k x
  let a := Real.smoothTransition (x / ε - 1)
  let b := Real.smoothTransition ((L.val - x) / ε - 1)
  let p := deriv Real.smoothTransition (x / ε - 1) * ε⁻¹
  let q := deriv Real.smoothTransition ((L.val - x) / ε - 1) * ε⁻¹
  have hp : |p * y| ≤ 2 * A * D := abs_scaledTransition_deriv_mul_le hD hDb hε hA
    (by simpa only [sub_zero, y, A] using abs_dirichletSineWave_le_of_endpoint L k x 0 (.inl rfl))
  have hq : |q * y| ≤ 2 * A * D := abs_scaledTransition_deriv_mul_le hD hDb hε hA
    (by rw [abs_sub_comm (L.val) x]; exact abs_dirichletSineWave_le_of_endpoint L k x L.val (.inr rfl))
  have ha₀ : 0 ≤ a := Real.smoothTransition.nonneg _
  have hb₀ : 0 ≤ b := Real.smoothTransition.nonneg _
  have hb₁ : b ≤ 1 := Real.smoothTransition.le_one _
  have ha₁ : a ≤ 1 := Real.smoothTransition.le_one _
  have hsum : ‖((p * b) + a * (-q)) * y‖ ≤ 2 * A * D + 2 * A * D := by
    rw [show ((p * b) + a * (-q)) * y = b * (p * y) + -(a * (q * y)) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) hb₁).trans hp
    · rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha₁).trans hq
  change ‖((p * b) + a * (deriv Real.smoothTransition ((L.val - x) / ε - 1) * (-ε⁻¹))) * y +
    dirichletIntervalCollar L ε x * deriv (dirichletSineWave L k) x‖ ≤ _
  rw [show deriv Real.smoothTransition ((L.val - x) / ε - 1) * (-ε⁻¹) = -q by dsimp only [q]; ring]
  refine (norm_add_le _ _).trans (add_le_add hsum ?_)
  rw [norm_mul, Real.norm_of_nonneg (dirichletIntervalCollar_nonneg L ε x)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (dirichletIntervalCollar_le_one L ε x)).trans
    (norm_deriv_dirichletSineWave_le L k x)

/-- At every interior point, both the cutoff wave and its derivative
agree with the ideal wave for all sufficiently small collars. -/
theorem eventuallyEq_dirichletSineTrial_at_interior (L : SideLength) (k : ℤ)
    {x : ℝ} (hx : x ∈ Ioo 0 L.val) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, dirichletSineTrial L k ε =ᶠ[𝓝 x] dirichletSineWave L k := by
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (gt_mem_nhds (half_pos hx.1)).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (half_pos (sub_pos.2 hx.2))).filter_mono nhdsWithin_le_nhds] with ε hε h₁ h₂
  have hopen : Ioo (2 * ε) (L.val - 2 * ε) ∈ 𝓝 x :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hopen] with y hy
  rw [dirichletSineTrial, dirichletIntervalCollar_eq_one L hε hy.1.le hy.2.le, one_mul]

private theorem tendsto_integral_sqError_of_eventuallyEq {ι X E : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ι → X → E} {g : X → E} {C : ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hg : AEStronglyMeasurable g μ)
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x - g x‖ ≤ C)
    (heq : ∀ᵐ x ∂μ, ∀ᶠ i in l, f i x = g x) :
    Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ^ 2 ∂μ) l (𝓝 0) := by
  have hmeas (i : ι) : AEStronglyMeasurable (fun x ↦ ‖f i x - g x‖ ^ 2) μ :=
    (continuous_id.pow 2).comp_aestronglyMeasurable ((hf i).sub hg).norm
  have hdom : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖‖f i x - g x‖ ^ 2‖ ≤ C ^ 2 := by
    filter_upwards [hbound] with i hi
    filter_upwards [hi] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ ‖f i x - g x‖ ^ 2) l (𝓝 (0 : ℝ)) := by
    filter_upwards [heq] with x hx
    refine tendsto_const_nhds.congr' (hx.mono fun i hi ↦ ?_)
    simp only [hi, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun _ : X ↦ C ^ 2) (Eventually.of_forall hmeas) hdom (integrable_const _) hlim

/-- The collar can be removed in the squared derivative norm on the cell. -/
theorem tendsto_dirichletSineTrial_deriv_error (L : SideLength) (k : ℤ) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioo 0 L.val,
      ‖deriv (dirichletSineTrial L k ε) x - deriv (dirichletSineWave L k) x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 L.val)
  let _ : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hg : Continuous (deriv (dirichletSineWave L k)) := by
    rw [funext (deriv_dirichletSineWave L k)]
    fun_prop
  obtain ⟨C, _, hC⟩ := exists_norm_deriv_dirichletSineTrial_le L k
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ x ∂μ,
      ‖deriv (dirichletSineTrial L k ε) x - deriv (dirichletSineWave L k) x‖ ≤
        C + Real.sqrt (2 / L.val) * |dirichletFrequency L k| := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    exact Eventually.of_forall fun x ↦ (norm_sub_le _ _).trans
      (add_le_add (hC ε hε x) (norm_deriv_dirichletSineWave_le L k x))
  have heq : ∀ᵐ x ∂μ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      deriv (dirichletSineTrial L k ε) x = deriv (dirichletSineWave L k) x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    exact (eventuallyEq_dirichletSineTrial_at_interior L k hx).mono fun _ h ↦ h.deriv_eq
  exact tendsto_integral_sqError_of_eventuallyEq
    (fun ε ↦ ((contDiff_dirichletSineTrial L k ε).continuous_deriv (by simp)).aestronglyMeasurable)
    hg.aestronglyMeasurable hbound heq

/-- The collar can be removed in the squared wavefunction norm on the cell. -/
theorem tendsto_dirichletSineTrial_error (L : SideLength) (k : ℤ) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Ioo 0 L.val, ‖dirichletSineTrial L k ε x - dirichletSineWave L k x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 L.val)
  let _ : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hw (x : ℝ) : ‖dirichletSineWave L k x‖ ≤ Real.sqrt (2 / L.val) := by
    rw [dirichletSineWave, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ x ∂μ,
      ‖dirichletSineTrial L k ε x - dirichletSineWave L k x‖ ≤ Real.sqrt (2 / L.val) + Real.sqrt (2 / L.val) :=
    Eventually.of_forall fun ε ↦ Eventually.of_forall fun x ↦ (norm_sub_le _ _).trans (add_le_add (by
      rw [dirichletSineTrial, norm_mul, Real.norm_of_nonneg (dirichletIntervalCollar_nonneg L ε x)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (dirichletIntervalCollar_le_one L ε x)).trans (hw x)) (hw x))
  have heq : ∀ᵐ x ∂μ, ∀ᶠ ε : ℝ in 𝓝[>] 0, dirichletSineTrial L k ε x = dirichletSineWave L k x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    exact (eventuallyEq_dirichletSineTrial_at_interior L k hx).mono fun _ h ↦ h.eq_of_nhds
  have hg : Continuous (dirichletSineWave L k) := by unfold dirichletSineWave; fun_prop
  exact tendsto_integral_sqError_of_eventuallyEq
    (fun ε ↦ (contDiff_dirichletSineTrial L k ε).continuous.aestronglyMeasurable)
    hg.aestronglyMeasurable hbound heq

end
end BoseEinstein
