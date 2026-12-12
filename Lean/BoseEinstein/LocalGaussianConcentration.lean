import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian rotation and exponential moments

The rotational interpolation in Section 4.3 uses the conditional exponential
moment of a continuous linear functional of an independent standard Gaussian.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory
open scoped NNReal MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exponential moment of a linear functional of a standard Gaussian. -/
theorem integral_exp_stdGaussian_dual (D : StrongDual ℝ E) (t : ℝ) :
    (∫ y, Real.exp (t * D y) ∂stdGaussian E) = Real.exp (‖D‖ ^ 2 * t ^ 2 / 2) := by
  have hLaw : HasLaw D (gaussianReal 0 (‖D‖ ^ 2).toNNReal) (stdGaussian E) := by
    refine ⟨D.continuous.aemeasurable, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  change mgf D (stdGaussian E) t = _
  rw [mgf_gaussianReal hLaw]
  simp [Real.toNNReal_of_nonneg (sq_nonneg ‖D‖)]

/-- The linear Gaussian exponential moment is integrable for every real parameter. -/
theorem integrable_exp_stdGaussian_dual (D : StrongDual ℝ E) (t : ℝ) :
    Integrable (fun y ↦ Real.exp (t * D y)) (stdGaussian E) := by
  by_contra h
  have hZero := integral_undef h
  rw [integral_exp_stdGaussian_dual] at hZero
  exact (Real.exp_pos _).ne' hZero

/-- Rotation leaves the joint law of two independent standard Gaussians invariant. -/
theorem stdGaussian_prod_map_rotation (v : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map (ContinuousLinearMap.rotation v) =
      (stdGaussian E).prod (stdGaussian E) :=
  IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero
    integral_strongDual_stdGaussian v

/-- If the slope at the first Gaussian is uniformly bounded, its random
evaluation on the independent second Gaussian has a bounded exponential moment. -/
theorem integrable_and_integral_exp_stdGaussian_slope
    (D : E → StrongDual ℝ E) (hD : Continuous D) (L : ℝ≥0)
    (hL : ∀ x, ‖D x‖ ≤ L) (t : ℝ) :
    Integrable (fun p : E × E ↦ Real.exp (t * D p.1 p.2))
        ((stdGaussian E).prod (stdGaussian E)) ∧
      (∫ p : E × E, Real.exp (t * D p.1 p.2) ∂(stdGaussian E).prod (stdGaussian E)) ≤
        Real.exp ((L : ℝ) ^ 2 * t ^ 2 / 2) := by
  have hCont : Continuous (fun p : E × E ↦ Real.exp (t * D p.1 p.2)) := by fun_prop
  have hBound (x : E) :
      Real.exp (‖D x‖ ^ 2 * t ^ 2 / 2) ≤ Real.exp ((L : ℝ) ^ 2 * t ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    gcongr
    exact hL x
  have hInt : Integrable (fun p : E × E ↦ Real.exp (t * D p.1 p.2))
      ((stdGaussian E).prod (stdGaussian E)) := by
    apply (integrable_prod_iff hCont.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun x ↦ integrable_exp_stdGaussian_dual (D x) t, ?_⟩
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le, integral_exp_stdGaussian_dual]
    apply (integrable_const (Real.exp ((L : ℝ) ^ 2 * t ^ 2 / 2))).mono'
    · fun_prop
    · exact Filter.Eventually.of_forall fun x ↦
        (Real.norm_of_nonneg (Real.exp_pos _).le).symm ▸ hBound x
  refine ⟨hInt, ?_⟩
  rw [integral_prod _ hInt]
  simp_rw [integral_exp_stdGaussian_dual]
  simpa using
    (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x : E ↦ (Real.exp_pos (‖D x‖ ^ 2 * t ^ 2 / 2)).le)
      (integrable_const (Real.exp ((L : ℝ) ^ 2 * t ^ 2 / 2)))
      (Filter.Eventually.of_forall hBound) :
        (∫ x : E, Real.exp (‖D x‖ ^ 2 * t ^ 2 / 2) ∂stdGaussian E) ≤
          ∫ _ : E, Real.exp ((L : ℝ) ^ 2 * t ^ 2 / 2) ∂stdGaussian E)

private noncomputable def gaussianSlope (D : E → StrongDual ℝ E) (v : ℝ) (p : E × E) : ℝ :=
  D ((ContinuousLinearMap.rotation v p).1) ((ContinuousLinearMap.rotation v p).2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_gaussianSlope (D : E → StrongDual ℝ E) (hD : Continuous D) :
    Continuous (fun q : ℝ × (E × E) ↦ gaussianSlope D q.1 q.2) := by
  unfold gaussianSlope
  simp only [ContinuousLinearMap.rotation_apply]
  fun_prop

private theorem integrable_and_integral_exp_gaussianSlope
    (D : E → StrongDual ℝ E) (hD : Continuous D) (L : ℝ≥0)
    (hL : ∀ x, ‖D x‖ ≤ L) (t v : ℝ) :
    Integrable (fun p : E × E ↦ Real.exp (t * gaussianSlope D v p))
        ((stdGaussian E).prod (stdGaussian E)) ∧
      (∫ p : E × E, Real.exp (t * gaussianSlope D v p)
        ∂(stdGaussian E).prod (stdGaussian E)) ≤ Real.exp ((L : ℝ) ^ 2 * t ^ 2 / 2) := by
  let R : (E × E) →L[ℝ] E × E := ContinuousLinearMap.rotation v
  let g (p : E × E) := Real.exp (t * D p.1 p.2)
  change Integrable (g ∘ R) _ ∧ (∫ p, g (R p) ∂_) ≤ _
  have hCont : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨hInt, hBound⟩ := integrable_and_integral_exp_stdGaussian_slope D hD L hL t
  have hMap := stdGaussian_prod_map_rotation (E := E) v
  have hIntMap : Integrable g (((stdGaussian E).prod (stdGaussian E)).map R) := by
    rw [show R = ContinuousLinearMap.rotation v from rfl, hMap]
    exact hInt
  refine ⟨hIntMap.comp_aemeasurable R.continuous.aemeasurable, ?_⟩
  rw [← integral_map R.continuous.aemeasurable hCont.aestronglyMeasurable, hMap]
  exact hBound

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
set_option maxHeartbeats 1000000 in
private theorem integral_gaussianSlope_eq_sub
    {F : E → ℝ} (hF : ContDiff ℝ 1 F) (p : E × E) :
    (∫ v in (0 : ℝ)..(Real.pi / 2), gaussianSlope (fderiv ℝ F) v p) =
      F p.2 - F p.1 := by
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hContPair : Continuous (fun q : ℝ × (E × E) ↦ gaussianSlope (fderiv ℝ F) q.1 q.2) :=
    continuous_gaussianSlope _ hD
  have hParam : Continuous (fun v : ℝ ↦ (v, p)) := continuous_id.prodMk continuous_const
  have hCont : Continuous (fun v : ℝ ↦ gaussianSlope (fderiv ℝ F) v p) := by
    simpa only [Function.comp_def] using hContPair.comp hParam
  have hDeriv (v : ℝ) :
      HasDerivAt (fun w ↦ (ContinuousLinearMap.rotation w p).1)
        ((ContinuousLinearMap.rotation v p).2) v := by
    simpa only [ContinuousLinearMap.rotation_apply, neg_smul, sub_eq_add_neg, Pi.add_def] using
      (((Real.hasDerivAt_cos v).smul_const p.1).add
        ((Real.hasDerivAt_sin v).smul_const p.2))
  have hComp (v : ℝ) :
      HasDerivAt (fun w ↦ F (ContinuousLinearMap.rotation w p).1)
        (gaussianSlope (fderiv ℝ F) v p) v := by
    have hOuter := (hF.differentiable (by simp) (ContinuousLinearMap.rotation v p).1).hasFDerivAt
    exact hOuter.comp_hasDerivAt v (hDeriv v)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hComp v)
    (hCont.intervalIntegrable _ _)]
  simp [ContinuousLinearMap.rotation_apply]

set_option maxHeartbeats 1500000 in
private theorem integrable_and_integral_exp_gaussian_difference
    {F : E → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ≥0} (hL : LipschitzWith L F) (t : ℝ) :
    Integrable (fun p : E × E ↦ Real.exp (t * (F p.2 - F p.1)))
        ((stdGaussian E).prod (stdGaussian E)) ∧
      (∫ p : E × E, Real.exp (t * (F p.2 - F p.1))
        ∂(stdGaussian E).prod (stdGaussian E)) ≤ Real.exp (Real.pi ^ 2 * t ^ 2 * L ^ 2 / 8) := by
  let b : ℝ := Real.pi / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let I : Set ℝ := Set.Ioc 0 b
  let m := volume.restrict I
  let μ := (stdGaussian E).prod (stdGaussian E)
  let A (q : ℝ × (E × E)) := Real.exp ((b * t) * gaussianSlope (fderiv ℝ F) q.1 q.2)
  let C := Real.exp ((L : ℝ) ^ 2 * (b * t) ^ 2 / 2)
  have hm : volume.real I = b := by
    simp [I, Real.volume_real_Ioc_of_le hb.le]
  have hmFin : volume I ≠ ⊤ := by simp [I]
  have hmZero : volume I ≠ 0 := by simp [I, hb]
  have : IsFiniteMeasure m := ⟨by simpa [m] using hmFin.lt_top⟩
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hDNorm (x : E) : ‖fderiv ℝ F x‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hL
  have hSlopeCont : Continuous
      (fun q : ℝ × (E × E) ↦ gaussianSlope (fderiv ℝ F) q.1 q.2) :=
    continuous_gaussianSlope _ hD
  have hACont : Continuous A := by
    exact Real.continuous_exp.comp (continuous_const.mul hSlopeCont)
  have hPos (q : ℝ × (E × E)) : 0 ≤ A q := (Real.exp_pos _).le
  have hMoment (v : ℝ) :
      Integrable (fun p ↦ A (v, p)) μ ∧ (∫ p, A (v, p) ∂μ) ≤ C :=
    integrable_and_integral_exp_gaussianSlope _ hD L hDNorm (b * t) v
  have hAI : Integrable A (m.prod μ) := by
    apply (integrable_prod_iff hACont.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun v ↦ (hMoment v).1, ?_⟩
    refine (integrable_const C).mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
    · exact hACont.aestronglyMeasurable.norm.integral_prod_right'
    · simp_rw [Real.norm_of_nonneg (hPos _)]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ hPos _)]
      exact (hMoment v).2
  have hJensen (p : E × E) :
      Real.exp (t * (F p.2 - F p.1)) ≤ b⁻¹ * ∫ v, A (v, p) ∂m := by
    let G (v : ℝ) := (b * t) * gaussianSlope (fderiv ℝ F) v p
    have hParam : Continuous (fun v : ℝ ↦ (v, p)) := continuous_id.prodMk continuous_const
    have hG : Continuous G := by
      have hSlope : Continuous (fun v ↦ gaussianSlope (fderiv ℝ F) v p) := by
        simpa only [Function.comp_def] using hSlopeCont.comp hParam
      exact (continuous_const (y := b * t)).mul hSlope
    have hE : Continuous (Real.exp ∘ G) := Real.continuous_exp.comp hG
    have hAvg := ConvexOn.map_set_average_le convexOn_exp Real.continuous_exp.continuousOn
      isClosed_univ hmZero hmFin (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
      ((hG.intervalIntegrable 0 b).1 : IntegrableOn G I)
      ((hE.intervalIntegrable 0 b).1 : IntegrableOn (Real.exp ∘ G) I)
    rw [setAverage_eq, setAverage_eq, hm, smul_eq_mul, smul_eq_mul] at hAvg
    have hInt : (∫ v in I, G v) = (b * t) * (F p.2 - F p.1) := by
      rw [show G = (fun v ↦ (b * t) * gaussianSlope (fderiv ℝ F) v p) from rfl,
        integral_const_mul, ← intervalIntegral.integral_of_le hb.le,
        integral_gaussianSlope_eq_sub hF p]
    have hCancel : b⁻¹ * (b * t * (F p.2 - F p.1)) = t * (F p.2 - F p.1) := by
      field_simp [hb.ne']
    rw [hInt, hCancel] at hAvg
    exact hAvg
  have hDom : Integrable (fun p ↦ b⁻¹ * ∫ v, A (v, p) ∂m) μ :=
    hAI.integral_prod_right.const_mul _
  have hDiffInt : Integrable (fun p : E × E ↦ Real.exp (t * (F p.2 - F p.1))) μ :=
    hDom.mono' (by fun_prop)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hJensen p)
  refine ⟨hDiffInt, ?_⟩
  change (∫ p, Real.exp (t * (F p.2 - F p.1)) ∂μ) ≤ _
  calc
    _ ≤ ∫ p, b⁻¹ * (∫ v, A (v, p) ∂m) ∂μ :=
      integral_mono_ae hDiffInt hDom (Filter.Eventually.of_forall hJensen)
    _ = b⁻¹ * ∫ v, ∫ p, A (v, p) ∂μ ∂m := by
      rw [integral_const_mul, ← integral_prod_symm A hAI, integral_prod A hAI]
    _ ≤ b⁻¹ * (∫ _ : ℝ, C ∂m) := by
      exact mul_le_mul_of_nonneg_left
        (integral_mono_ae hAI.integral_prod_left (integrable_const C)
          (Filter.Eventually.of_forall fun v ↦ (hMoment v).2)) (inv_nonneg.mpr hb.le)
    _ = Real.exp (Real.pi ^ 2 * t ^ 2 * L ^ 2 / 8) := by
      rw [integral_const, show m.real Set.univ = b by simpa [m, MeasureTheory.measureReal_def] using hm,
        smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
      apply congrArg Real.exp
      dsimp [b]
      ring

/-- Every real Lipschitz observable is integrable against the standard Gaussian. -/
theorem integrable_lipschitz_stdGaussian {F : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L F) :
    Integrable F (stdGaussian E) := by
  have hDom : Integrable (fun x ↦ (L : ℝ) * ‖x‖ + ‖F 0‖) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.const_mul _ |>.add (integrable_const _)
  refine hDom.mono' hL.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx := hL.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right, ← Real.norm_eq_abs] at hx
  calc
    ‖F x‖ = ‖(F x - F 0) + F 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖F x - F 0‖ + ‖F 0‖ := norm_add_le _ _
    _ ≤ _ := by gcongr

/-- The Maurey–Pisier bound for a continuously differentiable Lipschitz observable
of a finite-dimensional standard Gaussian. -/
theorem integrable_and_integral_exp_centered_stdGaussian
    {F : E → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ≥0} (hL : LipschitzWith L F) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * (F x - ∫ y, F y ∂stdGaussian E))) (stdGaussian E) ∧
      (∫ x, Real.exp (t * (F x - ∫ y, F y ∂stdGaussian E)) ∂stdGaussian E) ≤
        Real.exp (Real.pi ^ 2 * t ^ 2 * L ^ 2 / 8) := by
  let γ := stdGaussian E
  let H (p : E × E) := Real.exp (t * (F p.1 - F p.2))
  have hH (p : E × E) : Real.exp (-t * (F p.2 - F p.1)) = H p := by
    change Real.exp (-t * (F p.2 - F p.1)) = Real.exp (t * (F p.1 - F p.2))
    congr 1
    ring
  have hDifference := integrable_and_integral_exp_gaussian_difference hF hL (-t)
  simp_rw [hH, neg_sq] at hDifference
  obtain ⟨hHint, hHBound⟩ := hDifference
  have hFint : Integrable F γ := integrable_lipschitz_stdGaussian hL
  have hJensen :
      ∀ᵐ x ∂γ, Real.exp (t * (F x - ∫ y, F y ∂γ)) ≤ ∫ y, H (x, y) ∂γ := by
    filter_upwards [hHint.prod_right_ae] with x hx
    have hIntSub := (integrable_const (F x)).sub hFint
    have hMean : (∫ y, t * (F x - F y) ∂γ) = t * (F x - ∫ y, F y ∂γ) := by
      rw [integral_const_mul, integral_sub (integrable_const _) hFint]
      simp
    rw [← hMean]
    exact ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
      (hIntSub.const_mul t) hx
  have hCenterInt : Integrable (fun x ↦ Real.exp (t * (F x - ∫ y, F y ∂γ))) γ :=
    hHint.integral_prod_left.mono' (by fun_prop) (by
      simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hJensen)
  refine ⟨hCenterInt, ?_⟩
  exact (integral_mono_ae hCenterInt hHint.integral_prod_left hJensen).trans
    ((integral_prod H hHint).ge.trans hHBound)

/-- The centered log moment bound in Section 4.3. -/
theorem log_integral_exp_centered_stdGaussian_le
    {F : E → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ≥0} (hL : LipschitzWith L F) (t : ℝ) :
    Real.log (∫ x, Real.exp (t * (F x - ∫ y, F y ∂stdGaussian E)) ∂stdGaussian E) ≤
      Real.pi ^ 2 * t ^ 2 * L ^ 2 / 8 := by
  obtain ⟨_, hBound⟩ := integrable_and_integral_exp_centered_stdGaussian hF hL t
  let M := ∫ x, Real.exp (t * (F x - ∫ y, F y ∂stdGaussian E)) ∂stdGaussian E
  change Real.log M ≤ _
  rcases eq_or_lt_of_le (show 0 ≤ M from integral_nonneg fun _ ↦ (Real.exp_pos _).le) with h | h
  · rw [← h, Real.log_zero]
    positivity
  · exact (Real.log_le_iff_le_exp h).mpr hBound

/-- A linear change of Gaussian coordinates multiplies the Lipschitz constant
by the operator norm of the change of coordinates. -/
theorem integral_exp_centered_map_stdGaussian_le
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    (A : E →L[ℝ] G) {F : G → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L F) (t : ℝ) :
    (∫ x, Real.exp (t * (F x - ∫ y, F y ∂(stdGaussian E).map A)) ∂(stdGaussian E).map A) ≤
      Real.exp (Real.pi ^ 2 * t ^ 2 * (L * ‖A‖) ^ 2 / 8) := by
  have hFC : Continuous F := hF.continuous
  rw [integral_map A.continuous.aemeasurable (by fun_prop),
    integral_map A.continuous.aemeasurable hFC.aestronglyMeasurable]
  have hComp : ContDiff ℝ 1 (F ∘ A) := hF.comp A.contDiff
  have hCompL : LipschitzWith (L * ‖A‖₊) (F ∘ A) := hL.comp A.lipschitzWith
  simpa only [Function.comp_apply, NNReal.coe_mul, coe_nnnorm] using
    (integrable_and_integral_exp_centered_stdGaussian hComp hCompL t).2

end BoseEinstein
