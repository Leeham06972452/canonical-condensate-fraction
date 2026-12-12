import BoseEinstein.LocalGaussianConcentration
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Gaussian concentration for Lipschitz observables

Convolution with a normalized smooth bump preserves the Lipschitz constant.
Uniform approximation then extends the rotation argument without a differentiability
hypothesis on the observable.
-/

namespace BoseEinstein

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1000000 in
private theorem exists_smooth_lipschitz_approximation
    {F : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : E → ℝ, ContDiff ℝ 1 G ∧ LipschitzWith L G ∧
      ∀ x, dist (G x) (F x) ≤ (L : ℝ) * δ := by
  let φ : ContDiffBump (0 : E) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let m : Measure E := Measure.addHaar
  let ψ := φ.normed m
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let G := ψ ⋆[B, m] F
  have hF := hL.continuous
  have hψ : Continuous ψ := (φ.contDiff_normed (n := 1)).continuous
  have hφ : HasCompactSupport ψ := φ.hasCompactSupport_normed
  have hψOne : (∫ a, ψ a ∂m) = 1 := φ.integral_normed
  have hψPos (a : E) : 0 ≤ ψ a := φ.nonneg_normed a
  have hψInt : Integrable ψ m := by
    by_contra h
    rw [integral_undef h] at hψOne
    norm_num at hψOne
  refine ⟨G, hφ.contDiff_convolution_left _ φ.contDiff_normed hF.locallyIntegrable, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hInt (z : E) : Integrable (fun a ↦ ψ a * F (z - a)) m :=
      hφ.convolutionExists_left_of_continuous_right B hψ.locallyIntegrable hF z
    change |(∫ a, ψ a * F (x - a) ∂m) - (∫ a, ψ a * F (y - a) ∂m)| ≤ _
    rw [← integral_sub (hInt x) (hInt y), ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ a, ‖ψ a * F (x - a) - ψ a * F (y - a)‖ ∂m :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ a, ψ a * ((L : ℝ) * dist x y) ∂m := by
        refine integral_mono ((hInt x).sub (hInt y)).norm (hψInt.mul_const _) ?_
        intro a
        change ‖ψ a * F (x - a) - ψ a * F (y - a)‖ ≤ ψ a * ((L : ℝ) * dist x y)
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψPos a)]
        apply mul_le_mul_of_nonneg_left _ (hψPos a)
        simpa only [← Real.dist_eq, dist_sub_right] using hL.dist_le_mul (x - a) (y - a)
      _ = (L : ℝ) * dist x y := by
        rw [integral_mul_const, hψOne, one_mul]
  · intro x
    refine φ.dist_normed_convolution_le hF.aestronglyMeasurable (fun y hy ↦ ?_)
    exact (hL.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy.le L.coe_nonneg)

set_option maxHeartbeats 1000000 in
/-- The Maurey–Pisier bound for every Lipschitz observable of a finite-dimensional
standard Gaussian. -/
theorem integrable_and_integral_exp_centered_lipschitz_stdGaussian
    {F : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L F) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * (F x - ∫ y, F y ∂stdGaussian E))) (stdGaussian E) ∧
      (∫ x, Real.exp (t * (F x - ∫ y, F y ∂stdGaussian E)) ∂stdGaussian E) ≤
        Real.exp (Real.pi ^ 2 * t ^ 2 * L ^ 2 / 8) := by
  let γ := stdGaussian E
  let H (f : E → ℝ) (x : E) := Real.exp (t * (f x - ∫ y, f y ∂γ))
  let C := Real.exp (Real.pi ^ 2 * t ^ 2 * L ^ 2 / 8)
  have hFI : Integrable F γ := integrable_lipschitz_stdGaussian hL
  have hFC := hL.continuous
  have hApproximant (δ : ℝ) (hδ : 0 < δ) :
      Integrable (H F) γ ∧ (∫ x, H F x ∂γ) ≤ Real.exp (|t| * (2 * L * δ)) * C := by
    obtain ⟨G, hGC, hGL, hClose⟩ := exists_smooth_lipschitz_approximation hL hδ
    have hGI : Integrable G γ := integrable_lipschitz_stdGaussian hGL
    have hCloseNorm (x : E) : |F x - G x| ≤ (L : ℝ) * δ := by
      simpa only [dist_comm (G x) (F x), Real.dist_eq] using hClose x
    have hMean : |(∫ y, F y ∂γ) - (∫ y, G y ∂γ)| ≤ (L : ℝ) * δ := by
      rw [← integral_sub hFI hGI, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      simpa using
        (integral_mono (hFI.sub hGI).norm (integrable_const ((L : ℝ) * δ))
          (fun x ↦ by simpa only [Real.norm_eq_abs] using hCloseNorm x) :
          (∫ x, ‖F x - G x‖ ∂γ) ≤ ∫ _ : E, (L : ℝ) * δ ∂γ)
    let f (x : E) := F x - ∫ y, F y ∂γ
    let g (x : E) := G x - ∫ y, G y ∂γ
    have hDiff (x : E) : |f x - g x| ≤ 2 * L * δ := by
      change |(F x - ∫ y, F y ∂γ) - (G x - ∫ y, G y ∂γ)| ≤ _
      rw [sub_sub_sub_comm]
      have hTri := abs_sub_le (F x - G x) 0 ((∫ y, F y ∂γ) - ∫ y, G y ∂γ)
      simp only [sub_zero, zero_sub, abs_neg] at hTri
      exact hTri.trans (by linarith [hCloseNorm x])
    let a := |t| * (2 * L * δ)
    have hDom (x : E) : H F x ≤ Real.exp a * H G x := by
      change Real.exp (t * f x) ≤ Real.exp a * Real.exp (t * g x)
      rw [← Real.exp_add, Real.exp_le_exp]
      have hAux : t * (f x - g x) ≤ a := by
        calc
          _ ≤ |t * (f x - g x)| := le_abs_self _
          _ = |t| * |f x - g x| := abs_mul _ _
          _ ≤ a := mul_le_mul_of_nonneg_left (hDiff x) (abs_nonneg t)
      linarith [mul_sub t (f x) (g x)]
    obtain ⟨hGIExp, hGBound⟩ := integrable_and_integral_exp_centered_stdGaussian hGC hGL t
    have hMajorant : Integrable (fun x ↦ Real.exp a * H G x) γ :=
      hGIExp.const_mul _
    have hInt : Integrable (H F) γ := by
      refine hMajorant.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · have hH : Continuous (H F) := by unfold H; fun_prop
        exact hH.aestronglyMeasurable
      · change ‖Real.exp (t * f x)‖ ≤ _
        simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hDom x
    refine ⟨hInt, ?_⟩
    calc
      _ ≤ ∫ x, Real.exp a * H G x ∂γ :=
        integral_mono hInt hMajorant hDom
      _ = Real.exp a * ∫ x, H G x ∂γ := integral_const_mul _ _
      _ ≤ Real.exp a * C := mul_le_mul_of_nonneg_left hGBound (Real.exp_pos _).le
  refine ⟨(hApproximant 1 one_pos).1, ?_⟩
  change (∫ x, H F x ∂γ) ≤ C
  have hLimit : Tendsto (fun δ : ℝ ↦ Real.exp (|t| * (2 * L * δ)) * C) (𝓝[>] 0) (𝓝 C) := by
    have hCont : Continuous (fun δ : ℝ ↦ Real.exp (|t| * (2 * L * δ)) * C) := by fun_prop
    simpa using hCont.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hLimit
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  exact (hApproximant δ hδ).2

/-- The centered log-moment bound for a Lipschitz Gaussian observable. -/
theorem log_integral_exp_centered_lipschitz_stdGaussian_le
    {F : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L F) (t : ℝ) :
    Real.log (∫ x, Real.exp (t * (F x - ∫ y, F y ∂stdGaussian E)) ∂stdGaussian E) ≤
      Real.pi ^ 2 * t ^ 2 * L ^ 2 / 8 := by
  obtain ⟨_, hBound⟩ := integrable_and_integral_exp_centered_lipschitz_stdGaussian hL t
  let M := ∫ x, Real.exp (t * (F x - ∫ y, F y ∂stdGaussian E)) ∂stdGaussian E
  change Real.log M ≤ _
  rcases eq_or_lt_of_le (show 0 ≤ M from integral_nonneg fun _ ↦ (Real.exp_pos _).le) with h | h
  · rw [← h, Real.log_zero]
    positivity
  · exact (Real.log_le_iff_le_exp h).mpr hBound

/-- The same exponential moment bound for a Lipschitz function of a Gaussian
obtained by a linear change of coordinates. -/
theorem integral_exp_centered_lipschitz_map_stdGaussian_le
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    (A : E →L[ℝ] G) {F : G → ℝ} {L : ℝ≥0} (hL : LipschitzWith L F) (t : ℝ) :
    (∫ x, Real.exp (t * (F x - ∫ y, F y ∂(stdGaussian E).map A)) ∂(stdGaussian E).map A) ≤
      Real.exp (Real.pi ^ 2 * t ^ 2 * (L * ‖A‖) ^ 2 / 8) := by
  have hFC : Continuous F := hL.continuous
  rw [integral_map A.continuous.aemeasurable (by fun_prop),
    integral_map A.continuous.aemeasurable hFC.aestronglyMeasurable]
  have hCompL : LipschitzWith (L * ‖A‖₊) (F ∘ A) := hL.comp A.lipschitzWith
  simpa only [Function.comp_apply, NNReal.coe_mul, coe_nnnorm] using
    (integrable_and_integral_exp_centered_lipschitz_stdGaussian hCompL t).2

end BoseEinstein
