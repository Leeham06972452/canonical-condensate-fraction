import BoseEinstein.CanonicalTerminalModalFock
import BoseEinstein.LocalWeylCharacteristicOperator
import BoseEinstein.StrongLimits

/-! # Gaussian averages of Weyl displacements -/

namespace BoseEinstein

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology
open private inner_finiteModes inner_finiteModes_self from BoseEinstein.LocalWeylCharacteristicOperator
open private normalLocalExpectation_eq_zero_of_rankOne from BoseEinstein.CanonicalTerminalModalFock

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : E → H) (gram : ∀ x y, ⟪e x, e y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
  (dense : Dense (Submodule.span ℂ (range e) : Set H))

omit [CompleteSpace H] in
include gram in
/-- The coherent Gram kernel makes the exponential-vector map continuous. -/
theorem continuous_weylExponential : Continuous e := by
  rw [continuous_iff_continuousAt]
  intro y
  have h (x : E) : dist (e x) (e y) =
      Real.sqrt (Complex.re (Complex.exp ⟪x, x⟫_ℂ - Complex.exp ⟪x, y⟫_ℂ -
        (Complex.exp ⟪y, x⟫_ℂ - Complex.exp ⟪y, y⟫_ℂ))) := by
    rw [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [gram]
    rfl
  have hc : Continuous (fun x : E ↦ Real.sqrt (Complex.re (Complex.exp ⟪x, x⟫_ℂ -
      Complex.exp ⟪x, y⟫_ℂ - (Complex.exp ⟪y, x⟫_ℂ - Complex.exp ⟪y, y⟫_ℂ)))) := by
    fun_prop
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [h]
  simpa only [sub_self, map_zero, Complex.zero_re, Real.sqrt_zero] using hc.tendsto y

/-- The Weyl group is continuous on every vector, in the strong operator sense. -/
theorem continuous_weylDisplacement_vector (v : H) :
    Continuous (fun z ↦ weylDisplacement e gram dense z v) := by
  rw [continuous_iff_continuousAt]
  intro z
  let W (w : E) := (weylDisplacement e gram dense w).toLinearIsometry.toContinuousLinearMap
  have hExp (x : E) : Continuous (fun w ↦ W w (e x)) := by
    change Continuous (fun w ↦ weylDisplacement e gram dense w (e x))
    simp_rw [weylDisplacement_apply_exponential]
    have hS : Continuous (fun w ↦ weylDisplacementScalar w x) := by
      unfold weylDisplacementScalar
      fun_prop
    exact hS.smul ((continuous_weylExponential e gram).comp (continuous_id.add continuous_const))
  have hSpan (x : H) (hx : x ∈ Submodule.span ℂ (range e)) :
      Tendsto (fun w ↦ W w x) (𝓝 z) (𝓝 (W z x)) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact (hExp y).tendsto z
    | zero => simpa only [map_zero] using (tendsto_const_nhds (x := (0 : H)))
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul a x _ hx => simpa only [map_smul] using hx.const_smul a
  exact tendsto_apply_of_dense_of_norm_le W (W z) (Eventually.of_forall
    fun w ↦ (weylDisplacement e gram dense w).toLinearIsometry.norm_toContinuousLinearMap_le)
    dense hSpan v

omit [InnerProductSpace ℂ E] [NormedAddCommGroup E] [CompleteSpace H] in
include dense in
private theorem eq_of_inner_weylExponential {u v : H}
    (h : ∀ x, ⟪e x, u⟫_ℂ = ⟪e x, v⟫_ℂ) : u = v := by
  have hL : innerSL ℂ u = innerSL ℂ v := by
    apply ContinuousLinearMap.ext_on dense
    rintro _ ⟨x, rfl⟩
    change ⟪u, e x⟫_ℂ = ⟪v, e x⟫_ℂ
    rw [← inner_conj_symm u (e x), ← inner_conj_symm v (e x), h x]
  exact ext_inner_right ℂ fun y ↦ DFunLike.congr_fun hL y

section Average

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  (F : X → H →L[ℂ] H) (g : X → ℝ)
  (hg : Integrable g μ) (hg₀ : ∀ x, 0 ≤ g x)
  (hMeas : ∀ v : H, AEStronglyMeasurable (fun x ↦ F x v) μ)
  {C : ℝ} (hC : 0 ≤ C) (hF : ∀ x, ‖F x‖ ≤ C)

omit [CompleteSpace H] in
include hg hg₀ hMeas hF in
private theorem integrable_vectorAverage (v : H) :
    Integrable (fun x ↦ g x • F x v) μ := by
  refine (hg.mul_const (C * ‖v‖)).mono'
    (hg.aestronglyMeasurable.smul (hMeas v)) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hg₀ x)]
  exact mul_le_mul_of_nonneg_left ((F x).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hF x) (norm_nonneg v)))
    (hg₀ x)

include hg hg₀ hMeas hF in
/-- A bounded vector average of a strongly measurable family of operators.
Only the vector orbits are integrated in the Hilbert space. -/
def weylVectorAverage : H →L[ℂ] H :=
  ({ toFun := fun v ↦ ∫ x, g x • F x v ∂μ
     map_add' := fun u v ↦ by
       simp_rw [map_add, smul_add]
       exact integral_add (integrable_vectorAverage F g hg hg₀ hMeas hF u)
         (integrable_vectorAverage F g hg hg₀ hMeas hF v)
     map_smul' := fun a v ↦ by
       simp_rw [map_smul, RingHom.id_apply, smul_comm (g _) a, integral_smul] } :
    H →ₗ[ℂ] H).mkContinuous (C * ∫ x, g x ∂μ) (fun v ↦ by
      calc
        ‖∫ x, g x • F x v ∂μ‖ ≤ ∫ x, ‖g x • F x v‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, g x * (C * ‖v‖) ∂μ := by
          apply integral_mono (integrable_vectorAverage F g hg hg₀ hMeas hF v).norm (hg.mul_const _)
          intro x
          change ‖g x • F x v‖ ≤ g x * (C * ‖v‖)
          rw [norm_smul, Real.norm_of_nonneg (hg₀ x)]
          exact mul_le_mul_of_nonneg_left
            ((F x).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hF x) (norm_nonneg v))) (hg₀ x)
        _ = _ := by rw [integral_mul_const]; ring)

omit [CompleteSpace H] in
include hg hg₀ hMeas hF in
theorem weylVectorAverage_apply (v : H) :
    weylVectorAverage F g hg hg₀ hMeas hF v = ∫ x, g x • F x v ∂μ := rfl

include hg hg₀ hMeas hF in
theorem inner_weylVectorAverage (u v : H) :
    ⟪u, weylVectorAverage F g hg hg₀ hMeas hF v⟫_ℂ =
      ∫ x, (g x : ℂ) * ⟪u, F x v⟫_ℂ ∂μ := by
  rw [weylVectorAverage_apply]
  have h := ((innerSL ℂ u).integral_comp_comm
    (integrable_vectorAverage F g hg hg₀ hMeas hF v)).symm
  refine h.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  change (innerSL ℂ u) (g x • (F x) v) = (g x : ℂ) * ⟪u, (F x) v⟫_ℂ
  change ⟪u, (g x : ℂ) • F x v⟫_ℂ = _
  rw [inner_smul_right]

include hC hg hg₀ hMeas hF in
/-- A normal expectation which annihilates the individual operators also
annihilates their vector average. No operator-norm measurability is required. -/
theorem normalLocalExpectation_weylVectorAverage_eq_zero
    (η : LocalExpectation H) (hη : η ∈ localTraceClassSubspace) (hZero : ∀ x, η (F x) = 0) :
    η (weylVectorAverage F g hg hg₀ hMeas hF) = 0 := by
  let R := weylVectorAverage F g hg hg₀ hMeas hF
  let V := Submodule.span ℂ (range (vectorExpectation (H := H)))
  have hIntEq (ξ : LocalExpectation H) (hξ : ξ ∈ V) :
      Integrable (fun x ↦ (g x : ℂ) * ξ (F x)) μ ∧
        ξ R = ∫ x, (g x : ℂ) * ξ (F x) ∂μ := by
    change ξ ∈ Submodule.span ℂ (range (vectorExpectation (H := H))) at hξ
    induction hξ using Submodule.span_induction with
    | mem ξ hξ =>
      obtain ⟨u, rfl⟩ := hξ
      have h := (innerSL ℂ u).integrable_comp (integrable_vectorAverage F g hg hg₀ hMeas hF u)
      refine ⟨h.congr (Eventually.of_forall fun x ↦ ?_), inner_weylVectorAverage F g hg hg₀ hMeas hF u u⟩
      change ⟪u, (g x : ℂ) • F x u⟫_ℂ = (g x : ℂ) * ⟪u, F x u⟫_ℂ
      exact inner_smul_right _ _ _
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [add_apply, mul_add]
      exact ⟨hx.1.add hy.1, by rw [hx.2, hy.2, integral_add hx.1 hy.1]⟩
    | smul a x _ hx =>
      simp only [smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm _ a]
      exact ⟨hx.1.const_mul a, by rw [hx.2, integral_const_mul]⟩
  have hDom : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg₀
  have hNorm : ‖η R‖ ≤ 0 := by
    by_contra hn
    have hp : 0 < ‖η R‖ := lt_of_not_ge hn
    let D := ‖R‖ + C * (∫ x, g x ∂μ) + 1
    have hD : 0 < D := by
      dsimp only [D]
      positivity
    have hδ : 0 < ‖η R‖ / D := div_pos hp hD
    change η ∈ closure (V : Set (LocalExpectation H)) at hη
    obtain ⟨ξ, hξ, hDist⟩ := (Metric.mem_closure_iff (α := LocalExpectation H)
      (s := (V : Set (LocalExpectation H))) (a := η)).mp hη _ hδ
    rw [dist_comm, dist_eq_norm (E := LocalExpectation H)] at hDist
    have hDiff : ‖(ξ - η) R‖ ≤ ‖ξ - η‖ * ‖R‖ := (ξ - η).le_opNorm R
    have hLim : ‖ξ R‖ ≤ (∫ x, g x ∂μ) * (‖ξ - η‖ * C) := by
      rw [(hIntEq ξ hξ).2, ← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono (hIntEq ξ hξ).1.norm (hg.mul_const _) fun x ↦ ?_)
      change ‖(g x : ℂ) * ξ (F x)‖ ≤ g x * (‖ξ - η‖ * C)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg₀ x),
        ← show (ξ - η) (F x) = ξ (F x) by rw [sub_apply, hZero x, sub_zero]]
      exact mul_le_mul_of_nonneg_left (((ξ - η).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hF x) (ξ - η).opNorm_nonneg)) (hg₀ x)
    have hSplit : η R = (η R - ξ R) + ξ R := (sub_add_cancel _ _).symm
    have hAux : ‖η R - ξ R‖ ≤ ‖ξ - η‖ * ‖R‖ := by
      simpa only [sub_apply, norm_sub_rev] using hDiff
    have hBound : ‖η R‖ ≤ ‖ξ - η‖ * D := calc
      ‖η R‖ ≤ ‖η R - ξ R‖ + ‖ξ R‖ := (congrArg norm hSplit).le.trans (norm_add_le _ _)
      _ ≤ ‖ξ - η‖ * ‖R‖ + (∫ x, g x ∂μ) * (‖ξ - η‖ * C) := add_le_add hAux hLim
      _ ≤ ‖ξ - η‖ * D := by
        dsimp only [D]
        nlinarith only [(ξ - η).opNorm_nonneg]
    have hlt := hBound.trans_lt (mul_lt_mul_of_pos_right hDist hD)
    exact (lt_irrefl _) ((div_mul_cancel₀ _ hD.ne') ▸ hlt)
  exact norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _))

end Average

section FiniteModes

variable {ι : Type*} [Fintype ι] [CompleteSpace E]
  (V : EuclideanSpace ℂ ι →ₗᵢ[ℂ] E)

private def finiteWeylGaussianWeight (z : ι → ℂ) : ℝ :=
  ∏ i, Real.exp (-(‖z i‖ ^ 2) / 2) / Real.pi

private theorem finiteWeylGaussianWeight_nonneg (z : ι → ℂ) :
    0 ≤ finiteWeylGaussianWeight z :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg (Real.exp_pos _).le Real.pi_pos.le

private theorem integrable_finiteWeylGaussianWeight : Integrable (finiteWeylGaussianWeight (ι := ι)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (1 / 2 : ℂ)) (V := ℂ) (by norm_num) 0 0
  have h₀ : Integrable (fun z : ℂ ↦ Real.exp (-(‖z‖ ^ 2) / 2) / Real.pi) := by
    apply Integrable.div_const
    convert h.norm using 1
    funext z
    rw [Complex.norm_exp]
    congr 1
    have hPow : ((‖z‖ : ℂ) ^ 2).re = ‖z‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    norm_num [Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, hPow]
    ring
  exact Integrable.fintype_prod (μ := fun _ : ι ↦ volume) fun _ ↦ h₀

private def finiteWeylDisplacement (z : ι → ℂ) : H →L[ℂ] H :=
  (weylDisplacement e gram dense (V (WithLp.toLp 2 z))).toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace E] in
private theorem continuous_finiteWeylDisplacement (u : H) :
    Continuous (fun z ↦ finiteWeylDisplacement e gram dense V z u) := by
  exact (continuous_weylDisplacement_vector e gram dense u).comp (V.continuous.comp
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℂ)))

/-- Gaussian integration of the Weyl displacements in a finite orthonormal
family. It acts as the vacuum projection in the modes of that family. -/
def finiteWeylVacuumAverage : H →L[ℂ] H :=
  weylVectorAverage (finiteWeylDisplacement e gram dense V) finiteWeylGaussianWeight
    integrable_finiteWeylGaussianWeight finiteWeylGaussianWeight_nonneg
    (fun u ↦ (continuous_finiteWeylDisplacement e gram dense V u).aestronglyMeasurable)
    (C := 1) (fun z ↦ (weylDisplacement e gram dense (V (WithLp.toLp 2 z))).toLinearIsometry.norm_toContinuousLinearMap_le)

private theorem finiteWeylGaussianWeight_ofReal (z : ι → ℂ) :
    (finiteWeylGaussianWeight z : ℂ) =
      (∏ _ : ι, (Real.pi : ℂ)⁻¹) * Complex.exp (∑ i, -(‖z i‖ ^ 2 : ℝ) / 2) := by
  change ((∏ i, Real.exp (-(‖z i‖ ^ 2) / 2) / Real.pi : ℝ) : ℂ) = _
  push_cast
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, ← Complex.exp_sum]
  ring

private theorem integral_finiteWeylGaussianKernel (u v : EuclideanSpace ℂ ι) :
    (∫ z : ι → ℂ, ∏ i, Complex.exp (-(‖z i‖ ^ 2 : ℝ) + conj (u i) * z i - conj (z i) * v i) / Real.pi) =
      Complex.exp (-⟪u, v⟫_ℂ) := by
  have h := integral_husimi_coherent_fourier_kernel_finite (fun i ↦ u i) (fun i ↦ -v i) (fun _ ↦ 0)
  simpa [sub_eq_add_neg, inner_finiteModes, Finset.sum_neg_distrib] using h

/-- Matrix coefficients of the exact finite-mode vacuum projection between
exponential vectors, including the degrees of freedom outside the modes. -/
theorem inner_finiteWeylVacuumAverage_exponential (x y : E) :
    ⟪e x, finiteWeylVacuumAverage e gram dense V (e y)⟫_ℂ =
      Complex.exp ⟪x, y - V (V.toContinuousLinearMap.adjoint y)⟫_ℂ := by
  let u := V.toContinuousLinearMap.adjoint x
  let v := V.toContinuousLinearMap.adjoint y
  let K (z : ι → ℂ) :=
    ∏ i, Complex.exp (-(‖z i‖ ^ 2 : ℝ) + conj (u i) * z i - conj (z i) * v i) / Real.pi
  let c := Complex.exp ⟪x, y⟫_ℂ
  have hI := inner_weylVectorAverage (finiteWeylDisplacement e gram dense V) finiteWeylGaussianWeight
    integrable_finiteWeylGaussianWeight finiteWeylGaussianWeight_nonneg
    (fun w ↦ (continuous_finiteWeylDisplacement e gram dense V w).aestronglyMeasurable)
    (C := 1) (fun z ↦ (weylDisplacement e gram dense
      (V (WithLp.toLp 2 z))).toLinearIsometry.norm_toContinuousLinearMap_le) (e x) (e y)
  refine hI.trans ?_
  have h (z : ι → ℂ) : (finiteWeylGaussianWeight z : ℂ) *
      ⟪e x, finiteWeylDisplacement e gram dense V z (e y)⟫_ℂ = c * K z := by
    change _ * ⟪e x, weylDisplacement e gram dense (V (WithLp.toLp 2 z)) (e y)⟫_ℂ = _
    rw [inner_weylDisplacement_exponential, finiteWeylGaussianWeight_ofReal, V.inner_map_map]
    have hu : ⟪x, V (WithLp.toLp 2 z)⟫_ℂ = ⟪u, WithLp.toLp 2 z⟫_ℂ :=
      (V.toContinuousLinearMap.adjoint_inner_left _ _).symm
    have hv : ⟪V (WithLp.toLp 2 z), y⟫_ℂ = ⟪WithLp.toLp 2 z, v⟫_ℂ :=
      (V.toContinuousLinearMap.adjoint_inner_right _ _).symm
    rw [hu, hv, inner_finiteModes_self, inner_finiteModes, inner_finiteModes]
    simp only [c, K, div_eq_mul_inv, Finset.prod_mul_distrib, ← Complex.exp_sum]
    rw [mul_assoc, ← Complex.exp_add]
    calc
      _ = (∏ _ : ι, (Real.pi : ℂ)⁻¹) * Complex.exp ((∑ i,
          ((-(‖z i‖ ^ 2 : ℝ) : ℂ) + conj (u i) * z i - conj (z i) * v i)) + ⟪x, y⟫_ℂ) := by
        congr 2
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, Finset.sum_neg_distrib]
        ring
      _ = _ := by rw [Complex.exp_add]; ring
  simp_rw [h]
  rw [integral_const_mul, integral_finiteWeylGaussianKernel, ← Complex.exp_add, inner_sub_right]
  congr 1
  rw [sub_eq_add_neg]
  congr 1
  exact congrArg (fun z : ℂ ↦ -z) (V.toContinuousLinearMap.adjoint_inner_left _ _)

private theorem finiteWeylVacuumAverage_apply_exponential (y : E) :
    finiteWeylVacuumAverage e gram dense V (e y) =
      e (y - V (V.toContinuousLinearMap.adjoint y)) := by
  apply eq_of_inner_weylExponential e dense
  intro x
  rw [inner_finiteWeylVacuumAverage_exponential, gram]

private theorem finiteWeylMode_adj_apply (z : EuclideanSpace ℂ ι) :
    V.toContinuousLinearMap.adjoint (V z) = z :=
  DFunLike.congr_fun V.adjoint_comp_self z

private theorem finiteWeylVacuumAverage_adjoint :
    (finiteWeylVacuumAverage e gram dense V).adjoint = finiteWeylVacuumAverage e gram dense V := by
  apply ContinuousLinearMap.ext_on dense
  rintro _ ⟨y, rfl⟩
  apply eq_of_inner_weylExponential e dense
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, finiteWeylVacuumAverage_apply_exponential,
    inner_finiteWeylVacuumAverage_exponential, gram, inner_sub_left, inner_sub_right]
  congr 2
  exact (V.toContinuousLinearMap.adjoint_inner_right (V.toContinuousLinearMap.adjoint x) y).symm.trans
    (V.toContinuousLinearMap.adjoint_inner_left (V.toContinuousLinearMap.adjoint y) x)

private theorem finiteWeylVacuumAverage_comp_self :
    (finiteWeylVacuumAverage e gram dense V).comp (finiteWeylVacuumAverage e gram dense V) =
      finiteWeylVacuumAverage e gram dense V := by
  apply ContinuousLinearMap.ext_on dense
  rintro _ ⟨y, rfl⟩
  rw [ContinuousLinearMap.comp_apply, finiteWeylVacuumAverage_apply_exponential,
    finiteWeylVacuumAverage_apply_exponential]
  congr 1
  rw [map_sub, finiteWeylMode_adj_apply, sub_self, map_zero, sub_zero]

/-- The exact finite-mode vacuum average is a contraction, independently
of the number of modes used in the average. -/
theorem norm_finiteWeylVacuumAverage_le : ‖finiteWeylVacuumAverage e gram dense V‖ ≤ 1 := by
  have h := ContinuousLinearMap.norm_adjoint_comp_self (finiteWeylVacuumAverage e gram dense V)
  rw [finiteWeylVacuumAverage_adjoint, finiteWeylVacuumAverage_comp_self] at h
  nlinarith only [h, norm_nonneg (finiteWeylVacuumAverage e gram dense V)]

omit [CompleteSpace E] in
/-- A normal expectation vanishing on the Weyl displacements vanishes on
every finite-mode vacuum projection. -/
theorem normalLocalExpectation_finiteWeylVacuumAverage_eq_zero
    (η : LocalExpectation H) (hη : η ∈ localTraceClassSubspace)
    (hZero : ∀ x, η (weylDisplacement e gram dense x).toLinearIsometry.toContinuousLinearMap = 0) :
    η (finiteWeylVacuumAverage e gram dense V) = 0 := by
  apply normalLocalExpectation_weylVectorAverage_eq_zero _ _ _ _ _ zero_le_one _ η hη
  exact fun z ↦ hZero (V (WithLp.toLp 2 z))

end FiniteModes

section Exhaustion

variable [CompleteSpace E]

private def finiteWeylModeSpan (s : Finset E) : Submodule ℂ E := Submodule.span ℂ (s : Set E)

private instance (s : Finset E) : FiniteDimensional ℂ (finiteWeylModeSpan s) :=
  FiniteDimensional.span_of_finite ℂ s.finite_toSet

private def finiteWeylModeIsometry (s : Finset E) :
    EuclideanSpace ℂ (Fin (Module.finrank ℂ (finiteWeylModeSpan s))) →ₗᵢ[ℂ] E :=
  (finiteWeylModeSpan s).subtypeₗᵢ.comp (stdOrthonormalBasis ℂ (finiteWeylModeSpan s)).repr.symm.toLinearIsometry

private theorem finiteWeylModeIsometry_project (s : Finset E) {y : E} (hy : y ∈ s) :
    finiteWeylModeIsometry s ((finiteWeylModeIsometry s).toContinuousLinearMap.adjoint y) = y := by
  let S := finiteWeylModeSpan s
  let B := stdOrthonormalBasis ℂ S
  let x : S := ⟨y, Submodule.subset_span hy⟩
  have hx : finiteWeylModeIsometry s (B.repr x) = y := by
    change ((B.repr.symm (B.repr x) : S) : E) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have h := finiteWeylMode_adj_apply (finiteWeylModeIsometry s) (B.repr x)
  rw [hx] at h
  rw [h, hx]

/-- The ordinary vacuum rank-one projection is the strong limit of the
exact finite-mode vacuum projections. -/
theorem tendsto_finiteWeylVacuumAverage_fullVacuum (u : H) :
    Tendsto (fun s : Finset E ↦ finiteWeylVacuumAverage e gram dense (finiteWeylModeIsometry s) u) atTop
      (𝓝 (InnerProductSpace.rankOne ℂ (e 0) (e 0) u)) := by
  let A (s : Finset E) := finiteWeylVacuumAverage e gram dense (finiteWeylModeIsometry s)
  let P := InnerProductSpace.rankOne ℂ (e 0) (e 0)
  have hExp (y : E) : Tendsto (fun s ↦ A s (e y)) atTop (𝓝 (P (e y))) := by
    classical
    have hEq : (fun s : Finset E ↦ A s (e y)) =ᶠ[atTop] (fun _ ↦ P (e y)) := by
      refine eventually_atTop.mpr ⟨{y}, fun s hs ↦ ?_⟩
      have hy : y ∈ s := Finset.singleton_subset_iff.mp hs
      change finiteWeylVacuumAverage e gram dense (finiteWeylModeIsometry s) (e y) = P (e y)
      rw [finiteWeylVacuumAverage_apply_exponential e gram dense, finiteWeylModeIsometry_project s hy,
        sub_self]
      change e 0 = ⟪e 0, e y⟫_ℂ • e 0
      simp [gram]
    exact tendsto_const_nhds.congr' hEq.symm
  have hSpan (y : H) (hy : y ∈ Submodule.span ℂ (range e)) :
      Tendsto (fun s ↦ A s y) atTop (𝓝 (P y)) := by
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact hExp y
    | zero => simpa only [map_zero] using (tendsto_const_nhds (x := (0 : H)))
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul a x _ hx => simpa only [map_smul] using hx.const_smul a
  exact tendsto_apply_of_dense_of_norm_le A P
    (Eventually.of_forall fun s ↦ norm_finiteWeylVacuumAverage_le e gram dense (finiteWeylModeIsometry s))
    dense hSpan u

private abbrev weylTest (x : E) : H →L[ℂ] H :=
  (weylDisplacement e gram dense x).toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace E] in
private theorem weylTest_comp (x y : E) :
    (weylTest e gram dense x).comp (weylTest e gram dense y) =
      Complex.exp ((⟪y, x⟫_ℂ - ⟪x, y⟫_ℂ) / 2) • weylTest e gram dense (x + y) := by
  apply ContinuousLinearMap.ext
  intro u
  exact weylDisplacement_mul e gram dense x y u

omit [CompleteSpace E] in
private theorem norm_weylTest_le (x : E) : ‖weylTest e gram dense x‖ ≤ 1 :=
  (weylDisplacement e gram dense x).toLinearIsometry.norm_toContinuousLinearMap_le

omit [CompleteSpace E] in
private theorem normalLocalExpectation_displacedFiniteVacuum_eq_zero {ι : Type*} [Fintype ι]
    (V : EuclideanSpace ℂ ι →ₗᵢ[ℂ] E) (x y : E) (η : LocalExpectation H)
    (hη : η ∈ localTraceClassSubspace) (hZero : ∀ z, η (weylTest e gram dense z) = 0) :
    η ((weylTest e gram dense x).comp
      ((finiteWeylVacuumAverage e gram dense V).comp (weylTest e gram dense (-y)))) = 0 := by
  let U := weylTest e gram dense x
  let W := weylTest e gram dense (-y)
  let F (z : ι → ℂ) := U.comp ((finiteWeylDisplacement e gram dense V z).comp W)
  have hMeas (u : H) : AEStronglyMeasurable (fun z ↦ F z u) volume :=
    (U.continuous.comp (continuous_finiteWeylDisplacement e gram dense V (W u))).aestronglyMeasurable
  have hF (z : ι → ℂ) : ‖F z‖ ≤ 1 := by
    change ‖U.comp ((finiteWeylDisplacement e gram dense V z).comp W)‖ ≤ 1
    have h₁ : ‖finiteWeylDisplacement e gram dense V z‖ ≤ 1 :=
      norm_weylTest_le e gram dense (V (WithLp.toLp 2 z))
    have h₂ : ‖(finiteWeylDisplacement e gram dense V z).comp W‖ ≤ 1 :=
      ((finiteWeylDisplacement e gram dense V z).opNorm_comp_le W).trans
        (by simpa only [one_mul] using mul_le_mul h₁ (norm_weylTest_le e gram dense (-y)) (norm_nonneg W) zero_le_one)
    refine (U.opNorm_comp_le _).trans ?_
    simpa only [one_mul] using mul_le_mul (norm_weylTest_le e gram dense x) h₂ (norm_nonneg _) zero_le_one
  have hFZero (z : ι → ℂ) : η (F z) = 0 := by
    change η ((weylTest e gram dense x).comp
      ((weylTest e gram dense (V (WithLp.toLp 2 z))).comp (weylTest e gram dense (-y)))) = 0
    rw [weylTest_comp, ContinuousLinearMap.comp_smul, weylTest_comp, map_smul, map_smul, hZero,
      smul_zero, smul_zero]
  have hAvg : U.comp ((finiteWeylVacuumAverage e gram dense V).comp W) =
      weylVectorAverage F finiteWeylGaussianWeight integrable_finiteWeylGaussianWeight
        finiteWeylGaussianWeight_nonneg hMeas hF := by
    apply ContinuousLinearMap.ext
    intro u
    change U (∫ z, finiteWeylGaussianWeight z • finiteWeylDisplacement e gram dense V z (W u)) =
      ∫ z, finiteWeylGaussianWeight z • F z u
    have hInt := integrable_vectorAverage (finiteWeylDisplacement e gram dense V) finiteWeylGaussianWeight
      integrable_finiteWeylGaussianWeight finiteWeylGaussianWeight_nonneg
      (fun v ↦ (continuous_finiteWeylDisplacement e gram dense V v).aestronglyMeasurable)
      (C := 1) (fun z ↦ norm_weylTest_le e gram dense (V (WithLp.toLp 2 z))) (W u)
    rw [← U.integral_comp_comm hInt]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ U.map_smul_of_tower _ _
  rw [hAvg]
  exact normalLocalExpectation_weylVectorAverage_eq_zero F _ _ _ hMeas zero_le_one hF η hη hFZero

omit [CompleteSpace E] in
private theorem weylTest_vacuum_cross (x y : E) :
    (weylTest e gram dense x).comp ((InnerProductSpace.rankOne ℂ (e 0) (e 0)).comp
      (weylTest e gram dense (-y))) =
      InnerProductSpace.rankOne ℂ (weylCoherentVector e x) (weylCoherentVector e y) := by
  have hAct (z : E) :
      weylDisplacement e gram dense z (e 0) = weylCoherentVector e z := by
    rw [weylDisplacement_apply_exponential]
    simp [weylDisplacementScalar, weylCoherentVector]
  apply ContinuousLinearMap.ext
  intro u
  change weylDisplacement e gram dense x (⟪e 0, weylDisplacement e gram dense (-y) u⟫_ℂ • e 0) =
    ⟪weylCoherentVector e y, u⟫_ℂ • weylCoherentVector e x
  rw [map_smul, hAct, ← inner_weylDisplacement_left e gram dense y (e 0) u, hAct]

/-- A normal expectation vanishing on all Weyl tests vanishes on the
rank-one test formed by any two coherent vectors. -/
theorem normalLocalExpectation_weylCoherentRankOne_eq_zero
    (η : LocalExpectation H) (hη : η ∈ localTraceClassSubspace)
    (hZero : ∀ z, η (weylTest e gram dense z) = 0) (x y : E) :
    η (InnerProductSpace.rankOne ℂ (weylCoherentVector e x) (weylCoherentVector e y)) = 0 := by
  let U := weylTest e gram dense x
  let W := weylTest e gram dense (-y)
  let A (s : Finset E) := U.comp ((finiteWeylVacuumAverage e gram dense (finiteWeylModeIsometry s)).comp W)
  let P := U.comp ((InnerProductSpace.rankOne ℂ (e 0) (e 0)).comp W)
  have hNorm : ∀ᶠ s in atTop, ‖A s‖ ≤ 1 := Eventually.of_forall fun s ↦ by
    have hA := norm_finiteWeylVacuumAverage_le e gram dense (finiteWeylModeIsometry s)
    have hW := norm_weylTest_le e gram dense (-y)
    have hU := norm_weylTest_le e gram dense x
    dsimp only [A]
    have hComp := ((finiteWeylVacuumAverage e gram dense (finiteWeylModeIsometry s)).opNorm_comp_le W).trans
      (by simpa only [one_mul] using mul_le_mul hA hW (norm_nonneg W) zero_le_one)
    refine (U.opNorm_comp_le _).trans ?_
    simpa only [one_mul] using mul_le_mul hU hComp (norm_nonneg _) zero_le_one
  have hMatrix (u v : H) : Tendsto (fun s ↦ ⟪u, A s v⟫_ℂ) atTop (𝓝 ⟪u, P v⟫_ℂ) :=
    ((((innerSL ℂ u).comp U).continuous.tendsto _).comp
      (tendsto_finiteWeylVacuumAverage_fullVacuum e gram dense (W v)))
  have hLim := tendsto_normalLocalExpectation_of_matrix hNorm hMatrix η hη
  have hA (s : Finset E) : η (A s) = 0 :=
    normalLocalExpectation_displacedFiniteVacuum_eq_zero e gram dense (finiteWeylModeIsometry s)
      x y η hη hZero
  simp_rw [hA] at hLim
  rw [← weylTest_vacuum_cross e gram dense x y]
  exact tendsto_nhds_unique hLim tendsto_const_nhds

/-- Exact Weyl separation of normal states in a coherent exponential
representation. The finite Gaussian averages and their strongly exhausted
vacuum replace a rank-one approximation hypothesis. -/
theorem localNormalExpectation_ext_of_weyl
    (η ξ : LocalExpectation H) (hη : η ∈ localTraceClassSubspace) (hξ : ξ ∈ localTraceClassSubspace)
    (hWeyl : ∀ z, η (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap =
      ξ (weylDisplacement e gram dense z).toLinearIsometry.toContinuousLinearMap) :
    η = ξ := by
  let θ := η - ξ
  have hθ : θ ∈ localTraceClassSubspace := Submodule.sub_mem _ hη hξ
  have hW (z : E) : θ (weylTest e gram dense z) = 0 := sub_eq_zero.mpr (hWeyl z)
  have hExp (x y : E) : θ (InnerProductSpace.rankOne ℂ (e x) (e y)) = 0 := by
    let a := Complex.exp (-⟪x, x⟫_ℂ / 2)
    let b := Complex.exp (-⟪y, y⟫_ℂ / 2)
    have h := normalLocalExpectation_weylCoherentRankOne_eq_zero e gram dense θ hθ hW x y
    change θ (InnerProductSpace.rankOne ℂ (a • e x) (b • e y)) = 0 at h
    have hScale : InnerProductSpace.rankOne ℂ (a • e x) (b • e y) =
        (a * conj b) • InnerProductSpace.rankOne ℂ (e x) (e y) := by
      apply ContinuousLinearMap.ext
      intro u
      simp only [InnerProductSpace.rankOne_apply, inner_smul_left, smul_apply, smul_smul]
      congr 1
      ring
    rw [hScale, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (Complex.exp_ne_zero _) (by simp [b, Complex.exp_ne_zero]))
  have hRight (x : E) (w : H) : θ (InnerProductSpace.rankOne ℂ (e x) w) = 0 := by
    let T : H →L⋆[ℂ] ℂ := θ.comp (InnerProductSpace.rankOne ℂ (e x))
    have hT : T = 0 := by
      apply ContinuousLinearMap.ext_on dense
      rintro _ ⟨y, rfl⟩
      exact hExp x y
    exact DFunLike.congr_fun hT w
  have hRank (u w : H) : θ (InnerProductSpace.rankOne ℂ u w) = 0 := by
    let T : H →L[ℂ] ℂ := θ.comp ((InnerProductSpace.rankOne ℂ).flip w)
    have hT : T = 0 := by
      apply ContinuousLinearMap.ext_on dense
      rintro _ ⟨x, rfl⟩
      exact hRight x w
    exact DFunLike.congr_fun hT u
  obtain ⟨_, B, _⟩ := exists_hilbertBasis ℂ H
  exact sub_eq_zero.mp (normalLocalExpectation_eq_zero_of_rankOne B θ hθ hRank)

end Exhaustion

/-- Weyl tests determine every normal state on the checked one-mode
occupation Fock space. -/
theorem oneMode_normalExpectation_ext_of_weyl
    (η ξ : LocalExpectation OneModeFock) (hη : η ∈ localTraceClassSubspace)
    (hξ : ξ ∈ localTraceClassSubspace)
    (hWeyl : ∀ z, η (oneModeWeyl z).toLinearIsometry.toContinuousLinearMap =
      ξ (oneModeWeyl z).toLinearIsometry.toContinuousLinearMap) :
    η = ξ :=
  localNormalExpectation_ext_of_weyl oneModeExponentialVector inner_oneModeExponentialVector
    oneModeExponentialVector_dense η ξ hη hξ hWeyl

end
end BoseEinstein
