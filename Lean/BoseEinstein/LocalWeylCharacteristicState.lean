import BoseEinstein.LocalWeylCharacteristicOperator
import BoseEinstein.LocalWeylFrame

/-!
# The Husimi and Weyl identity on the finite-mode Hilbert space

The coherent Fourier kernel extends from finite superpositions of
exponential vectors to arbitrary vector matrix coefficients.
-/

namespace BoseEinstein

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

noncomputable section

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem continuous_exponential_of_gram (exponential : EuclideanSpace ℂ ι → H)
    (gram : ∀ x y, ⟪exponential x, exponential y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ) :
    Continuous exponential := by
  rw [continuous_iff_continuousAt]
  intro u
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let k (v : EuclideanSpace ℂ ι) : ℝ :=
    (Complex.exp ⟪v, v⟫_ℂ - Complex.exp ⟪v, u⟫_ℂ -
      (Complex.exp ⟪u, v⟫_ℂ - Complex.exp ⟪u, u⟫_ℂ)).re
  have hK (v : EuclideanSpace ℂ ι) : ‖exponential v - exponential u‖ = Real.sqrt (k v) := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [gram, k]
    rfl
  have hc : Continuous (fun v ↦ Real.sqrt (k v)) := by unfold k; fun_prop
  have hk0 : Real.sqrt (k u) = 0 := by simp [k]
  simpa only [ContinuousAt, hk0, hK] using hc.continuousAt (x := u)

private def husimiWeight (z : ι → ℂ) : ℝ :=
  ∏ i, Real.exp (-‖z i‖ ^ 2) / Real.pi

private theorem husimiWeight_nonneg (z : ι → ℂ) : 0 ≤ husimiWeight z :=
  Finset.prod_nonneg (fun _ _ ↦ div_nonneg (Real.exp_pos _).le Real.pi_pos.le)

private def husimiPhase (α : EuclideanSpace ℂ ι) (z : ι → ℂ) : ℂ :=
  Complex.exp (⟪WithLp.toLp 2 z, α⟫_ℂ - ⟪α, WithLp.toLp 2 z⟫_ℂ)

/-- The coherent-state analyzing coefficient, with the square root of the
Gaussian reference density incorporated in the coefficient. -/
private def husimiFrame (exponential : EuclideanSpace ℂ ι → H) (z : ι → ℂ) :
    H →L[ℂ] ℂ :=
  (Real.sqrt (husimiWeight z) : ℂ) • innerSL ℂ (exponential (WithLp.toLp 2 z))

private theorem frameFourierIntegrand_husimiFrame (exponential : EuclideanSpace ℂ ι → H)
    (α : EuclideanSpace ℂ ι) (u v : H) (z : ι → ℂ) :
    frameFourierIntegrand (husimiFrame exponential) (husimiPhase α) u v z =
      husimiFourierIntegrand exponential α u v z := by
  have hw : (husimiWeight z : ℂ) = ∏ i, Complex.exp (-(‖z i‖ ^ 2 : ℝ)) / Real.pi := by
    simp [husimiWeight, Complex.ofReal_prod, Complex.ofReal_exp]
  have hs : (Real.sqrt (husimiWeight z) : ℂ) ^ 2 = (husimiWeight z : ℂ) := by
    exact_mod_cast Real.sq_sqrt (husimiWeight_nonneg z)
  simp only [frameFourierIntegrand, husimiFrame, husimiFourierIntegrand, husimiPhase,
    smul_apply, smul_eq_mul, innerSL_apply_apply, map_mul,
    Complex.conj_ofReal, inner_conj_symm, ← hw]
  linear_combination (⟪u, exponential (WithLp.toLp 2 z)⟫_ℂ *
    ⟪exponential (WithLp.toLp 2 z), v⟫_ℂ *
    Complex.exp (⟪WithLp.toLp 2 z, α⟫_ℂ - ⟪α, WithLp.toLp 2 z⟫_ℂ)) * hs

private theorem husimiFrame_sq (exponential : EuclideanSpace ℂ ι → H) (x : H) (z : ι → ℂ) :
    (‖husimiFrame exponential z x‖ ^ 2 : ℂ) = husimiFourierIntegrand exponential 0 x x z := by
  rw [← frameFourierIntegrand_husimiFrame]
  simp only [frameFourierIntegrand, husimiPhase, inner_zero_right, inner_zero_left, sub_self,
    Complex.exp_zero, mul_one]
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

variable [CompleteSpace H] (exponential : EuclideanSpace ℂ ι → H)
  (gram : ∀ x y, ⟪exponential x, exponential y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)
  (dense : Dense (Submodule.span ℂ (Set.range exponential) : Set H))

include gram dense in
private theorem integral_husimi_span_weyl (α : EuclideanSpace ℂ ι) {x y : H}
    (hx : x ∈ Submodule.span ℂ (Set.range exponential))
    (hy : y ∈ Submodule.span ℂ (Set.range exponential)) :
    (∫ z, husimiFourierIntegrand exponential α x y z) =
      Complex.exp (-⟪α, α⟫_ℂ / 2) * ⟪x, weylDisplacement exponential gram dense α y⟫_ℂ := by
  rw [← Finsupp.range_linearCombination] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [← Finset.sum_coe_sort a.support (fun i ↦ a i • exponential i),
    ← Finset.sum_coe_sort b.support (fun i ↦ b i • exponential i)]
  exact
    integral_husimi_sum_exponential_weyl exponential gram dense α
      (fun i : a.support ↦ (i : EuclideanSpace ℂ ι)) (fun i : b.support ↦ (i : EuclideanSpace ℂ ι))
      (fun i ↦ a i) (fun i ↦ b i)

include gram dense in
private theorem lintegral_husimiFrame_span (x : H)
    (hx : x ∈ Submodule.span ℂ (Set.range exponential)) :
    (∫⁻ z, ENNReal.ofReal (‖husimiFrame exponential z x‖ ^ 2)) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hInt : (∫ z, ‖husimiFrame exponential z x‖ ^ 2) = ‖x‖ ^ 2 := by
    let m : ℝ := ∫ z, ‖husimiFrame exponential z x‖ ^ 2
    have hC : (m : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [m]
      rw [← integral_complex_ofReal]
      have hPoint (z : ι → ℂ) : Complex.ofReal (‖husimiFrame exponential z x‖ ^ 2) =
          husimiFourierIntegrand exponential 0 x x z := by
        rw [Complex.ofReal_pow, husimiFrame_sq]
      rw [integral_congr_ae (Eventually.of_forall hPoint)]
      have h := integral_husimi_span_weyl exponential gram dense 0 hx hx
      rw [inner_zero_left, neg_zero, zero_div, Complex.exp_zero, one_mul, weylDisplacement_zero] at h
      have hSelf : ⟪x, x⟫_ℂ = Complex.ofReal (‖x‖ ^ 2) := by
        apply Complex.ext
        · exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
        · exact inner_self_im (𝕜 := ℂ) x
      exact h.trans hSelf
    exact Complex.ofReal_injective hC
  have hIntegrable : Integrable (fun z ↦ ‖husimiFrame exponential z x‖ ^ 2) := by
    by_cases h : x = 0
    · simp [h]
    · exact Integrable.of_integral_ne_zero (by rw [hInt]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr h))
  rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable
    (Eventually.of_forall (fun _ ↦ sq_nonneg _)), hInt]

include gram dense in
/-- The finite-mode Husimi Fourier transform between arbitrary vectors equals
the Weyl matrix coefficient times the Gaussian measurement factor. -/
theorem integral_husimi_weyl (α : EuclideanSpace ℂ ι) (x y : H) :
    (∫ z, husimiFourierIntegrand exponential α x y z) =
      Complex.exp (-⟪α, α⟫_ℂ / 2) * ⟪x, weylDisplacement exponential gram dense α y⟫_ℂ := by
  have hLp : Continuous (WithLp.toLp 2 : (ι → ℂ) → EuclideanSpace ℂ ι) := PiLp.continuous_toLp _ _
  have hExp := continuous_exponential_of_gram exponential gram
  have hWeight : Continuous (husimiWeight : (ι → ℂ) → ℝ) := by unfold husimiWeight; fun_prop
  have hMeas (v : H) : Measurable (fun z ↦ husimiFrame exponential z v) := by
    change Measurable (fun z ↦ (Real.sqrt (husimiWeight z) : ℂ) *
      ⟪exponential (WithLp.toLp 2 z), v⟫_ℂ)
    exact (show Continuous _ by fun_prop).measurable
  have hPhase : Continuous (husimiPhase α) := by unfold husimiPhase; fun_prop
  have hNorm (z : ι → ℂ) : ‖husimiPhase α z‖ = 1 := by
    rw [husimiPhase, Complex.norm_exp, Complex.sub_re]
    have h : (⟪WithLp.toLp 2 z, α⟫_ℂ).re = (⟪α, WithLp.toLp 2 z⟫_ℂ).re := by
      rw [← inner_conj_symm α (WithLp.toLp 2 z), Complex.conj_re]
    rw [h, sub_self, Real.exp_zero]
  let Q (p : H × H) := ∫ z, husimiFourierIntegrand exponential α p.1 p.2 z
  let R (p : H × H) :=
    Complex.exp (-⟪α, α⟫_ℂ / 2) * ⟪p.1, weylDisplacement exponential gram dense α p.2⟫_ℂ
  have hQ : Continuous Q := by
    simpa only [Q, frameFourierIntegrand_husimiFrame] using
      continuous_frameFourierIntegral (μ := volume) (husimiFrame exponential) hMeas dense
        (lintegral_husimiFrame_span exponential gram dense) (husimiPhase α) hPhase.measurable hNorm
  have hR : Continuous R := by
    let U := weylDisplacement exponential gram dense α
    have hU := U.continuous
    change Continuous (fun p : H × H ↦ Complex.exp (-⟪α, α⟫_ℂ / 2) * ⟪p.1, U p.2⟫_ℂ)
    fun_prop
  exact (isClosed_eq hQ hR).closure_subset_iff.mpr
    (fun p hp ↦ integral_husimi_span_weyl exponential gram dense α hp.1 hp.2)
    ((dense.prod dense) (x, y))

end

end BoseEinstein
