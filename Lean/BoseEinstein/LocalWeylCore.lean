import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weyl displacement on the span of exponential vectors

The exponential-vector Gram kernel determines the displacement and yields its
unique unitary extension whenever the exponential vectors have dense span.
-/

namespace BoseEinstein

open scoped InnerProductSpace ComplexConjugate ENNReal Topology

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The scalar in the action of Weyl displacement on an exponential vector. -/
def weylDisplacementScalar (z x : E) : ℂ :=
  Complex.exp (-⟪z, z⟫_ℂ / 2 - ⟪z, x⟫_ℂ)

theorem weylDisplacementScalar_ne_zero (z x : E) :
    weylDisplacementScalar z x ≠ 0 :=
  Complex.exp_ne_zero _

variable (exponential : E → H)
  (inner_exponential : ∀ x y, ⟪exponential x, exponential y⟫_ℂ = Complex.exp ⟪x, y⟫_ℂ)

include inner_exponential in
/-- Translating the arguments and inserting the Weyl scalars preserves the
exponential-vector Gram kernel. -/
theorem inner_shifted_exponential (z x y : E) :
    ⟪weylDisplacementScalar z x • exponential (z + x),
      weylDisplacementScalar z y • exponential (z + y)⟫_ℂ =
    ⟪exponential x, exponential y⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, inner_exponential, inner_exponential]
  change conj (weylDisplacementScalar z x) *
    (weylDisplacementScalar z y * Complex.exp ⟪z + x, z + y⟫_ℂ) = _
  simp only [weylDisplacementScalar, ← Complex.exp_conj, map_sub, map_div₀, map_neg,
    map_ofNat, inner_conj_symm]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [inner_add_left, inner_add_right]
  ring

private def weylCombination (z : E) : (E →₀ ℂ) →ₗ[ℂ] H :=
  Finsupp.linearCombination ℂ (fun x ↦ weylDisplacementScalar z x • exponential (z + x))

include inner_exponential in
private theorem weylCombination_norm (z : E) (c : E →₀ ℂ) :
    ‖weylCombination exponential z c‖ =
      ‖Finsupp.linearCombination ℂ exponential c‖ := by
  have gram_sum (g : E → H) :
      ⟪Finsupp.linearCombination ℂ g c, Finsupp.linearCombination ℂ g c⟫_ℂ =
        c.sum (fun j b ↦ b * c.sum (fun i a ↦ conj a * ⟪g i, g j⟫_ℂ)) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner,
      Finsupp.inner_sum, inner_smul_left, inner_smul_right]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (weylCombination exponential z c),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) (Finsupp.linearCombination ℂ exponential c)]
  simp only [weylCombination, gram_sum, inner_shifted_exponential exponential inner_exponential]

variable [CompleteSpace H]
  (dense : Dense (Submodule.span ℂ (Set.range exponential) : Set H))

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace H] in
include dense in
private theorem exponentialCombination_dense :
    DenseRange (Finsupp.linearCombination ℂ exponential) := by
  change Dense ((LinearMap.range (Finsupp.linearCombination ℂ exponential)) : Set H)
  rwa [Finsupp.range_linearCombination]

private def weylDisplacementIsometry (z : E) : H →ₗᵢ[ℂ] H :=
  (weylCombination exponential z).extendOfIsometry
    (exponentialCombination_dense exponential dense)
    (weylCombination_norm exponential inner_exponential z)

private theorem weylDisplacementIsometry_apply_exponential (z x : E) :
    weylDisplacementIsometry exponential inner_exponential dense z (exponential x) =
      weylDisplacementScalar z x • exponential (z + x) := by
  simpa only [weylDisplacementIsometry, weylCombination, Finsupp.linearCombination_single,
    one_smul] using
    (LinearMap.extendOfIsometry_eq (weylCombination exponential z)
      (exponentialCombination_dense exponential dense)
      (weylCombination_norm exponential inner_exponential z) (Finsupp.single x 1))

private theorem weylDisplacementIsometry_surjective (z : E) :
    Function.Surjective (weylDisplacementIsometry exponential inner_exponential dense z) := by
  let U := weylDisplacementIsometry exponential inner_exponential dense z
  have hSpan : Submodule.span ℂ (Set.range exponential) ≤ LinearMap.range U.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    let c := weylDisplacementScalar z (y - z)
    refine ⟨c⁻¹ • exponential (y - z), ?_⟩
    change U (c⁻¹ • exponential (y - z)) = exponential y
    rw [map_smul, weylDisplacementIsometry_apply_exponential, smul_smul]
    change (c⁻¹ * c) • exponential (z + (y - z)) = exponential y
    rw [inv_mul_cancel₀ (weylDisplacementScalar_ne_zero _ _), one_smul,
      add_comm z, sub_add_cancel]
  have hClosed : IsClosed ((LinearMap.range U.toLinearMap) : Set H) :=
    U.isometry.isClosedEmbedding.isClosed_range
  intro v
  exact hClosed.closure_subset_iff.mpr hSpan (dense v)

/-- Weyl displacement as a unitary on the Hilbert space generated by the
exponential vectors. -/
def weylDisplacement (z : E) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (weylDisplacementIsometry exponential inner_exponential dense z)
    (weylDisplacementIsometry_surjective exponential inner_exponential dense z)

@[simp]
theorem weylDisplacement_apply_exponential (z x : E) :
    weylDisplacement exponential inner_exponential dense z (exponential x) =
      weylDisplacementScalar z x • exponential (z + x) :=
  weylDisplacementIsometry_apply_exponential exponential inner_exponential dense z x

theorem inner_weylDisplacement_exponential (z x y : E) :
    ⟪exponential x, weylDisplacement exponential inner_exponential dense z (exponential y)⟫_ℂ =
      Complex.exp (-⟪z, z⟫_ℂ / 2 - ⟪z, y⟫_ℂ + ⟪x, z⟫_ℂ + ⟪x, y⟫_ℂ) := by
  rw [weylDisplacement_apply_exponential, inner_smul_right, inner_exponential,
    weylDisplacementScalar, ← Complex.exp_add, inner_add_right]
  congr 1
  ring

/-- The vacuum characteristic function is the Gaussian with the Weyl half
variance. -/
theorem vacuum_weylDisplacement (z : E) :
    ⟪exponential 0, weylDisplacement exponential inner_exponential dense z (exponential 0)⟫_ℂ =
      Complex.exp (-⟪z, z⟫_ℂ / 2) := by
  rw [inner_weylDisplacement_exponential]
  simp

/-- A normalized coherent vector obtained from an exponential vector. -/
def weylCoherentVector (x : E) : H :=
  Complex.exp (-⟪x, x⟫_ℂ / 2) • exponential x

theorem inner_weylDisplacement_coherent (z x : E) :
    ⟪weylCoherentVector exponential x,
      weylDisplacement exponential inner_exponential dense z (weylCoherentVector exponential x)⟫_ℂ =
      Complex.exp (-⟪z, z⟫_ℂ / 2 + (⟪x, z⟫_ℂ - ⟪z, x⟫_ℂ)) := by
  simp only [weylCoherentVector, map_smul, inner_smul_left, inner_smul_right,
    inner_weylDisplacement_exponential]
  change Complex.exp (-⟪x, x⟫_ℂ / 2) * (conj (Complex.exp (-⟪x, x⟫_ℂ / 2)) * _) = _
  simp only [← Complex.exp_conj, map_div₀, map_neg, map_ofNat, inner_conj_symm]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

omit [CompleteSpace H] in
include inner_exponential in
@[simp]
theorem inner_weylCoherentVector_self (x : E) :
    ⟪weylCoherentVector exponential x, weylCoherentVector exponential x⟫_ℂ = 1 := by
  simp only [weylCoherentVector, inner_smul_left, inner_smul_right, inner_exponential]
  simp only [← Complex.exp_conj, map_div₀, map_neg, map_ofNat, inner_conj_symm]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace H] in
include dense in
private theorem continuousLinearMap_eq_of_exponential
    (A B : H →L[ℂ] H) (h : ∀ x, A (exponential x) = B (exponential x)) : A = B := by
  have hSpan : Submodule.span ℂ (Set.range exponential) ≤ LinearMap.ker (A - B).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    change (A - B) (exponential x) = 0
    simpa only [sub_apply, sub_eq_zero] using h x
  have hClosed : IsClosed {v : H | A v = B v} := isClosed_eq A.continuous B.continuous
  ext v
  refine hClosed.closure_subset_iff.mpr ?_ (dense v)
  intro x hx
  have hm := hSpan hx
  change (A - B) x = 0 at hm
  change A x = B x
  simpa only [sub_apply, sub_eq_zero] using hm

private theorem weylDisplacementScalar_mul (z w x : E) :
    weylDisplacementScalar w x * weylDisplacementScalar z (w + x) =
      Complex.exp ((⟪w, z⟫_ℂ - ⟪z, w⟫_ℂ) / 2) * weylDisplacementScalar (z + w) x := by
  simp only [weylDisplacementScalar, ← Complex.exp_add, inner_add_left, inner_add_right]
  congr 1
  ring

/-- The Weyl composition relation, with the phase determined by the
antisymmetric part of the one-particle inner product. -/
theorem weylDisplacement_mul (z w : E) (v : H) :
    weylDisplacement exponential inner_exponential dense z
      (weylDisplacement exponential inner_exponential dense w v) =
      Complex.exp ((⟪w, z⟫_ℂ - ⟪z, w⟫_ℂ) / 2) •
        weylDisplacement exponential inner_exponential dense (z + w) v := by
  let W (y : E) := (weylDisplacement exponential inner_exponential dense y).toContinuousLinearEquiv.toContinuousLinearMap
  let A := (W z).comp (W w)
  let B := Complex.exp ((⟪w, z⟫_ℂ - ⟪z, w⟫_ℂ) / 2) • W (z + w)
  have h : A = B := by
    refine continuousLinearMap_eq_of_exponential exponential dense A B (fun x ↦ ?_)
    change weylDisplacement exponential inner_exponential dense z
      (weylDisplacement exponential inner_exponential dense w (exponential x)) =
        Complex.exp ((⟪w, z⟫_ℂ - ⟪z, w⟫_ℂ) / 2) •
          weylDisplacement exponential inner_exponential dense (z + w) (exponential x)
    rw [weylDisplacement_apply_exponential, map_smul, weylDisplacement_apply_exponential,
      weylDisplacement_apply_exponential, smul_smul, smul_smul, weylDisplacementScalar_mul,
      add_assoc]
  exact congrArg (fun L : H →L[ℂ] H ↦ L v) h

/-- Spatially or spectrally orthogonal one-particle increments have trivial
Weyl composition phase. -/
theorem weylDisplacement_add_of_inner_eq_zero (z w : E) (h : ⟪z, w⟫_ℂ = 0) (v : H) :
    weylDisplacement exponential inner_exponential dense (z + w) v =
      weylDisplacement exponential inner_exponential dense z
        (weylDisplacement exponential inner_exponential dense w v) := by
  have h' : ⟪w, z⟫_ℂ = 0 := by rw [← inner_conj_symm, h, map_zero]
  simp [weylDisplacement_mul, h, h']
/-- Along a real line the Weyl displacements form a one-parameter group. -/
theorem weylDisplacement_real_smul_add (z : E) (s t : ℝ) (v : H) :
    weylDisplacement exponential inner_exponential dense ((s : ℂ) • z)
      (weylDisplacement exponential inner_exponential dense ((t : ℂ) • z) v) =
      weylDisplacement exponential inner_exponential dense ((↑(s + t) : ℂ) • z) v := by
  have h : ⟪(t : ℂ) • z, (s : ℂ) • z⟫_ℂ = ⟪(s : ℂ) • z, (t : ℂ) • z⟫_ℂ := by
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  rw [weylDisplacement_mul, h, sub_self, zero_div, Complex.exp_zero, one_smul,
    ← add_smul, ← Complex.ofReal_add]

@[simp]
theorem weylDisplacement_zero (v : H) :
    weylDisplacement exponential inner_exponential dense 0 v = v := by
  let A := (weylDisplacement exponential inner_exponential dense 0).toContinuousLinearEquiv.toContinuousLinearMap
  have h : A = ContinuousLinearMap.id ℂ H :=
    continuousLinearMap_eq_of_exponential exponential dense A _ (fun x ↦ by
      change weylDisplacement exponential inner_exponential dense 0 (exponential x) = exponential x
      simp [weylDisplacementScalar])
  exact congrArg (fun L : H →L[ℂ] H ↦ L v) h
/-- Negating the displacement parameter gives the inverse unitary. -/
theorem weylDisplacement_symm (z : E) (v : H) :
    (weylDisplacement exponential inner_exponential dense z).symm v =
      weylDisplacement exponential inner_exponential dense (-z) v := by
  apply (weylDisplacement exponential inner_exponential dense z).injective
  rw [LinearIsometryEquiv.apply_symm_apply, weylDisplacement_mul]
  simp

theorem inner_weylDisplacement_left (z : E) (u v : H) :
    ⟪weylDisplacement exponential inner_exponential dense z u, v⟫_ℂ =
      ⟪u, weylDisplacement exponential inner_exponential dense (-z) v⟫_ℂ := by
  rw [(weylDisplacement exponential inner_exponential dense z).inner_map_eq_flip,
    weylDisplacement_symm]

/-- Single-mode Fock space in the occupation-number basis. -/
abbrev OneModeFock := lp (fun _ : ℕ ↦ ℂ) 2

/-- The coefficient at occupation number `n` of the unnormalized exponential
vector with parameter `z`. -/
def oneModeExponentialCoefficient (z : ℂ) (n : ℕ) : ℂ :=
  z ^ n / (↑(Real.sqrt (n.factorial : ℝ)) : ℂ)

private theorem oneModeExponentialCoefficient_norm_sq (z : ℂ) (n : ℕ) :
    ‖oneModeExponentialCoefficient z n‖ ^ 2 = (‖z‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  rw [oneModeExponentialCoefficient, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (by positivity),
    ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Single-mode exponential vectors, realized as square-summable occupation
coefficients. -/
def oneModeExponentialVector (z : ℂ) : OneModeFock :=
  ⟨oneModeExponentialCoefficient z, by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, oneModeExponentialCoefficient_norm_sq] using
      (NormedSpace.expSeries_div_hasSum_exp (‖z‖ ^ 2 : ℝ)).summable⟩

@[simp]
theorem oneModeExponentialVector_apply (z : ℂ) (n : ℕ) :
    oneModeExponentialVector z n = oneModeExponentialCoefficient z n := rfl

/-- The occupation coefficients have exponential-vector Gram kernel. -/
theorem inner_oneModeExponentialVector (z w : ℂ) :
    ⟪oneModeExponentialVector z, oneModeExponentialVector w⟫_ℂ = Complex.exp ⟪z, w⟫_ℂ := by
  rw [lp.inner_eq_tsum, Complex.exp_eq_exp_ℂ,
    ← (NormedSpace.expSeries_div_hasSum_exp ⟪z, w⟫_ℂ).tsum_eq]
  apply tsum_congr
  intro n
  rw [oneModeExponentialVector_apply, oneModeExponentialVector_apply,
    RCLike.inner_apply, RCLike.inner_apply]
  change (w ^ n / (↑(Real.sqrt (n.factorial : ℝ)) : ℂ)) *
    conj (z ^ n / (↑(Real.sqrt (n.factorial : ℝ)) : ℂ)) =
      (w * conj z) ^ n / (n.factorial : ℂ)
  rw [map_div₀, map_pow, Complex.conj_ofReal, div_mul_div_comm, mul_pow,
    ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

/-- The coherent overlap has an entire power series whose coefficients are
the conjugated occupation coordinates divided by square roots of factorials. -/
theorem hasFPowerSeriesOnBall_oneModeExponential_overlap (v : OneModeFock) :
    HasFPowerSeriesOnBall (fun y ↦ ⟪v, oneModeExponentialVector y⟫_ℂ)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ conj (v n) / (↑(Real.sqrt (n.factorial : ℝ)) : ℂ))) 0 ⊤ := by
  let c (n : ℕ) := conj (v n) / (↑(Real.sqrt (n.factorial : ℝ)) : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hCoeff (y : ℂ) (n : ℕ) :
      p n (fun _ ↦ y) = ⟪v n, oneModeExponentialVector y n⟫_ℂ := by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, RCLike.inner_apply,
      oneModeExponentialVector_apply]
    simp only [c, oneModeExponentialCoefficient, smul_eq_mul]
    ring
  have hRadius : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    have hMul := lp.summable_mul (p := 2) (q := 2)
      (by rw [Real.holderConjugate_iff]; norm_num) v (oneModeExponentialVector (↑(r : ℝ) : ℂ))
    refine hMul.congr (fun n ↦ ?_)
    have hn := congrArg norm (hCoeff (↑(r : ℝ) : ℂ) n)
    change ‖FormalMultilinearSeries.ofScalars ℂ c n (fun _ ↦ (↑(r : ℝ) : ℂ))‖ = _ at hn
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_mul,
      norm_pow, Complex.norm_real,
      RCLike.inner_apply, Complex.norm_conj] at hn
    have hrNorm : ‖(r : ℝ)‖ = (r : ℝ) := Real.norm_of_nonneg r.coe_nonneg
    rw [hrNorm] at hn
    rw [FormalMultilinearSeries.ofScalars_norm, hn, mul_comm]
  exact ⟨hRadius.ge, by simp, fun {y} _ ↦ by
    change HasSum (fun n ↦ p n (fun _ ↦ y)) ⟪v, oneModeExponentialVector (0 + y)⟫_ℂ
    simpa only [zero_add, hCoeff] using lp.hasSum_inner (𝕜 := ℂ) v (oneModeExponentialVector y)⟩

private theorem oneMode_eq_zero_of_inner_exponential_eq_zero (v : OneModeFock)
    (h : ∀ y : ℂ, ⟪v, oneModeExponentialVector y⟫_ℂ = 0) : v = 0 := by
  let c (n : ℕ) := conj (v n) / (↑(Real.sqrt (n.factorial : ℝ)) : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hz : p = 0 :=
    (hasFPowerSeriesOnBall_oneModeExponential_overlap v).hasFPowerSeriesAt.eq_zero_of_eventually
      (Filter.Eventually.of_forall h)
  ext n
  have hn := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n (fun _ ↦ 1)) hz
  have hc : c n = 0 := by
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul,
      mul_one, FormalMultilinearSeries.zero_apply, zero_apply] using hn
  have hFact : (↑(Real.sqrt (n.factorial : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt (n.factorial : ℝ) ≠ 0 from by positivity)
  simpa [c, div_eq_zero_iff, hFact] using hc

/-- The exponential family is total in the single-mode occupation space. -/
theorem oneModeExponentialVector_dense :
    Dense (Submodule.span ℂ (Set.range oneModeExponentialVector) : Set OneModeFock) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure]
  have hOrtho : (Submodule.span ℂ (Set.range oneModeExponentialVector))ᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    refine oneMode_eq_zero_of_inner_exponential_eq_zero v (fun y ↦ ?_)
    have hy : oneModeExponentialVector y ∈ Submodule.span ℂ (Set.range oneModeExponentialVector) :=
      Submodule.subset_span (Set.mem_range_self y)
    exact Submodule.inner_left_of_mem_orthogonal hy hv
  rw [hOrtho, Submodule.bot_orthogonal_eq_top]

/-- Single-mode Weyl displacement on the full occupation Hilbert space. -/
def oneModeWeyl (z : ℂ) : OneModeFock ≃ₗᵢ[ℂ] OneModeFock :=
  weylDisplacement oneModeExponentialVector inner_oneModeExponentialVector
    oneModeExponentialVector_dense z

/-- The generating function for a displaced number vector. -/
theorem inner_oneModeWeyl_single_exponential (z y : ℂ) (n : ℕ) :
    ⟪oneModeWeyl z (lp.single 2 n (1 : ℂ)), oneModeExponentialVector y⟫_ℂ =
      weylDisplacementScalar (-z) y * oneModeExponentialCoefficient (y - z) n := by
  rw [oneModeWeyl, inner_weylDisplacement_left, weylDisplacement_apply_exponential,
    inner_smul_right, lp.inner_single_left, RCLike.inner_apply]
  simp [sub_eq_add_neg, add_comm]

end

end BoseEinstein








