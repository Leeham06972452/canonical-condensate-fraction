import BoseEinstein.LocalNeumannRectanglePairing
import BoseEinstein.CanonicalTerminalColumnKinetic

/-! # Local Neumann kinetic Bessel inequality -/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Cartesian Lebesgue measure inside the local rectangle. -/
abbrev localNeumannRectangleMeasure (o : ι → ℝ) (l : ℝ) : Measure (ι → ℝ) :=
  volume.restrict (localNeumannRectangle o l)

omit [Fintype ι] in
private theorem isCompact_neumannRectangle (o : ι → ℝ) (l : ℝ) :
    IsCompact (localNeumannRectangle o l) := isCompact_univ_pi (fun _ ↦ isCompact_Icc)

private instance finite_neumannRectangle (o : ι → ℝ) (l : ℝ) :
    IsFiniteMeasure (localNeumannRectangleMeasure o l) := by
  constructor
  rw [localNeumannRectangleMeasure, Measure.restrict_apply_univ]
  exact (isCompact_neumannRectangle o l).measure_lt_top

private theorem memLp_neumannRectangle {o : ι → ℝ} {l : ℝ} {g : (ι → ℝ) → ℂ}
    (hg : Continuous g) : MemLp g 2 (localNeumannRectangleMeasure o l) := by
  obtain ⟨C, hC⟩ := (isCompact_neumannRectangle o l).exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_mem (isCompact_neumannRectangle o l).measurableSet).mono hC)

private theorem integral_neumannRectangle_prod (o : ι → ℝ) {l : ℝ} (hl : 0 ≤ l)
    (f : ι → ℝ → ℝ) :
    (∫ x in localNeumannRectangle o l, ∏ i, f i (x i)) = ∏ i, ∫ t in o i..o i + l, f i t := by
  rw [localNeumannRectangle, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hl), integral_Icc_eq_integral_Ioc]

private theorem continuous_neumannRectangleMode (o : ι → ℝ) (l : ℝ) (k : ι → ℕ) :
    Continuous (localNeumannRectangleMode o l k) :=
  continuous_finsetProd _ fun i _ ↦
    (continuous_normalizedLocalNeumannCosine _ _ _).comp (continuous_apply i)

/-- The normalized cosine tensors as actual local complex `L²` vectors. -/
def localNeumannRectangleModeL2 (o : ι → ℝ) (l : ℝ) (k : ι → ℕ) :
    Lp ℂ 2 (localNeumannRectangleMeasure o l) :=
  (memLp_neumannRectangle (Complex.continuous_ofReal.comp (continuous_neumannRectangleMode o l k))).toLp
    (fun x ↦ (localNeumannRectangleMode o l k x : ℂ))

theorem ae_localNeumannRectangleModeL2 (o : ι → ℝ) (l : ℝ) (k : ι → ℕ) :
    (localNeumannRectangleModeL2 o l k : (ι → ℝ) → ℂ) =ᵐ[localNeumannRectangleMeasure o l]
      fun x ↦ (localNeumannRectangleMode o l k x : ℂ) :=
  MemLp.coeFn_toLp _

theorem orthonormal_localNeumannRectangleModeL2 (o : ι → ℝ) {l : ℝ} (hl : 0 < l) :
    Orthonormal ℂ (localNeumannRectangleModeL2 o l) := by
  classical
  rw [orthonormal_iff_ite]
  intro k q
  rw [L2.inner_def]
  have hInt : (∫ x, ⟪(localNeumannRectangleModeL2 o l k) x, (localNeumannRectangleModeL2 o l q) x⟫_ℂ
      ∂localNeumannRectangleMeasure o l) =
        ∫ x in localNeumannRectangle o l,
          (↑(localNeumannRectangleMode o l k x * localNeumannRectangleMode o l q x) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [ae_localNeumannRectangleModeL2 o l k, ae_localNeumannRectangleModeL2 o l q]
      with x hx hy
    rw [hx, hy, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [hInt, integral_complex_ofReal (μ := localNeumannRectangleMeasure o l)
    (f := fun x ↦ localNeumannRectangleMode o l k x * localNeumannRectangleMode o l q x)]
  have hProd : (∫ x in localNeumannRectangle o l,
      localNeumannRectangleMode o l k x * localNeumannRectangleMode o l q x) =
        ∏ i, if k i = q i then 1 else 0 := by
    simp only [localNeumannRectangleMode, ← Finset.prod_mul_distrib]
    rw [integral_neumannRectangle_prod o hl.le (fun i t ↦ normalizedLocalNeumannCosine (o i) l (k i) t *
      normalizedLocalNeumannCosine (o i) l (q i) t)]
    simp_rw [integral_normalizedLocalNeumannCosine_mul _ hl]
  rw [hProd]
  by_cases hkq : k = q
  · subst q
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hkq
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), ite_eq_right hkq, Complex.ofReal_zero]

variable [DecidableEq ι]

private theorem partial_neumannRectangle_eq_prod (o : ι → ℝ) (l : ℝ) (k : ι → ℕ)
    (j : ι) (x : ι → ℝ) : localNeumannRectangleModePartial o l k j x =
      ∏ i, if i = j then deriv (normalizedLocalNeumannCosine (o i) l (k i)) (x i)
        else normalizedLocalNeumannCosine (o i) l (k i) (x i) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ite_eq_left rfl]
  unfold localNeumannRectangleModePartial
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ (ite_eq_right (Finset.ne_of_mem_erase hi)).symm

private theorem integral_neumannRectanglePartial_mul (o : ι → ℝ) {l : ℝ} (hl : 0 < l)
    (k q : ι → ℕ) (j : ι) :
    (∫ x in localNeumannRectangle o l,
      localNeumannRectangleModePartial o l k j x * localNeumannRectangleModePartial o l q j x) =
        if k = q then (Real.pi * (k j : ℝ) / l) ^ 2 else 0 := by
  simp only [partial_neumannRectangle_eq_prod, ← Finset.prod_mul_distrib]
  let g (p : ι → ℕ) (i : ι) (t : ℝ) := if i = j then
    deriv (normalizedLocalNeumannCosine (o i) l (p i)) t else normalizedLocalNeumannCosine (o i) l (p i) t
  rw [integral_neumannRectangle_prod o hl.le (fun i t ↦ g k i t * g q i t)]
  have h (i : ι) : (∫ t in o i..o i + l, g k i t * g q i t) =
      if k i = q i then (if i = j then (Real.pi * (k i : ℝ) / l) ^ 2 else 1) else 0 := by
    by_cases hi : i = j
    · simpa only [g, ite_eq_left hi] using integral_deriv_normalizedLocalNeumannCosine_mul (o i) hl (k i) (q i)
    · simpa only [g, ite_eq_right hi] using integral_normalizedLocalNeumannCosine_mul (o i) hl (k i) (q i)
  simp_rw [h]
  by_cases hkq : k = q
  · subst q
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single j, ite_eq_left rfl]
    · exact fun i _ hi ↦ ite_eq_right hi
    · exact fun h ↦ (h (Finset.mem_univ j)).elim
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hkq
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), ite_eq_right hkq]

private theorem continuous_neumannRectanglePartial (o : ι → ℝ) (l : ℝ) (k : ι → ℕ) (j : ι) :
    Continuous (localNeumannRectangleModePartial o l k j) :=
  (continuous_finsetProd _ fun i _ ↦
    (continuous_normalizedLocalNeumannCosine _ _ _).comp (continuous_apply i)).mul
      ((continuous_deriv_normalizedLocalNeumannCosine _ _ _).comp (continuous_apply j))

private def neumannDerivativeUnit (o : ι → ℝ) (l : ℝ) (j : ι) (k : {k : ι → ℕ // k j ≠ 0})
    (x : ι → ℝ) : ℝ := (Real.pi * (k.val j : ℝ) / l)⁻¹ * localNeumannRectangleModePartial o l k j x

private def neumannDerivativeUnitL2 (o : ι → ℝ) (l : ℝ) (j : ι) (k : {k : ι → ℕ // k j ≠ 0}) :
    Lp ℂ 2 (localNeumannRectangleMeasure o l) :=
  (memLp_neumannRectangle (Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_neumannRectanglePartial o l k j)))).toLp
      (fun x ↦ (neumannDerivativeUnit o l j k x : ℂ))

private theorem ae_neumannDerivativeUnitL2 (o : ι → ℝ) (l : ℝ) (j : ι) (k : {k : ι → ℕ // k j ≠ 0}) :
    (neumannDerivativeUnitL2 o l j k : (ι → ℝ) → ℂ) =ᵐ[localNeumannRectangleMeasure o l]
      fun x ↦ (neumannDerivativeUnit o l j k x : ℂ) := MemLp.coeFn_toLp _

private theorem orthonormal_neumannDerivativeUnitL2 (o : ι → ℝ) {l : ℝ} (hl : 0 < l) (j : ι) :
    Orthonormal ℂ (neumannDerivativeUnitL2 o l j) := by
  classical
  rw [orthonormal_iff_ite]
  intro k q
  rw [L2.inner_def]
  have hInt : (∫ x, ⟪(neumannDerivativeUnitL2 o l j k) x, (neumannDerivativeUnitL2 o l j q) x⟫_ℂ
      ∂localNeumannRectangleMeasure o l) =
        ∫ x in localNeumannRectangle o l,
          (↑(neumannDerivativeUnit o l j k x * neumannDerivativeUnit o l j q x) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [ae_neumannDerivativeUnitL2 o l j k, ae_neumannDerivativeUnitL2 o l j q]
      with x hx hy
    rw [hx, hy, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [hInt, integral_complex_ofReal (μ := localNeumannRectangleMeasure o l)
    (f := fun x ↦ neumannDerivativeUnit o l j k x * neumannDerivativeUnit o l j q x)]
  simp only [neumannDerivativeUnit, mul_mul_mul_comm _ (localNeumannRectangleModePartial o l k j _),
    integral_const_mul, integral_neumannRectanglePartial_mul o hl]
  by_cases h : k = q
  · subst q
    have hω : Real.pi * (k.val j : ℝ) / l ≠ 0 := by
      exact (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero k.property))) hl).ne'
    rw [ite_eq_left rfl, ite_eq_left rfl, ← pow_two, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hω), Complex.ofReal_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (Subtype.ext h')), mul_zero, Complex.ofReal_zero]

set_option maxHeartbeats 650000 in
/-- Finite Neumann energy Bessel inequality for a smooth test on a bounded
Cartesian rectangle. The test has no periodic or zero boundary condition. -/
theorem localNeumannRectangle_kineticBessel (o : ι → ℝ) {l : ℝ} (hl : 0 < l)
    (U : Finset (ι → ℕ)) (f : (ι → ℝ) → ℂ) (hf : ContDiff ℝ 1 f) :
    (∑ k ∈ U, (∑ j, (Real.pi * (k j : ℝ) / l) ^ 2) *
      ‖∫ x in localNeumannRectangle o l, (localNeumannRectangleMode o l k x : ℂ) * f x‖ ^ 2) ≤
        ∑ j, ∫ x in localNeumannRectangle o l, ‖fderiv ℝ f x (Pi.single j 1)‖ ^ 2 := by
  classical
  let c (k : ι → ℕ) := ∫ x in localNeumannRectangle o l, localNeumannRectangleMode o l k x • f x
  have hc (k : ι → ℕ) : c k =
      ∫ x in localNeumannRectangle o l, (localNeumannRectangleMode o l k x : ℂ) * f x := by
    simp only [c, Complex.real_smul]
  simp_rw [← hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  let d (x : ι → ℝ) := fderiv ℝ f x (Pi.single j 1)
  let hd : MemLp d 2 (localNeumannRectangleMeasure o l) :=
    memLp_neumannRectangle ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  let w := hd.toLp d
  let ω (k : ι → ℕ) := Real.pi * (k j : ℝ) / l
  let P : Finset {k : ι → ℕ // k j ≠ 0} := U.subtype (fun k ↦ k j ≠ 0)
  have hB := (orthonormal_neumannDerivativeUnitL2 o hl j).sum_inner_products_le (s := P) w
  have hw : ‖w‖ ^ 2 = ∫ x in localNeumannRectangle o l, ‖d x‖ ^ 2 := by
    rw [← integral_lp_norm_sq]
    exact integral_congr_ae (hd.coeFn_toLp.mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx)
  rw [hw] at hB
  have hI (k : {k : ι → ℕ // k j ≠ 0}) : ⟪neumannDerivativeUnitL2 o l j k, w⟫_ℂ = ω k • c k := by
    rw [L2.inner_def]
    have hEq : (∫ x, ⟪neumannDerivativeUnitL2 o l j k x, w x⟫_ℂ ∂localNeumannRectangleMeasure o l) =
        ∫ x in localNeumannRectangle o l, neumannDerivativeUnit o l j k x • d x := by
      apply integral_congr_ae
      filter_upwards [ae_neumannDerivativeUnitL2 o l j k, hd.coeFn_toLp] with x hx hy
      rw [hx, hy, RCLike.inner_apply, Complex.conj_ofReal, Complex.real_smul, mul_comm]
    rw [hEq]
    simp only [neumannDerivativeUnit, mul_smul, integral_smul, d,
      localNeumannRectangle_coordinate_pairing o hl k j f hf]
    change (ω k)⁻¹ • (ω k) ^ 2 • c k = _
    have hω : ω k ≠ 0 :=
      (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero k.property))) hl).ne'
    rw [← mul_smul, pow_two, inv_mul_cancel_left₀ hω]
  simp_rw [hI, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hB
  rw [Finset.sum_subtype_eq_sum_filter (s := U) (p := fun k ↦ k j ≠ 0)
    (fun k ↦ ω k ^ 2 * ‖c k‖ ^ 2)] at hB
  rw [Finset.sum_filter_of_ne] at hB
  · exact hB
  · intro k _ hk hzero
    exact hk (by simp [ω, hzero])

end
end BoseEinstein
