import BoseEinstein.LocalNeumannCubeForm

/-! # Neumann Green identity on Cartesian products of intervals -/

namespace BoseEinstein

open Function MeasureTheory Set
open scoped ENNReal Interval

noncomputable section

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Local closed rectangle with one interval for each Cartesian direction. -/
def localNeumannRectangle (o : ι → ℝ) (l : ℝ) : Set (ι → ℝ) :=
  univ.pi (fun i ↦ Icc (o i) (o i + l))

/-- Normalized Neumann cosine tensor on a finite Cartesian product. -/
def localNeumannRectangleMode (o : ι → ℝ) (l : ℝ) (k : ι → ℕ) (x : ι → ℝ) : ℝ :=
  ∏ i, normalizedLocalNeumannCosine (o i) l (k i) (x i)

/-- Derivative factor of a normalized product cosine in one direction. -/
def localNeumannRectangleModePartial (o : ι → ℝ) (l : ℝ) (k : ι → ℕ) (j : ι)
    (x : ι → ℝ) : ℝ :=
  (∏ i ∈ Finset.univ.erase j, normalizedLocalNeumannCosine (o i) l (k i) (x i)) *
    deriv (normalizedLocalNeumannCosine (o j) l (k j)) (x j)

theorem continuous_normalizedLocalNeumannCosine (a l : ℝ) (n : ℕ) :
    Continuous (normalizedLocalNeumannCosine a l n) :=
  continuous_const.mul (continuous_localNeumannCosine a l n)

private theorem deriv_normalizedLocalNeumannCosine_eq (a l : ℝ) (n : ℕ) (t : ℝ) :
    deriv (normalizedLocalNeumannCosine a l n) t =
      (Real.sqrt (localNeumannCosineNormSq l n))⁻¹ * deriv (localNeumannCosine a l n) t :=
  deriv_const_mul _ (hasDerivAt_localNeumannCosine a l n t).differentiableAt

theorem continuous_deriv_normalizedLocalNeumannCosine (a l : ℝ) (n : ℕ) :
    Continuous (deriv (normalizedLocalNeumannCosine a l n)) := by
  rw [show deriv (normalizedLocalNeumannCosine a l n) = _ from
    funext (deriv_normalizedLocalNeumannCosine_eq a l n)]
  exact continuous_const.mul (continuous_deriv_localNeumannCosine a l n)

theorem normalizedLocalNeumannCosine_gradient_pairing
    (a : ℝ) {l : ℝ} (hl : 0 < l) (n : ℕ) (f : ℝ → F)
    (hfd : Differentiable ℝ f) (hfc : Continuous (deriv f)) :
    (∫ t in a..(a + l), deriv (normalizedLocalNeumannCosine a l n) t • deriv f t) =
      (Real.pi * (n : ℝ) / l) ^ 2 • ∫ t in a..(a + l), normalizedLocalNeumannCosine a l n t • f t := by
  simp only [deriv_normalizedLocalNeumannCosine_eq, normalizedLocalNeumannCosine,
    mul_smul, intervalIntegral.integral_smul, localNeumannCosine_gradient_pairing a hl n f hfd hfc]
  exact smul_comm _ _ _

omit [DecidableEq ι] in
private theorem rectProbability_eq (o : ι → ℝ) {l : ℝ} (hl : 0 < l) :
    Measure.pi (fun j ↦ localIntervalProbability (o j) l) =
      ((ENNReal.ofReal l)⁻¹ ^ Fintype.card ι) •
        (volume : Measure (ι → ℝ)).restrict (localNeumannRectangle o l) := by
  let hProb (j : ι) : IsProbabilityMeasure (localIntervalProbability (o j) l) :=
    isProbabilityMeasure_localInterval (o j) hl
  rw [localNeumannRectangle, volume_pi, Measure.restrict_pi_pi]
  refine Measure.pi_eq (fun s _ ↦ ?_)
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [localIntervalProbability, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

omit [DecidableEq ι] [CompleteSpace F] in
private theorem integral_rectProbability_eq (o : ι → ℝ) {l : ℝ} (hl : 0 < l) (f : (ι → ℝ) → F) :
    (∫ x, f x ∂Measure.pi (fun j ↦ localIntervalProbability (o j) l)) =
      (l ^ Fintype.card ι)⁻¹ • ∫ x in localNeumannRectangle o l, f x := by
  rw [rectProbability_eq o hl, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hl.le, inv_pow]

omit [CompleteSpace F] in
private theorem integral_rectProbability_eq_line (o : ι → ℝ) {l : ℝ} (hl : 0 < l)
    (j : ι) {g : (ι → ℝ) → F} (hg : Continuous g) :
    (∫ x, g x ∂Measure.pi (fun i ↦ localIntervalProbability (o i) l)) =
      ∫ x, ∫ t, g (Function.update x j t) ∂localIntervalProbability (o j) l
        ∂Measure.pi (fun i ↦ localIntervalProbability (o i) l) := by
  let μi (i : ι) := localIntervalProbability (o i) l
  let μ := Measure.pi μi
  let hProb (i : ι) : IsProbabilityMeasure (μi i) := isProbabilityMeasure_localInterval (o i) hl
  let R (z : (ι → ℝ) × ℝ) := Function.update z.1 j z.2
  have hR : MeasurePreserving R (μ.prod (μi j)) μ := measurePreserving_coordinate_resample μi j
  have hI : Integrable g μ := by
    change Integrable g (Measure.pi (fun i ↦ localIntervalProbability (o i) l))
    rw [rectProbability_eq o hl]
    have hK : IsCompact (localNeumannRectangle o l) := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
    exact (hg.continuousOn.integrableOn_compact hK).smul_measure
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by simpa using hl)))
  have hMap := hR.map_eq
  have hInt := integral_map (μ := μ.prod (μi j)) hR.measurable.aemeasurable
    (hMap.symm ▸ hI.aestronglyMeasurable)
  rw [hMap] at hInt
  exact hInt.trans (integral_prod (g ∘ R) (hR.integrable_comp_of_integrable hI))

set_option maxHeartbeats 550000 in
/-- The gradient pairing in any Cartesian coordinate is diagonal against the
normalized cosine tensors. The smooth test is unrestricted on the faces. -/
theorem localNeumannRectangle_coordinate_pairing (o : ι → ℝ) {l : ℝ} (hl : 0 < l)
    (k : ι → ℕ) (j : ι) (f : (ι → ℝ) → F) (hf : ContDiff ℝ 1 f) :
    (∫ x in localNeumannRectangle o l,
      localNeumannRectangleModePartial o l k j x • fderiv ℝ f x (Pi.single j 1)) =
        (Real.pi * (k j : ℝ) / l) ^ 2 •
          ∫ x in localNeumannRectangle o l, localNeumannRectangleMode o l k x • f x := by
  let φ := localNeumannRectangleMode o l k
  let ψ := localNeumannRectangleModePartial o l k j
  let r (x : ι → ℝ) := ∏ i ∈ Finset.univ.erase j, normalizedLocalNeumannCosine (o i) l (k i) (x i)
  let β := (Real.pi * (k j : ℝ) / l) ^ 2
  let D (x : ι → ℝ) := fderiv ℝ f x (Pi.single j 1)
  let μ := Measure.pi (fun i ↦ localIntervalProbability (o i) l)
  have hC (i : ι) : Continuous (fun x : ι → ℝ ↦ normalizedLocalNeumannCosine (o i) l (k i) (x i)) :=
    (continuous_normalizedLocalNeumannCosine _ _ _).comp (continuous_apply i)
  have hφ : Continuous φ := continuous_finsetProd _ (fun i _ ↦ hC i)
  have hψ : Continuous ψ := (continuous_finsetProd _ (fun i _ ↦ hC i)).mul
    ((continuous_deriv_normalizedLocalNeumannCosine _ _ _).comp (continuous_apply j))
  have hD : Continuous D := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hUpd (x : ι → ℝ) (t : ℝ) : r (Function.update x j t) = r x := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hφUpd (x : ι → ℝ) (t : ℝ) : φ (Function.update x j t) =
      r x * normalizedLocalNeumannCosine (o j) l (k j) t := by
    unfold φ localNeumannRectangleMode
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), update_self]
    exact congrArg (· * normalizedLocalNeumannCosine (o j) l (k j) t) (hUpd x t)
  have hψUpd (x : ι → ℝ) (t : ℝ) : ψ (Function.update x j t) =
      r x * deriv (normalizedLocalNeumannCosine (o j) l (k j)) t := by
    change r (Function.update x j t) * deriv (normalizedLocalNeumannCosine (o j) l (k j))
      ((Function.update x j t) j) = _
    rw [hUpd, update_self]
  have h (x : ι → ℝ) :
      (∫ t, ψ (Function.update x j t) • D (Function.update x j t) ∂localIntervalProbability (o j) l) =
        β • ∫ t, φ (Function.update x j t) • f (Function.update x j t) ∂localIntervalProbability (o j) l := by
    let g := f ∘ Function.update x j
    have hg : ContDiff ℝ 1 g := hf.comp (contDiff_update 1 x j)
    have hDer (t : ℝ) : D (Function.update x j t) = deriv g t := by
      change _ = deriv (f ∘ Function.update x j) t
      rw [fderiv_comp_deriv t (hf.differentiable one_ne_zero).differentiableAt
        (hasDerivAt_update x j t).differentiableAt, deriv_update]
    simp only [hφUpd, hψUpd, hDer, mul_smul, integral_smul]
    rw [localIntervalProbability, integral_smul_measure, integral_smul_measure,
      integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hl.le),
      ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hl.le)]
    rw [normalizedLocalNeumannCosine_gradient_pairing _ hl _ g
      (hg.differentiable one_ne_zero) (hg.continuous_deriv (by norm_num))]
    rw [smul_comm ((ENNReal.ofReal l)⁻¹).toReal β, smul_comm (r x) β]
    rfl
  have hGlobal : (∫ x, ψ x • D x ∂μ) = β • ∫ x, φ x • f x ∂μ := by
    have h₁ := integral_rectProbability_eq_line o hl j
      (show Continuous (fun x ↦ ψ x • D x) from hψ.smul hD)
    have h₂ := integral_rectProbability_eq_line o hl j
      (show Continuous (fun x ↦ φ x • f x) from hφ.smul hf.continuous)
    change (∫ x, ψ x • D x ∂μ) = _ at h₁
    change (∫ x, φ x • f x ∂μ) = _ at h₂
    rw [h₁, h₂]
    simp_rw [h, integral_smul]
  change (∫ x in localNeumannRectangle o l, ψ x • D x) = β • ∫ x in localNeumannRectangle o l, φ x • f x
  apply smul_right_injective F (r := (l ^ Fintype.card ι)⁻¹) (inv_ne_zero (pow_ne_zero _ hl.ne'))
  change (l ^ Fintype.card ι)⁻¹ • (∫ x in localNeumannRectangle o l, ψ x • D x) =
    (l ^ Fintype.card ι)⁻¹ • β • ∫ x in localNeumannRectangle o l, φ x • f x
  rw [smul_comm (l ^ Fintype.card ι)⁻¹ β, ← integral_rectProbability_eq o hl,
    ← integral_rectProbability_eq o hl]
  exact hGlobal

end
end BoseEinstein
