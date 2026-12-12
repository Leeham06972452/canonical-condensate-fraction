import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Finite readouts recover entropy bounds for bounded likelihood ratios
-/

namespace BoseEinstein

open MeasureTheory InformationTheory Set Filter
open scoped BigOperators ENNReal

noncomputable section

private theorem finite_partition_variational {I : Type*} [Fintype I]
    (p q f : I → ℝ) (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 ≤ q i)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (hAc : ∀ i, 0 < p i → 0 < q i) :
    (∑ i, p i * f i) - Real.log (∑ i, q i * Real.exp (f i)) ≤
      ∑ i, p i * (Real.log (p i) - Real.log (q i)) := by
  classical
  let Z := ∑ i, q i * Real.exp (f i)
  have hZ : 0 < Z := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
      by_contra! h
      have hz (i : I) : q i = 0 := le_antisymm (h i) (hq₀ i)
      simp [hz] at hq
    exact (mul_pos hi (Real.exp_pos _)).trans_le
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hq₀ j) (Real.exp_pos _).le) (Finset.mem_univ i))
  let d (i : I) := q i * Real.exp (f i) / Z
  have hd : (∑ i, d i) = 1 := by
    dsimp only [d]
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hterm (i : I) : p i * (f i - Real.log Z - (Real.log (p i) - Real.log (q i))) ≤ d i - p i := by
    by_cases hi : 0 < p i
    · have hqi : 0 < q i := hAc i hi
      have hdi : 0 < d i := div_pos (mul_pos hqi (Real.exp_pos _)) hZ
      have heq : f i - Real.log Z - (Real.log (p i) - Real.log (q i)) = Real.log (d i / p i) := by
        rw [Real.log_div hdi.ne' hi.ne']
        dsimp only [d]
        rw [Real.log_div (mul_ne_zero hqi.ne' (Real.exp_ne_zero _)) hZ.ne',
          Real.log_mul hqi.ne' (Real.exp_ne_zero _), Real.log_exp]
        ring
      rw [heq]
      refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hdi hi)) hi.le).trans_eq ?_
      field_simp [hi.ne']
    · have hz : p i = 0 := le_antisymm (le_of_not_gt hi) (hp₀ i)
      have hdi : 0 ≤ d i := div_nonneg (mul_nonneg (hq₀ i) (Real.exp_pos _).le) hZ.le
      simpa only [hz, zero_mul, sub_zero] using hdi
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, hd, one_mul, sub_self] at h
  change (∑ i, p i * f i) - Real.log Z ≤ ∑ i, p i * (Real.log (p i) - Real.log (q i))
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem integral_finite_readout {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure Ω) [IsFiniteMeasure μ] {D : Ω → X} (hD : Measurable D) (g : X → ℝ) :
    (∫ z, g (D z) ∂μ) = ∑ x, μ.real (D ⁻¹' {x}) * g x := by
  classical
  have h (z : Ω) : g (D z) = ∑ x, (D ⁻¹' {x}).indicator (fun _ ↦ g x) z := by
    rw [Fintype.sum_eq_single (D z)]
    · exact (indicator_of_mem (show z ∈ D ⁻¹' {D z} from rfl) (fun _ : Ω ↦ g (D z))).symm
    · intro x hx
      refine indicator_of_notMem (fun h ↦ hx ?_) (fun _ : Ω ↦ g x)
      exact (show D z = x from h).symm
  simp_rw [h]
  rw [integral_finsetSum _ (fun x _ ↦ (integrable_const _).indicator (hD (measurableSet_singleton x)))]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [integral_indicator (hD (measurableSet_singleton x)), setIntegral_const, smul_eq_mul]

private theorem integral_readout_nonneg_sum (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {D : Ω → X} (hD : Measurable D) : (∑ x, μ.real (D ⁻¹' {x})) = 1 := by
  simpa only [mul_one, integral_const, probReal_univ, one_smul] using
    (integral_finite_readout μ hD (fun _ ↦ (1 : ℝ))).symm

/-- Finite readouts control bounded exponential tests. Only readouts into
finite integer intervals are needed. -/
theorem bounded_variational_le_of_finite_readouts (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hAc : μ ≪ ν)
    {C : ℝ} (hPart : ∀ (a b : ℤ) (D : Ω → (Finset.Icc a b : Finset ℤ)), Measurable D →
      (∑ x, μ.real (D ⁻¹' {x}) * (Real.log (μ.real (D ⁻¹' {x})) - Real.log (ν.real (D ⁻¹' {x})))) ≤ C)
    {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    (∫ x, f x ∂μ) - Real.log (∫ x, Real.exp (f x) ∂ν) ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := ⌊-M / ε⌋
  let b := ⌊M / ε⌋
  let X := (Finset.Icc a b : Finset ℤ)
  let D (x : Ω) : X := ⟨⌊f x / ε⌋, Finset.mem_Icc.2
    ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hM x)).1 hε.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hM x)).2 hε.le)⟩⟩
  let g (x : X) : ℝ := (x.val : ℝ) * ε
  let F (x : Ω) := g (D x)
  have hD : Measurable D := (Int.measurable_floor.comp (hf.div_const ε)).subtype_mk
  have hF : Measurable F := (measurable_of_countable g).comp hD
  have hLower (x : Ω) : F x ≤ f x := (le_div_iff₀ hε).1 (Int.floor_le (f x / ε))
  have hUpper (x : Ω) : f x ≤ F x + ε := by
    have h := (div_lt_iff₀ hε).1 (Int.lt_floor_add_one (f x / ε))
    change f x < (((⌊f x / ε⌋ : ℤ) : ℝ) + 1) * ε at h
    change f x ≤ ((⌊f x / ε⌋ : ℤ) : ℝ) * ε + ε
    linarith only [h]
  have hBoundF (x : Ω) : ‖F x‖ ≤ M + ε := by
    rw [Real.norm_eq_abs, abs_le]
    have h := abs_le.mp (hM x)
    exact ⟨by linarith only [h.1, hUpper x], by linarith only [h.2, hLower x, hε]⟩
  have hIntF : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable _ (Eventually.of_forall hBoundF)
  have hIntf : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall (fun x ↦ by simpa only [Real.norm_eq_abs] using hM x))
  have hExp : Integrable (fun x ↦ Real.exp (f x)) ν := Integrable.of_bound
    (Real.continuous_exp.measurable.comp hf).aestronglyMeasurable (Real.exp M)
    (Eventually.of_forall (fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (abs_le.mp (hM x)).2))
  have hExpF : Integrable (fun x ↦ Real.exp (F x)) ν :=
    hExp.mono' (Real.continuous_exp.measurable.comp hF).aestronglyMeasurable (Eventually.of_forall (fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (hLower x)))
  have hInt : (∫ x, f x ∂μ) ≤ ∫ x, F x + ε ∂μ :=
    integral_mono hIntf (hIntF.add (integrable_const ε)) (fun x ↦ hUpper x)
  rw [integral_add hIntF (integrable_const ε), integral_const, probReal_univ, one_smul] at hInt
  have hLog := Real.log_le_log (integral_exp_pos hExpF)
    (integral_mono hExpF hExp (fun x ↦ Real.exp_le_exp.2 (hLower x)))
  have hFinite := finite_partition_variational (fun x : X ↦ μ.real (D ⁻¹' {x}))
    (fun x : X ↦ ν.real (D ⁻¹' {x})) g (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
    (integral_readout_nonneg_sum μ hD) (integral_readout_nonneg_sum ν hD)
    (fun x h ↦ lt_of_le_of_ne measureReal_nonneg (fun hzero ↦ h.ne' (by
      have hν : ν (D ⁻¹' {x}) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hzero.symm
      rw [measureReal_def, hAc hν, ENNReal.toReal_zero])))
  have hv : (∫ x, F x ∂μ) - Real.log (∫ x, Real.exp (F x) ∂ν) ≤ C := by
    change (∫ x, g (D x) ∂μ) - Real.log (∫ x, Real.exp (g (D x)) ∂ν) ≤ C
    rw [integral_finite_readout μ hD g, integral_finite_readout ν hD (fun x ↦ Real.exp (g x))]
    exact hFinite.trans (hPart a b D hD)
  linarith only [hInt, hLog, hv]

/-- A bound on the entropy of every finite readout gives the same bound on
the continuous outcome entropy when the likelihood ratio is bounded. -/
theorem klDiv_le_of_finite_readouts_of_bounded_density (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C K : ℝ} {ρ : Ω → ℝ}
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) (hρK : ∀ x, ρ x ≤ K)
    (hμ : μ = ν.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))
    (hPart : ∀ (a b : ℤ) (D : Ω → (Finset.Icc a b : Finset ℤ)), Measurable D →
      (∑ x, μ.real (D ⁻¹' {x}) * (Real.log (μ.real (D ⁻¹' {x})) - Real.log (ν.real (D ⁻¹' {x})))) ≤ C) :
    klDiv μ ν ≤ ENNReal.ofReal C := by
  have hAc : μ ≪ ν := hμ.symm ▸ withDensity_absolutelyContinuous ν _
  have hRad : (fun x ↦ (μ.rnDeriv ν x).toReal) =ᵐ[ν] ρ := by
    rw [hμ]
    filter_upwards [ν.rnDeriv_withDensity hρ.ennreal_ofReal] with x hx
    rw [hx, ENNReal.toReal_ofReal (hρ₀ x)]
  have hMass : (∫ x, ρ x ∂ν) = 1 := by
    rw [integral_congr_ae hRad.symm, Measure.integral_toReal_rnDeriv hAc, probReal_univ]
  have hInt_comp (g : ℝ → ℝ) (hg : Continuous g) : Integrable (fun x ↦ g (ρ x)) ν := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := K)).exists_bound_of_continuousOn hg.continuousOn
    exact Integrable.of_bound (hg.measurable.comp hρ).aestronglyMeasurable B
      (Eventually.of_forall (fun x ↦ hB (ρ x) ⟨hρ₀ x, hρK x⟩))
  have hIntKL := (hInt_comp klFun continuous_klFun).congr (hRad.symm.mono (fun _ hx ↦ congrArg klFun hx))
  have hFin : klDiv μ ν ≠ ⊤ := klDiv_ne_top hAc ((integrable_klFun_rnDeriv_iff hAc).1 hIntKL)
  rw [← ENNReal.ofReal_toReal hFin]
  apply ENNReal.ofReal_le_ofReal
  rw [toReal_klDiv_of_measure_eq hAc (by simp), ← integral_rnDeriv_mul_log hAc]
  have heq : (∫ x, (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal ∂ν) =
      ∫ x, ρ x * Real.log (ρ x) ∂ν :=
    integral_congr_ae (hRad.mono (fun _ hx ↦ congrArg (fun y ↦ y * Real.log y) hx))
  rw [heq]
  apply le_of_forall_pos_le_add
  intro ε hε
  let F (x : Ω) := Real.log (ρ x + ε)
  have hF : Measurable F := Real.measurable_log.comp (hρ.add measurable_const)
  have hB (x : Ω) : |F x| ≤ |Real.log ε| + |Real.log (K + ε)| := by
    have hl := Real.log_le_log hε (le_add_of_nonneg_left (hρ₀ x) : ε ≤ ρ x + ε)
    have hu := Real.log_le_log (add_pos_of_nonneg_of_pos (hρ₀ x) hε)
      (add_le_add_left (hρK x) ε)
    exact abs_le.2 ⟨by dsimp only [F]; linarith [neg_abs_le (Real.log ε), abs_nonneg (Real.log (K + ε))],
      by dsimp only [F]; linarith [le_abs_self (Real.log (K + ε)), abs_nonneg (Real.log ε)]⟩
  have hV := bounded_variational_le_of_finite_readouts μ ν hAc hPart hF hB
  have hE (x : Ω) : Real.exp (F x) = ρ x + ε := Real.exp_log (add_pos_of_nonneg_of_pos (hρ₀ x) hε)
  simp_rw [hE] at hV
  have hIntρ : Integrable ρ ν := hInt_comp id continuous_id
  rw [integral_add hIntρ (integrable_const ε), hMass, integral_const,
    probReal_univ, one_smul] at hV
  have hFρ : (∫ x, ρ x * F x ∂ν) = ∫ x, F x ∂μ := by
    calc
      _ = ∫ x, (μ.rnDeriv ν x).toReal * F x ∂ν :=
        integral_congr_ae (hRad.symm.mono fun x hx ↦ congrArg (· * F x) hx)
      _ = _ := integral_toReal_rnDeriv_mul hAc
  have hIntF : Integrable (fun x ↦ ρ x * F x) ν := Integrable.of_bound (hρ.mul hF).aestronglyMeasurable
    (K * (|Real.log ε| + |Real.log (K + ε)|)) (Eventually.of_forall (fun x ↦ by
      change ‖ρ x * F x‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (hρ₀ x), Real.norm_eq_abs]
      exact mul_le_mul (hρK x) (hB x) (abs_nonneg _) ((hρ₀ x).trans (hρK x))))
  have hMono := integral_mono (hInt_comp (fun t ↦ t * Real.log t) Real.continuous_mul_log) hIntF (fun x ↦ by
    by_cases hx : ρ x = 0
    · simp [hx]
    · have hpos := lt_of_le_of_ne (hρ₀ x) (fun h ↦ hx h.symm)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (le_add_of_nonneg_right hε.le)) (hρ₀ x))
  rw [hFρ] at hMono
  have hLog := Real.log_le_sub_one_of_pos (show 0 < 1 + ε by positivity)
  linarith only [hMono, hV, hLog]

end
end BoseEinstein
