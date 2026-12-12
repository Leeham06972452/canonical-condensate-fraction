import BoseEinstein.ScatteringTrialConstantModePosition

/-!
# Generating function of the constant-mode Cox process

The Gaussian Laplace transform gives the determinant and source factors
in the constant-mode truncation.
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate
open private continuous_scatteringConstantModeAmplitude sq_integrable_scatteringConstantModeAmplitude
  coherentIntensity_scatteringConstantMode from BoseEinstein.ScatteringTrialConstantModePosition

noncomputable section

private theorem integral_standard_complex_gaussian :
    (∫ z : ℂ, Real.exp (-‖z‖ ^ 2)) = Real.pi := by
  have h := integral_husimi_monomial 0 0
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, ite_true] at h
  rw [integral_complex_ofReal] at h
  change Complex.ofReal (∫ z : ℂ, Real.exp (-‖z‖ ^ 2)) = (Real.pi : ℂ) * ((1 : ℝ) : ℂ) at h
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one, mul_one] using h)

private theorem integral_shifted_scaled_complex_gaussian (a : ℝ) (ha : 0 < a) (c : ℂ) :
    (∫ z : ℂ, Real.exp (-a * ‖z + c‖ ^ 2)) = a⁻¹ * Real.pi := by
  let F (z : ℂ) := Real.exp (-a * ‖z‖ ^ 2)
  have hShift : (∫ z : ℂ, F (z + c)) = ∫ z : ℂ, F z :=
    integral_add_right_eq_self F c
  rw [show (fun z : ℂ ↦ Real.exp (-a * ‖z + c‖ ^ 2)) = fun z ↦ F (z + c) from rfl, hShift]
  let r := Real.sqrt a
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hSq : r ^ 2 = a := Real.sq_sqrt ha.le
  let G (z : ℂ) := Real.exp (-‖z‖ ^ 2)
  have hGF (z : ℂ) : G (r • z) = F z := by
    dsimp only [G, F]
    rw [Complex.real_smul, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hr, hSq, neg_mul]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) G r (hR := hr)
  have hRank : Module.finrank ℝ ℂ = 2 := by simp
  simpa only [hGF, hRank, hSq, smul_eq_mul, G, integral_standard_complex_gaussian] using h

private theorem scatteringMode_complete_square {g s : ℝ} (hg : 0 ≤ g) (hs : 0 ≤ s) (d z : ℂ) :
    ‖z‖ ^ 2 + s * ‖d + Real.sqrt g • z‖ ^ 2 =
      (1 + s * g) * ‖z + (s * Real.sqrt g / (1 + s * g)) • d‖ ^ 2 +
        (s / (1 + s * g)) * ‖d‖ ^ 2 := by
  let t := Real.sqrt g
  let a := 1 + s * t ^ 2
  have ha : 0 < a := by dsimp only [a]; positivity
  change ‖z‖ ^ 2 + s * ‖d + t • z‖ ^ 2 =
    (1 + s * g) * ‖z + (s * t / (1 + s * g)) • d‖ ^ 2 +
      (s / (1 + s * g)) * ‖d‖ ^ 2
  rw [← Real.sq_sqrt hg]
  change _ = a * ‖z + (s * t / a) • d‖ ^ 2 + (s / a) * ‖d‖ ^ 2
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  field_simp [ha.ne']
  dsimp only [a]
  ring

set_option maxHeartbeats 850000 in
/-- Exact Laplace transform of the squared displaced thermal coherent
amplitude. -/
theorem integral_scatteringModeCoherent_laplace {q s : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hs : 0 ≤ s) (d : ℂ) :
    let a := 1 + s * (q / (1 - q))
    (∫ z, Real.exp (-s * ‖d + z‖ ^ 2) ∂scatteringModeCoherentLaw q) =
      a⁻¹ * Real.exp (-(s / a) * ‖d‖ ^ 2) := by
  intro a
  let g := q / (1 - q)
  let t := Real.sqrt g
  have hg : 0 ≤ g := (div_pos hq (sub_pos.2 hq₁)).le
  have ha : 0 < a := by
    change 0 < 1 + s * g
    positivity
  let c : ℂ := (s * t / a) • d
  let f (z : ℂ) := Real.exp (-s * ‖d + z‖ ^ 2)
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Measurable (fun z : ℂ ↦ t • z) := by fun_prop
  change (∫ z, f z ∂(numberStateHusimiMeasure 0).map (fun z : ℂ ↦ t • z)) = _
  rw [integral_map ht.aemeasurable hf.measurable.aestronglyMeasurable,
    numberStateHusimiMeasure, integral_withDensity_eq_integral_toReal_smul
      (numberStateHusimiDensity_continuous 0).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hEq (z : ℂ) :
      (ENNReal.ofReal (numberStateHusimiDensity 0 z)).toReal • f (t • z) =
      (Real.exp (-(s / a) * ‖d‖ ^ 2) / Real.pi) * Real.exp (-a * ‖z + c‖ ^ 2) := by
    simp only [smul_eq_mul,
      numberStateHusimiDensity, mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, f]
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-‖z‖ ^ 2) / Real.pi)]
    rw [div_mul_eq_mul_div, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    have h := scatteringMode_complete_square hg hs d z
    change ‖z‖ ^ 2 + s * ‖d + t • z‖ ^ 2 = a * ‖z + c‖ ^ 2 + (s / a) * ‖d‖ ^ 2 at h
    linear_combination -h
  rw [integral_congr_ae (Eventually.of_forall hEq), integral_const_mul,
    integral_shifted_scaled_complex_gaussian a ha c]
  field_simp [Real.pi_ne_zero, ha.ne']

set_option maxHeartbeats 1000000 in
/-- For a constant-mode position multiplier with uniform mean `r`,
the log-generating function has the loop and open-chain coefficients
of the physical list representation. -/
theorem scatteringModeCoherent_laplace_loop_open {q r : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (d : ℂ) :
    Real.log (∫ z, Real.exp (-(1 - r) * ‖d + z‖ ^ 2) ∂scatteringModeCoherentLaw q) =
      (∑' k : ℕ, q ^ (k + 1) / ((k : ℝ) + 1) * (r ^ (k + 1) - 1)) +
        ‖d‖ ^ 2 * (1 - q) ^ 2 * (∑' k : ℕ, q ^ k * (r ^ (k + 1) - 1)) := by
  have hqr : q * r < 1 := (mul_le_of_le_one_right hq.le hr.2).trans_lt hq₁
  have hqr₀ : 0 ≤ q * r := mul_nonneg hq.le hr.1
  have hAbs : |q| < 1 := by rwa [abs_of_pos hq]
  have hAbs' : |q * r| < 1 := by rwa [abs_of_nonneg hqr₀]
  have h₀ := Real.hasSum_pow_div_log_of_abs_lt_one hAbs
  have h₁ := Real.hasSum_pow_div_log_of_abs_lt_one hAbs'
  have hLoop : HasSum (fun k : ℕ ↦ q ^ (k + 1) / ((k : ℝ) + 1) * (r ^ (k + 1) - 1))
      (Real.log (1 - q) - Real.log (1 - q * r)) := by
    rw [show Real.log (1 - q) - Real.log (1 - q * r) =
      -Real.log (1 - q * r) - -Real.log (1 - q) by ring]
    refine (h₁.sub h₀).congr_fun fun k ↦ ?_
    simp only [mul_pow, ← sub_div, mul_sub, mul_one]
    ring
  have hG₀ := hasSum_geometric_of_lt_one hq.le hq₁
  have hG₁ := hasSum_geometric_of_lt_one hqr₀ hqr
  have hChain : HasSum (fun k : ℕ ↦ q ^ k * (r ^ (k + 1) - 1))
      (r * (1 - q * r)⁻¹ - (1 - q)⁻¹) := by
    refine ((hG₁.mul_left r).sub hG₀).congr_fun fun k ↦ ?_
    rw [mul_pow, pow_succ]
    ring
  let a := 1 + (1 - r) * (q / (1 - q))
  have hqDen := sub_pos.2 hq₁
  have hqrDen := sub_pos.2 hqr
  have ha : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.2 hr.2) (div_nonneg hq.le hqDen.le))
  have hA : a = (1 - q * r) / (1 - q) := by
    dsimp only [a]
    field_simp [hqDen.ne']
    ring
  rw [hLoop.tsum_eq, hChain.tsum_eq, integral_scatteringModeCoherent_laplace hq hq₁
    (sub_nonneg.2 hr.2)]
  change Real.log (a⁻¹ * Real.exp (-((1 - r) / a) * ‖d‖ ^ 2)) = _
  rw [Real.log_mul (inv_ne_zero ha.ne') (Real.exp_ne_zero _), Real.log_exp,
    Real.log_inv, hA, Real.log_div hqrDen.ne' hqDen.ne']
  field_simp [hqDen.ne', hqrDen.ne']
  ring

set_option maxHeartbeats 950000 in
/-- The measured constant-mode particle-number generating function is
the Gaussian Laplace transform of the physical coherent intensity. -/
theorem scatteringConstantModeThermalPosition_generating (L : SideLength)
    {q r : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hr : r ∈ Icc (0 : ℝ) 1) (d : ℂ) :
    (∫⁻ x, ENNReal.ofReal r ^ x.1 ∂scatteringConstantModeThermalPosition L hq hq₁ d) =
      ENNReal.ofReal (∫ z, Real.exp (-(1 - r) * ‖d + z‖ ^ 2) ∂scatteringModeCoherentLaw q) := by
  let φ (z : ℂ) (x : Torus L) := scatteringConstantModeAmplitude L (d + z) x
  let ρ := scatteringModeCoherentLaw q
  have hφ : Measurable (fun p : ℂ × Torus L ↦ φ p.1 p.2) :=
    (continuous_scatteringConstantModeAmplitude L).measurable.comp
      ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hφ₂ (z : ℂ) : Integrable (fun x ↦ ‖φ z x‖ ^ 2) (volume : Measure (Torus L)) :=
    sq_integrable_scatteringConstantModeAmplitude L (d + z)
  have hG : Measurable (fun x : CoherentPositionConfiguration (Torus L) ↦ ENNReal.ofReal r ^ x.1) := by
    apply measurable_coherentPosition_of_sectors
    intro n
    change Measurable (fun _ : Fin n → Torus L ↦ ENNReal.ofReal r ^ n)
    exact measurable_const
  let f (z : ℂ) := Real.exp (-(1 - r) * ‖d + z‖ ^ 2)
  have hf : Continuous f := by unfold f; fun_prop
  have hf₁ (z : ℂ) : f z ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hr.2)) (sq_nonneg _))
  have hfInt : Integrable f ρ := by
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hf₁ z
  rw [scatteringConstantModeThermalPosition_eq_cox, ← coherentPositionMixture_eq ρ volume hφ hφ₂,
    lintegral_coherentPositionMixture ρ volume hφ hφ₂ hG,
    ofReal_integral_eq_lintegral_ofReal hfInt (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
  apply lintegral_congr
  intro z
  let ν := coherentIntensity volume (φ z)
  let : IsFiniteMeasure ν := isFiniteMeasure_coherentIntensity volume (φ z) (hφ₂ z)
  have hFin : (∫⁻ _ : Torus L, ENNReal.ofReal r ∂ν) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hMean : (∫⁻ _ : Torus L, ENNReal.ofReal r ∂ν).toReal = r * ‖d + z‖ ^ 2 := by
    rw [lintegral_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.1]
    exact congrArg (r * ·) (coherentIntensity_scatteringConstantMode L (d + z))
  have hPoisson := coherentPoissonPosition_generating ν (g := fun _ ↦ ENNReal.ofReal r)
    measurable_const hFin
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hPoisson
  change (∫⁻ x, ENNReal.ofReal r ^ x.1 ∂coherentPoissonPosition ν) = ENNReal.ofReal (f z)
  rw [hPoisson, hMean, coherentIntensity_scatteringConstantMode L (d + z)]
  congr 2
  ring

/-- The loop and open-chain log series for the measured constant-mode
particle count. -/
theorem scatteringConstantModeThermalPosition_generating_loop_open (L : SideLength)
    {q r : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hr : r ∈ Icc (0 : ℝ) 1) (d : ℂ) :
    Real.log (∫⁻ x, ENNReal.ofReal r ^ x.1 ∂scatteringConstantModeThermalPosition L hq hq₁ d).toReal =
      (∑' k : ℕ, q ^ (k + 1) / ((k : ℝ) + 1) * (r ^ (k + 1) - 1)) +
        ‖d‖ ^ 2 * (1 - q) ^ 2 * (∑' k : ℕ, q ^ k * (r ^ (k + 1) - 1)) := by
  rw [scatteringConstantModeThermalPosition_generating L hq hq₁ hr d,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _),
    scatteringModeCoherent_laplace_loop_open hq hq₁ hr d]

end
end BoseEinstein
