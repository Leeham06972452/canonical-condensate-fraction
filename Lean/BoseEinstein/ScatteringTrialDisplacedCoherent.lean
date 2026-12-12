import BoseEinstein.ScatteringTrialThermalCoherent

/-!
# Displacing the coherent mixture of a thermal mode

The Weyl displacement translates its Gaussian coherent amplitudes. The
phase drops out of the corresponding rank-one operators.
-/

namespace BoseEinstein

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

private def scatteringModeProjector (z : ℂ) : OneModeFock →L[ℂ] OneModeFock :=
  (innerSL ℂ (scatteringModeCoherent z)).smulRight (scatteringModeCoherent z)

private theorem scatteringModeProjector_apply (z : ℂ) (x : OneModeFock) :
    scatteringModeProjector z x = ⟪scatteringModeCoherent z, x⟫_ℂ • scatteringModeCoherent z := rfl

private theorem norm_scatteringModeProjector_le (z : ℂ) : ‖scatteringModeProjector z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [scatteringModeProjector_apply, norm_smul, norm_scatteringModeCoherent, mul_one, one_mul]
  simpa only [norm_scatteringModeCoherent, one_mul] using norm_inner_le_norm (scatteringModeCoherent z) x

private theorem continuous_scatteringModeProjector_orbit (x : OneModeFock) :
    Continuous (fun z ↦ scatteringModeProjector z x) := by
  simp_rw [scatteringModeProjector_apply]
  exact (continuous_scatteringModeCoherent.inner (𝕜 := ℂ) continuous_const).smul
    continuous_scatteringModeCoherent

/-- The density operator of the Gaussian coherent mixture with displaced
amplitudes. -/
def scatteringModeCoherentMixture (q : ℝ) (d : ℂ) : OneModeFock →L[ℂ] OneModeFock :=
  weylVectorAverage (μ := scatteringModeCoherentLaw q)
    (fun z : ℂ ↦ scatteringModeProjector (d + z)) (fun _ ↦ 1)
    (integrable_const _) (fun _ ↦ zero_le_one)
    (fun x ↦ ((continuous_scatteringModeProjector_orbit x).comp
      (continuous_const.add continuous_id)).aestronglyMeasurable)
    (C := 1) (fun z ↦ norm_scatteringModeProjector_le (d + z))

theorem inner_scatteringModeCoherentMixture (q : ℝ) (d : ℂ) (x y : OneModeFock) :
    ⟪x, scatteringModeCoherentMixture q d y⟫_ℂ =
      ∫ z, ⟪scatteringModeCoherent (d + z), y⟫_ℂ * ⟪x, scatteringModeCoherent (d + z)⟫_ℂ
        ∂scatteringModeCoherentLaw q := by
  unfold scatteringModeCoherentMixture
  rw [inner_weylVectorAverage]
  simp only [Complex.ofReal_one, one_mul, scatteringModeProjector_apply, inner_smul_right]

private theorem thermalModeWeight_mem_Icc {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (i : ℕ) :
    (1 - q) * q ^ i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (sub_nonneg.2 hq₁.le) (pow_nonneg hq.le _),
    (mul_le_of_le_one_right (sub_nonneg.2 hq₁.le) (pow_le_one₀ hq.le hq₁.le)).trans
      (sub_le_self _ hq.le)⟩

/-- The Gibbs state of a mode in its number representation. -/
def scatteringModeThermalOperator {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    OneModeFock →L[ℂ] OneModeFock :=
  diagonalLp (fun i ↦ ((1 - q) * q ^ i : ℝ)) zero_le_one
    (fun i ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (thermalModeWeight_mem_Icc hq hq₁ i).1]
      exact (thermalModeWeight_mem_Icc hq hq₁ i).2)

set_option maxHeartbeats 950000 in
theorem scatteringModeCoherentMixture_zero {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    scatteringModeCoherentMixture q 0 = scatteringModeThermalOperator hq hq₁ := by
  classical
  let B : HilbertBasis ℕ ℂ OneModeFock := ⟨LinearIsometryEquiv.refl ℂ _⟩
  have hB (i : ℕ) : B i = lp.single 2 i 1 := B.repr_self i
  have hDense : Dense (Submodule.span ℂ (Set.range B) : Set OneModeFock) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact B.dense_span
  apply ContinuousLinearMap.ext_on hDense
  rintro _ ⟨j, rfl⟩
  apply lp.ext
  funext i
  change scatteringModeCoherentMixture q 0 (B j) i = scatteringModeThermalOperator hq hq₁ (B j) i
  have h := inner_scatteringModeCoherentMixture q 0 (B i) (B j)
  simp only [hB, zero_add, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] at h
  rw [hB j, h, scatteringModeThermalOperator, diagonalLp_apply_apply, lp.single_apply]
  rw [show (fun z ↦ ⟪scatteringModeCoherent z, lp.single 2 j (1 : ℂ)⟫_ℂ *
      scatteringModeCoherent z i) =
      (fun z ↦ scatteringModeCoherent z i * conj (scatteringModeCoherent z j)) by
    funext z
    rw [← inner_conj_symm, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, mul_comm]]
  rw [integral_scatteringModeCoherent_matrix hq hq₁ i j]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

private theorem oneModeWeyl_scatteringModeCoherent (d z : ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ oneModeWeyl d (scatteringModeCoherent z) = c • scatteringModeCoherent (d + z) := by
  let a := Real.exp (-‖z‖ ^ 2 / 2)
  let b := Real.exp (-‖d + z‖ ^ 2 / 2)
  let c := (a : ℂ) * weylDisplacementScalar d z / (b : ℂ)
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have h : oneModeWeyl d (scatteringModeCoherent z) = c • scatteringModeCoherent (d + z) := by
    rw [scatteringModeCoherent, map_smul, oneModeWeyl, weylDisplacement_apply_exponential,
      scatteringModeCoherent, smul_smul, smul_smul]
    change _ = (c * (b : ℂ)) • _
    rw [show c * (b : ℂ) = (a : ℂ) * weylDisplacementScalar d z from div_mul_cancel₀ _ hb]
  refine ⟨c, ?_, h⟩
  have he := congrArg norm h
  rw [(oneModeWeyl d).norm_map, norm_scatteringModeCoherent, norm_smul,
    norm_scatteringModeCoherent, mul_one] at he
  exact he.symm

set_option maxHeartbeats 950000 in
/-- The Gaussian mixture of the shifted coherent amplitudes is the
unitary conjugate of the thermal Gibbs operator. -/
theorem scatteringModeCoherentMixture_eq_weyl {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (d : ℂ) :
    scatteringModeCoherentMixture q d =
      (oneModeWeyl d).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((scatteringModeThermalOperator hq hq₁).comp
          (oneModeWeyl d).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext y : 1
  apply ext_inner_left ℂ
  intro x
  let W := oneModeWeyl d
  change ⟪x, scatteringModeCoherentMixture q d y⟫_ℂ =
    ⟪x, W (scatteringModeThermalOperator hq hq₁ (W.symm y))⟫_ℂ
  have hW (v : OneModeFock) : ⟪x, W v⟫_ℂ = ⟪W.symm x, v⟫_ℂ := by
    simpa only [W.apply_symm_apply] using W.inner_map_map (W.symm x) v
  rw [hW, ← scatteringModeCoherentMixture_zero hq hq₁,
    inner_scatteringModeCoherentMixture, inner_scatteringModeCoherentMixture]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦ by
    simp only [zero_add]
    rw [← W.inner_map_map (scatteringModeCoherent z) (W.symm y), W.apply_symm_apply,
      ← W.inner_map_map (W.symm x) (scatteringModeCoherent z), W.apply_symm_apply]
    obtain ⟨c, hc, h⟩ := oneModeWeyl_scatteringModeCoherent d z
    rw [show W (scatteringModeCoherent z) = _ from h, inner_smul_left, inner_smul_right]
    have hc' : conj c * c = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
    linear_combination -(⟪scatteringModeCoherent (d + z), y⟫_ℂ *
      ⟪x, scatteringModeCoherent (d + z)⟫_ℂ) * hc'

end
end BoseEinstein
