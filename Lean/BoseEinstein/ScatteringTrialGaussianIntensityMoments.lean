import BoseEinstein.ScatteringTrialGaussianGenerating
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! The total intensity of the massive Gaussian Cox reference has a finite third moment. -/

namespace BoseEinstein

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

private theorem eLpNorm_three_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : AEStronglyMeasurable g μ) (h₀ : ∀ᵐ x ∂μ, 0 ≤ g x) :
    eLpNorm g 3 μ = (∫⁻ x, ENNReal.ofReal (g x ^ 3) ∂μ) ^ (1 / (3 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hg]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [h₀] with x hx
  rw [← ofReal_norm, Real.norm_of_nonneg hx, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
  congr 1
  exact Real.rpow_natCast (g x) 3

private theorem lintegral_vacuumHusimi_norm_six :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 6) ∂numberStateHusimiMeasure 0) = 6 := by
  let f (z : ℂ) := ‖z‖ ^ 6 * numberStateHusimiDensity 0 z
  have hF (z : ℂ) : f z = 6 * numberStateHusimiDensity 3 z := by
    norm_num [f, numberStateHusimiDensity, Nat.factorial_succ]
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have hFInt : (∫ z, f z) = 6 := by
    simp_rw [hF, integral_const_mul, integral_numberStateHusimiDensity, mul_one]
  have hFIntegrable := Integrable.of_integral_ne_zero (hFInt.trans_ne (by norm_num))
  rw [numberStateHusimiMeasure, lintegral_withDensity_eq_lintegral_mul volume
    (numberStateHusimiDensity_continuous 0).measurable.ennreal_ofReal (by fun_prop)]
  have hEq (z : ℂ) : ENNReal.ofReal (numberStateHusimiDensity 0 z) * ENNReal.ofReal (‖z‖ ^ 6) = ENNReal.ofReal (f z) := by
    rw [mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [Pi.mul_apply, hEq]
  rw [← ofReal_integral_eq_lintegral_ofReal hFIntegrable
    (Eventually.of_forall fun z ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (numberStateHusimiDensity_nonneg 0 z)), hFInt]
  norm_num

private theorem lintegral_modeCoherent_norm_six {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 6) ∂scatteringModeCoherentLaw q) =
      (ENNReal.ofReal (q / (1 - q))) ^ 3 * 6 := by
  let v := q / (1 - q)
  have hv : 0 ≤ v := div_nonneg hq (sub_nonneg.2 hq₁.le)
  have hN : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 6)) := by fun_prop
  rw [scatteringModeCoherentLaw, lintegral_map hN (by fun_prop)]
  have hEq (z : ℂ) : ENNReal.ofReal (‖Real.sqrt v • z‖ ^ 6) =
      ENNReal.ofReal v ^ 3 * ENNReal.ofReal (‖z‖ ^ 6) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      show Real.sqrt v ^ 6 = v ^ 3 by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hv],
      ENNReal.ofReal_mul (pow_nonneg hv _), ENNReal.ofReal_pow hv]
  change (∫⁻ z, ENNReal.ofReal (‖Real.sqrt v • z‖ ^ 6) ∂numberStateHusimiMeasure 0) = _
  simp_rw [hEq]
  rw [lintegral_const_mul _ hN, lintegral_vacuumHusimi_norm_six]

set_option maxHeartbeats 1100000 in
private theorem memLp_scatteringCoherentModes_totalNormSq (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    MemLp (fun z : Mode → ℂ ↦ ∑' k, ‖z k‖ ^ 2) 3 (scatteringMassiveCoherentModeLaw L β m) := by
  let μ := scatteringMassiveCoherentModeLaw L β m
  let q := massiveIdealModeWeight L β m
  let V (k : Mode) := q k / (1 - q k)
  let f (k : Mode) (z : Mode → ℂ) := ‖z k‖ ^ 2
  have hq₀ (k : Mode) : 0 ≤ q k := Real.exp_nonneg _
  have hq₁ (k : Mode) : q k < 1 := Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos hβ (add_pos_of_nonneg_of_pos (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)))
  have hfM (k : Mode) : Measurable (f k) := (measurable_pi_apply k).norm.pow_const 2
  have hNorm (k : Mode) : eLpNorm (f k) 3 μ = ENNReal.ofReal (V k) * (6 : ℝ≥0∞) ^ (1 / (3 : ℝ)) := by
    rw [eLpNorm_three_of_nonneg (hfM k).aestronglyMeasurable (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hEval := Measure.infinitePi_map_eval (fun j ↦ scatteringModeCoherentLaw (q j)) k
    have hN : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 6)) := by fun_prop
    have hI : (∫⁻ z, ENNReal.ofReal ((f k z) ^ 3) ∂μ) = ENNReal.ofReal (V k) ^ 3 * 6 := by
      simp_rw [f, ← pow_mul]
      rw [← lintegral_map hN (measurable_pi_apply k)]
      change (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 6) ∂(μ.map (fun z ↦ z k))) = _
      rw [show μ.map (fun z ↦ z k) = scatteringModeCoherentLaw (q k) from hEval,
        lintegral_modeCoherent_norm_six (hq₀ k) (hq₁ k)]
    rw [hI, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hmem (k : Mode) : MemLp (f k) 3 μ := by
    change eLpNorm (f k) 3 μ < ⊤
    rw [hNorm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by norm_num))
  let : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let u (k : Mode) := (hmem k).toLp (f k)
  have hSum : (∑' k, ‖u k‖ₑ) ≠ ∞ := by
    simp_rw [u, Lp.enorm_toLp, hNorm]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (summable_massiveIdealCoherentVariance L hβ hm).tsum_ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by norm_num)).ne
  have hAE : (fun z ↦ ∑' k, f k z) =ᵐ[μ] (⇑(∑' k, u k)) := by
    have hU : ∀ᵐ z ∂μ, ∀ k, u k z = f k z := ae_all_iff.2 fun k ↦ (hmem k).coeFn_toLp
    filter_upwards [Lp.coeFn_tsum hSum, hU] with z hz hUz
    rw [hz]
    exact tsum_congr (fun k ↦ (hUz k).symm)
  exact (memLp_congr_ae hAE).2 (Lp.memLp _)

private theorem scatteringTorusOrbital_norm_sq (L : SideLength) {z : Mode → ℂ} (hz : Memℓp z 2) :
    ‖scatteringTorusOrbital L z‖ ^ 2 = ∑' k, ‖z k‖ ^ 2 := by
  let u : lp (fun _ : Mode ↦ ℂ) 2 := ⟨z, hz⟩
  let V := (orthonormal_scatteringTorusMode L).orthogonalFamily.linearIsometry
  have h : scatteringTorusOrbital L z = V u :=
    (hasSum_scatteringTorusOrbital L hz).unique (by
      simpa only [LinearIsometry.toSpanSingleton_apply] using
        (orthonormal_scatteringTorusMode L).orthogonalFamily.hasSum_linearIsometry u)
  rw [h, V.norm_map]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u).tsum_eq.symm

local instance scatteringGaussianIntensityOrbitalMeasurableSpace (L : SideLength) :
    MeasurableSpace (ScatteringTorusOrbital L) := borel _
local instance scatteringGaussianIntensityOrbitalBorelSpace (L : SideLength) :
    BorelSpace (ScatteringTorusOrbital L) := ⟨rfl⟩

set_option maxHeartbeats 750000 in
private theorem memLp_scatteringTorusOrbital_shift_norm_sq (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    MemLp (fun z ↦ ‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2) 3
      (scatteringMassiveCoherentModeLaw L β m) := by
  let μ := scatteringMassiveCoherentModeLaw L β m
  let d := scatteringTorusShift L D
  let O := scatteringTorusOrbital L
  have hO : MemLp (fun z ↦ ‖O z‖ ^ 2) 3 μ := by
    have hAE : (fun z ↦ ‖O z‖ ^ 2) =ᵐ[μ] (fun z ↦ ∑' k, ‖z k‖ ^ 2) :=
      (ae_memℓp_scatteringMassiveCoherentModeLaw L hβ hm).mono (fun z hz ↦ scatteringTorusOrbital_norm_sq L hz)
    exact (memLp_congr_ae hAE).2 (memLp_scatteringCoherentModes_totalNormSq L hβ hm)
  let F (z : Mode → ℂ) := ‖d + O z‖ ^ 2
  have hMeas : Measurable (fun u : ScatteringTorusOrbital L ↦ ‖d + u‖ ^ 2) :=
    ((continuous_const.add continuous_id).norm.pow 2).measurable
  have hFM : AEStronglyMeasurable F μ :=
    (hMeas.comp_aemeasurable (aemeasurable_scatteringTorusOrbital L hβ hm)).aestronglyMeasurable
  have hC : MemLp (fun _ : Mode → ℂ ↦ 2 * ‖d‖ ^ 2) 3 μ := memLp_const _
  have hO' : MemLp (fun z ↦ 2 * ‖O z‖ ^ 2) 3 μ := hO.const_smul (2 : ℝ)
  have hBound : MemLp (fun z ↦ 2 * ‖d‖ ^ 2 + 2 * ‖O z‖ ^ 2) 3 μ := hC.add hO'
  change MemLp F 3 μ
  refine hBound.of_le hFM (Eventually.of_forall fun z ↦ ?_)
  change ‖‖d + O z‖ ^ 2‖ ≤ ‖2 * ‖d‖ ^ 2 + 2 * ‖O z‖ ^ 2‖
  have h : (0 : ℝ) ≤ 2 * ‖d‖ ^ 2 + 2 * ‖O z‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg h]
  calc
    _ ≤ (‖d‖ + ‖O z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ _ := by nlinarith only [sq_nonneg (‖d‖ - ‖O z‖)]

theorem scatteringMassiveGaussianIntensity_mass_eq (L : SideLength) (D : ℝ) (z : Mode → ℂ) :
    scatteringMassiveGaussianIntensity L D z Set.univ =
      ENNReal.ofReal (‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2) := by
  let u : ScatteringTorusOrbital L := scatteringTorusShift L D + scatteringTorusOrbital L z
  change (coherentIntensity volume u) Set.univ = ENNReal.ofReal (‖u‖ ^ 2)
  rw [coherentIntensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      (Eventually.of_forall fun _ ↦ sq_nonneg _), integral_lp_norm_sq]

set_option maxHeartbeats 750000 in
/-- The shifted Gaussian intensity has finite third moment at every
positive mass and inverse temperature. -/
theorem lintegral_scatteringMassiveGaussianIntensity_mass_cube_ne_top (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) :
    (∫⁻ z, (scatteringMassiveGaussianIntensity L D z Set.univ) ^ 3 ∂scatteringMassiveCoherentModeLaw L β m) ≠ ⊤ := by
  let μ := scatteringMassiveCoherentModeLaw L β m
  let F (z : Mode → ℂ) := ‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2
  have hF : MemLp F 3 μ := memLp_scatteringTorusOrbital_shift_norm_sq L hβ hm
  have hF₀ (z : Mode → ℂ) : 0 ≤ F z := sq_nonneg _
  have hInt : Integrable (fun z ↦ F z ^ 3) μ := by
    refine (hF.integrable_norm_pow (by decide : (3 : ℕ) ≠ 0)).congr (Eventually.of_forall fun z ↦ ?_)
    change ‖F z‖ ^ 3 = F z ^ 3
    rw [Real.norm_of_nonneg (hF₀ z)]
  have hFinite := ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z ↦ pow_nonneg (hF₀ z) (3 : ℕ))).1 hInt.2).ne
  simp_rw [scatteringMassiveGaussianIntensity_mass_eq, ← ENNReal.ofReal_pow (sq_nonneg _)]
  exact hFinite

end
end BoseEinstein
