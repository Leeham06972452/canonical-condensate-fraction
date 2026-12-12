import BoseEinstein.ScatteringTrialWeylNumberMoments
import BoseEinstein.ScatteringTrialWeylSpectralUpper
import BoseEinstein.ScatteringTrialConstantModeGenerating
import BoseEinstein.RescaledIdealThermalBounds
import BoseEinstein.TrialUpperReferenceMean

/-! # Particle number in the Jastrow-tilted displaced thermal trial -/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ComplexConjugate
open private scatteringTorusCoxKernel measurable_scatteringTorusCoxKernel
  from BoseEinstein.ScatteringTrialFullGaussianPosition
open private integral_shifted_scaled_complex_gaussian from BoseEinstein.ScatteringTrialConstantModeGenerating
open private scatteringMassiveCoherentVariance_eq_boseOccupation from BoseEinstein.TrialUpperReferenceMean

noncomputable section

private theorem integrable_mul_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w Y : Ω → ℝ} (hw : Measurable w) (hw₀ : ∀ x, w x ∈ Icc (0 : ℝ) 1)
    (hY : Integrable Y μ) : Integrable (fun x ↦ w x * Y x) μ := by
  refine hY.mono (hw.aestronglyMeasurable.mul hY.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x ↦ by
    rw [norm_mul, Real.norm_of_nonneg (hw₀ x).1]
    exact mul_le_of_le_one_left (norm_nonneg (Y x)) (hw₀ x).2

private theorem mul_tiltedMean_sub_le_logExp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w Y : Ω → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, w x ∈ Icc (0 : ℝ) 1)
    (hY : Integrable Y μ) (hZ : 0 < ∫ x, w x ∂μ) (t : ℝ)
    (hExp : Integrable (fun x ↦ Real.exp (t * (Y x - ∫ y, Y y ∂μ))) μ) :
    t * ((∫ x, w x * Y x ∂μ) / (∫ x, w x ∂μ) - ∫ y, Y y ∂μ) ≤
      -Real.log (∫ x, w x ∂μ) + Real.log (∫ x, Real.exp (t * (Y x - ∫ y, Y y ∂μ)) ∂μ) := by
  let Z := ∫ x, w x ∂μ
  let H (x : Ω) := t * (Y x - ∫ y, Y y ∂μ)
  let A := t * ((∫ x, w x * Y x ∂μ) / Z - ∫ y, Y y ∂μ)
  have hWI : Integrable w μ := by
    simpa using integrable_mul_of_mem_Icc hw hw₀ (integrable_const (1 : ℝ))
  have hYI := integrable_mul_of_mem_Icc hw hw₀ hY
  have hHI : Integrable H μ := (hY.sub (integrable_const _)).const_mul t
  have hEI : Integrable (fun x ↦ w x * Real.exp (H x)) μ :=
    integrable_mul_of_mem_Icc hw hw₀ hExp
  have hLinear : (∫ x, w x * (1 + (H x - A)) ∂μ) = Z := by
    let a := t * (∫ y, Y y ∂μ) + A
    have hEq (x : Ω) : w x * (1 + (H x - A)) = w x +
        (t * (w x * Y x) - a * w x) := by
      dsimp only [H, a]
      ring
    simp_rw [hEq]
    have hDiff : Integrable (fun x ↦ t * (w x * Y x) - a * w x) μ :=
      (hYI.const_mul t).sub (hWI.const_mul a)
    rw [integral_add hWI hDiff,
      integral_sub (hYI.const_mul t) (hWI.const_mul a), integral_const_mul, integral_const_mul]
    change Z + (t * (∫ x, w x * Y x ∂μ) - (t * (∫ y, Y y ∂μ) + A) * Z) = Z
    dsimp only [A]
    field_simp [show Z ≠ 0 from hZ.ne']
    ring
  have hJensen : Z ≤ Real.exp (-A) * (∫ x, Real.exp (H x) ∂μ) := by
    calc
      Z = ∫ x, w x * (1 + (H x - A)) ∂μ := hLinear.symm
      _ ≤ ∫ x, Real.exp (-A) * (w x * Real.exp (H x)) ∂μ := by
        refine integral_mono (integrable_mul_of_mem_Icc hw hw₀
          ((integrable_const _).add (hHI.sub (integrable_const _)))) (hEI.const_mul _) ?_
        intro x
        have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (H x - A)) (hw₀ x).1
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at hx
        convert hx using 1 <;> ring
      _ ≤ Real.exp (-A) * (∫ x, Real.exp (H x) ∂μ) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_mono hEI hExp
          (fun x ↦ mul_le_of_le_one_left (Real.exp_nonneg _) (hw₀ x).2)) (Real.exp_nonneg _)
  have hMomentPos : 0 < ∫ x, Real.exp (H x) ∂μ := by
    by_contra! h
    exact hZ.not_ge (hJensen.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) h))
  have h := Real.log_le_log hZ hJensen
  rw [Real.log_mul (Real.exp_ne_zero _) hMomentPos.ne', Real.log_exp] at h
  change A ≤ -Real.log Z + Real.log (∫ x, Real.exp (H x) ∂μ)
  linarith only [h]

/-- Two opposite exponential tests bound the mean shift under a bounded
Jastrow weight. The proof uses the normalized tilt even when its weight vanishes. -/
theorem trialUpper_tiltedMean_abs_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w Y : Ω → ℝ}
    (hw : Measurable w) (hw₀ : ∀ x, w x ∈ Icc (0 : ℝ) 1)
    (hY : Integrable Y μ) (hZ : 0 < ∫ x, w x ∂μ) {t B : ℝ} (ht : 0 < t)
    (hExp : ∀ s ∈ ({-t, t} : Set ℝ), Integrable (fun x ↦ Real.exp (s * (Y x - ∫ y, Y y ∂μ))) μ)
    (hLog : ∀ s ∈ ({-t, t} : Set ℝ), Real.log (∫ x, Real.exp (s * (Y x - ∫ y, Y y ∂μ)) ∂μ) ≤ B) :
    |(∫ x, w x * Y x ∂μ) / (∫ x, w x ∂μ) - ∫ y, Y y ∂μ| ≤
      (-Real.log (∫ x, w x ∂μ) + B) / t := by
  have h₁ := (mul_tiltedMean_sub_le_logExp hw hw₀ hY hZ t (hExp t (by simp))).trans
    (add_le_add_right (hLog t (by simp)) _)
  have h₂ := (mul_tiltedMean_sub_le_logExp hw hw₀ hY hZ (-t) (hExp (-t) (by simp))).trans
    (add_le_add_right (hLog (-t) (by simp)) _)
  apply abs_le.2
  constructor
  · rw [← neg_div, div_le_iff₀ ht]
    linarith only [h₂]
  · apply (le_div_iff₀ ht).2
    simpa only [mul_comm] using h₁

/-- The paper's choices `m = u^(5/4)` and `t = u^(17/8)` turn the
normalization and log-moment costs into the density error `u^(7/8)`. -/
theorem trialUpper_density_error_of_tiltedMean {u V A C Z μ₀ μ₁ : ℝ}
    (hu : 0 < u) (hV : 0 < V) (hNorm : -Real.log Z ≤ A * V * u ^ 3)
    (hShift : |μ₁ - μ₀| ≤ (-Real.log Z + C * V * (u ^ (17 / 8 : ℝ)) ^ 2 /
      u ^ (5 / 4 : ℝ)) / u ^ (17 / 8 : ℝ)) :
    |μ₁ / V - μ₀ / V| ≤ (A + C) * u ^ (7 / 8 : ℝ) := by
  have ht := Real.rpow_pos_of_pos hu (17 / 8 : ℝ)
  have hS : (u ^ (17 / 8 : ℝ)) ^ 2 / u ^ (5 / 4 : ℝ) = u ^ 3 := by
    rw [← Real.rpow_mul_natCast hu.le, ← Real.rpow_sub hu]
    norm_num
  have hPow : u ^ (7 / 8 : ℝ) * u ^ (17 / 8 : ℝ) = u ^ 3 := by
    rw [← Real.rpow_add hu, show (7 / 8 : ℝ) + 17 / 8 = 3 by norm_num]
    norm_cast
  rw [← sub_div, abs_div, abs_of_pos hV]
  apply (div_le_iff₀ hV).2
  refine hShift.trans ?_
  apply (div_le_iff₀ ht).2
  rw [show C * V * (u ^ (17 / 8 : ℝ)) ^ 2 / u ^ (5 / 4 : ℝ) = C * V * u ^ 3 by
    rw [mul_div_assoc (C * V), hS]]
  calc
    _ ≤ A * V * u ^ 3 + C * V * u ^ 3 := add_le_add_left hNorm _
    _ = (A + C) * V * (u ^ (7 / 8 : ℝ) * u ^ (17 / 8 : ℝ)) := by rw [hPow]; ring
    _ = _ := by ring

local instance trialUpperConditioningOrbitalMeasurableSpace (L : SideLength) :
    MeasurableSpace (ScatteringTorusOrbital L) := borel _
local instance trialUpperConditioningOrbitalBorelSpace (L : SideLength) :
    BorelSpace (ScatteringTorusOrbital L) := ⟨rfl⟩

private theorem lintegral_coherentPoissonPosition_count_exp {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (t : ℝ) :
    (∫⁻ X : CoherentPositionConfiguration Ω, ENNReal.ofReal (Real.exp (t * (X.1 : ℝ)))
      ∂coherentPoissonPosition ν) =
      ENNReal.ofReal (Real.exp ((Real.exp t - 1) * ν.real univ)) := by
  rw [lintegral_coherentPoissonPosition_count ν (fun n ↦ ENNReal.ofReal (Real.exp (t * (n : ℝ))))]
  have hTerm (n : ℕ) : ENNReal.ofReal (Real.exp (t * (n : ℝ))) = ENNReal.ofReal (Real.exp t) ^ n := by
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_comm]
  simp_rw [hTerm, mul_assoc, ← mul_pow]
  rw [coherentConfigurationWeight_tsum_pow ν (ENNReal.mul_ne_top (measure_ne_top ν _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  congr 2
  rw [Measure.real]
  ring

/-- The full physical Weyl count has the exponential transform of a mixed
Poisson count, including positive test parameters. -/
theorem trialUpper_weylCount_exp (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) (t : ℝ) :
    (∫⁻ X : CoherentPositionConfiguration (Torus L), ENNReal.ofReal (Real.exp (t * (X.1 : ℝ)))
      ∂weylDisplacedThermalPosition L hβ hm D) =
      ∫⁻ z, ENNReal.ofReal (Real.exp ((Real.exp t - 1) *
        ‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2))
        ∂scatteringMassiveCoherentModeLaw L β m := by
  let c := scatteringTorusShift L D
  let O := scatteringTorusOrbital L
  let μ := scatteringMassiveCoherentModeLaw L β m
  let F (X : CoherentPositionConfiguration (Torus L)) := ENNReal.ofReal (Real.exp (t * (X.1 : ℝ)))
  have hF : Measurable F := measurable_coherentPosition_of_sectors (fun n ↦ by
    change Measurable (fun _ : Fin n → Torus L ↦ ENNReal.ofReal (Real.exp (t * (n : ℝ))))
    exact measurable_const)
  have hK : AEMeasurable (fun z ↦ scatteringTorusCoxKernel L (c + O z)) μ :=
    (measurable_scatteringTorusCoxKernel L).comp_aemeasurable
      ((continuous_const.add continuous_id).measurable.comp_aemeasurable
        (aemeasurable_scatteringTorusOrbital L hβ hm))
  rw [weylDisplacedThermalPosition_eq_gaussianCox L hβ hm hD, scatteringMassiveGaussianCoxPosition,
    Measure.lintegral_bind hK hF.aemeasurable]
  apply lintegral_congr
  intro z
  let ν := scatteringMassiveGaussianIntensity L D z
  change (∫⁻ X, F X ∂coherentPoissonPosition ν) = _
  rw [lintegral_coherentPoissonPosition_count_exp ν t, Measure.real,
    scatteringMassiveGaussianIntensity_mass_eq, ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem aemeasurable_trialUpper_gaussianIntensity (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (D : ℝ) :
    AEMeasurable (fun z ↦ ‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2)
      (scatteringMassiveCoherentModeLaw L β m) :=
  ((continuous_const.add continuous_id).norm.pow 2).measurable.comp_aemeasurable
    (aemeasurable_scatteringTorusOrbital L hβ hm)

private theorem trialUpper_count_integrable (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) :
    Integrable (fun X : CoherentPositionConfiguration (Torus L) ↦ (X.1 : ℝ))
      (weylDisplacedThermalPosition L hβ hm D) := by
  have hM : Measurable (fun X : CoherentPositionConfiguration (Torus L) ↦ (X.1 : ℝ)) :=
    measurable_coherentPosition_of_sectors (fun n ↦ by
      change Measurable (fun _ : Fin n → Torus L ↦ (n : ℝ))
      exact measurable_const)
  refine ⟨hM.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    fun X : CoherentPositionConfiguration (Torus L) ↦ Nat.cast_nonneg X.1)).2 ?_⟩
  exact lt_top_iff_ne_top.2 (lintegral_weylDisplacedThermalPosition_count_ne_top L hβ hm hD)

/-- The reference mean particle number is the mean of the total Gaussian
intensity on the full torus. -/
theorem trialUpper_weylCount_mean (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) :
    (∫ X : CoherentPositionConfiguration (Torus L), (X.1 : ℝ)
      ∂weylDisplacedThermalPosition L hβ hm D) =
      ∫ z, ‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2
        ∂scatteringMassiveCoherentModeLaw L β m :=
  (integral_weylDisplacedThermalPosition_count L hβ hm hD).trans
    (integral_scatteringTorusOrbital_shift_norm_sq L hβ hm hD).symm

/-- The centered logarithmic count transform is the centered Gaussian
intensity transform at `exp t - 1` plus the Poisson centering correction. -/
theorem trialUpper_weylCount_centered_logExp (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) (t : ℝ) :
    let ν := weylDisplacedThermalPosition L hβ hm D
    let γ := scatteringMassiveCoherentModeLaw L β m
    let Y := fun z ↦ ‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2
    let a := ∫ z, Y z ∂γ
    let q := Real.exp t - 1
    Integrable (fun z ↦ Real.exp (q * (Y z - a))) γ →
      Integrable (fun X ↦ Real.exp (t * ((X.1 : ℝ) - a))) ν ∧
      Real.log (∫ X, Real.exp (t * ((X.1 : ℝ) - a)) ∂ν) =
        Real.log (∫ z, Real.exp (q * (Y z - a)) ∂γ) + (q - t) * a := by
  intro ν γ Y a q hExp
  let C (X : CoherentPositionConfiguration (Torus L)) := Real.exp (t * ((X.1 : ℝ) - a))
  let G (z : Mode → ℂ) := Real.exp (q * (Y z - a))
  have hC : Measurable C := measurable_coherentPosition_of_sectors (fun n ↦ by
    change Measurable (fun _ : Fin n → Torus L ↦ Real.exp (t * ((n : ℝ) - a)))
    exact measurable_const)
  have hCx (X : CoherentPositionConfiguration (Torus L)) :
      ENNReal.ofReal (C X) = ENNReal.ofReal (Real.exp (-(t * a))) *
        ENNReal.ofReal (Real.exp (t * (X.1 : ℝ))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply congrArg (fun r ↦ ENNReal.ofReal (Real.exp r))
    ring
  have hGx (z : Mode → ℂ) : ENNReal.ofReal (Real.exp (q * Y z)) =
      ENNReal.ofReal (Real.exp (q * a)) * ENNReal.ofReal (G z) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply congrArg (fun r ↦ ENNReal.ofReal (Real.exp r))
    ring
  have hExpM : AEMeasurable (fun z ↦ ENNReal.ofReal (G z)) γ :=
    hExp.aemeasurable.ennreal_ofReal
  have hEquality : (∫⁻ X, ENNReal.ofReal (C X) ∂ν) =
      ENNReal.ofReal (Real.exp ((q - t) * a) * (∫ z, G z ∂γ)) := by
    simp_rw [hCx]
    rw [lintegral_const_mul _ (measurable_coherentPosition_of_sectors (fun n ↦ by
      change Measurable (fun _ : Fin n → Torus L ↦ ENNReal.ofReal (Real.exp (t * (n : ℝ))))
      exact measurable_const)),
      trialUpper_weylCount_exp L hβ hm hD t]
    change ENNReal.ofReal (Real.exp (-(t * a))) * (∫⁻ z, ENNReal.ofReal (Real.exp (q * Y z)) ∂γ) = _
    simp_rw [hGx]
    rw [lintegral_const_mul'' _ hExpM, ← ofReal_integral_eq_lintegral_ofReal hExp
      (Eventually.of_forall fun z ↦ Real.exp_nonneg _), ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 3
    ring
  have hInt : Integrable C ν := ⟨hC.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).2
      (hEquality ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)] at hEquality
  have hReal := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.exp_nonneg _)
    (mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ ↦ Real.exp_nonneg _))).1 hEquality
  have hGpos : 0 < ∫ z, G z ∂γ := integral_exp_pos hExp
  change Real.log (∫ X, C X ∂ν) = Real.log (∫ z, G z ∂γ) + (q - t) * a
  rw [hReal, Real.log_mul (Real.exp_ne_zero _) hGpos.ne', Real.log_exp, add_comm]

/-- Conditioning on the Gaussian intensity preserves the scale `V t²/m`
for the centered number transform. -/
theorem trialUpper_weylCount_centered_logExp_le (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hm₁ : m ≤ 1) (hD : 0 ≤ D)
    {t B C : ℝ} (ht : |t| ≤ 1) (hC : 0 ≤ C) :
    let V := L.val ^ 3
    let ν := weylDisplacedThermalPosition L hβ hm D
    let γ := scatteringMassiveCoherentModeLaw L β m
    let Y := fun z ↦ ‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2
    let a := ∫ z, Y z ∂γ
    let q := Real.exp t - 1
    a ≤ B * V → Integrable (fun z ↦ Real.exp (q * (Y z - a))) γ →
    Real.log (∫ z, Real.exp (q * (Y z - a)) ∂γ) ≤ C * V * q ^ 2 / m →
      Integrable (fun X ↦ Real.exp (t * ((X.1 : ℝ) - ∫ x, (x.1 : ℝ) ∂ν))) ν ∧
      Real.log (∫ X, Real.exp (t * ((X.1 : ℝ) - ∫ x, (x.1 : ℝ) ∂ν)) ∂ν) ≤
        (4 * C + B) * V * t ^ 2 / m := by
  intro V ν γ Y a q ha hExp hLog
  have hV : 0 < V := pow_pos L.property _
  have hMean : (∫ X : CoherentPositionConfiguration (Torus L), (X.1 : ℝ) ∂ν) = a :=
    trialUpper_weylCount_mean L hβ hm hD
  obtain ⟨hInt, hEq⟩ := trialUpper_weylCount_centered_logExp L hβ hm hD t hExp
  rw [hMean]
  refine ⟨hInt, hEq.le.trans ?_⟩
  have hRemainder : |q - t| ≤ t ^ 2 := Real.abs_exp_sub_one_sub_id_le ht
  have htSq : t ^ 2 ≤ |t| := by
    rw [← sq_abs t, pow_two]
    exact mul_le_of_le_one_left (abs_nonneg _) ht
  have hqAbs : |q| ≤ 2 * |t| := calc
    _ = |q - t + t| := by rw [sub_add_cancel]
    _ ≤ |q - t| + |t| := abs_add_le _ _
    _ ≤ 2 * |t| := by linarith only [hRemainder, htSq]
  have hqSq : q ^ 2 ≤ 4 * t ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg q) hqAbs 2
    rwa [sq_abs, mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have ha₀ : 0 ≤ a := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hCorr : (q - t) * a ≤ B * V * t ^ 2 / m := calc
    _ ≤ t ^ 2 * a := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hRemainder) ha₀
    _ ≤ t ^ 2 * (B * V) := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ = B * V * t ^ 2 := by ring
    _ ≤ B * V * t ^ 2 / m := (le_div_iff₀ hm).2
      (mul_le_of_le_one_right (mul_nonneg (ha₀.trans ha) (sq_nonneg _)) hm₁)
  have hTerm : C * V * q ^ 2 / m ≤ C * V * (4 * t ^ 2) / m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqSq (mul_nonneg hC hV.le)) hm.le
  have h := add_le_add (hLog.trans hTerm) hCorr
  refine h.trans_eq ?_
  ring

/-- For the actual Weyl trial, a normalization loss and two small centered
count moments give the explicit paper-scale error in the particle density. -/
theorem trialUpper_weylScattering_countDensity_le (L : SideLength) {β u D : ℝ}
    (hβ : 0 < β) (hu : 0 < u) (hD : 0 ≤ D) (f : ScatteringTrialProfile L) (A C : ℝ) :
    let V := L.val ^ 3
    let m := u ^ (5 / 4 : ℝ)
    let t := u ^ (17 / 8 : ℝ)
    let ν := weylDisplacedThermalPosition L hβ (Real.rpow_pos_of_pos hu (5 / 4 : ℝ)) D
    let w := fun X : CoherentPositionConfiguration (Torus L) ↦ f.factor X.1 X.2 ^ 2
    let Y := fun X : CoherentPositionConfiguration (Torus L) ↦ (X.1 : ℝ)
    let Z := ∫ x, w x ∂ν
    (-Real.log Z ≤ A * V * u ^ 3) →
    (∀ s ∈ ({-t, t} : Set ℝ), Integrable (fun x ↦ Real.exp (s * (Y x - ∫ y, Y y ∂ν))) ν ∧
      Real.log (∫ x, Real.exp (s * (Y x - ∫ y, Y y ∂ν)) ∂ν) ≤ C * V * t ^ 2 / m) →
    abs (((∫ x, w x * Y x ∂ν) / Z) / V - (∫ x, Y x ∂ν) / V) ≤ (A + C) * u ^ (7 / 8 : ℝ) := by
  intro V m t ν w Y Z hNorm hLog
  have hm : 0 < m := Real.rpow_pos_of_pos hu (5 / 4 : ℝ)
  obtain ⟨c, hc₀, hc⟩ := exists_pos_le_weylScatteringSectorTrace (L := L) hβ hm D
  have hZ : 0 < Z := hc₀.trans_le ((hc f).trans_eq (weylScatteringSectorTrace_hasSum hβ hm f).tsum_eq)
  have hw : Measurable w := measurable_coherentPosition_of_sectors (fun n ↦ (f.measurable_factor n).pow_const 2)
  have hw₀ (X : CoherentPositionConfiguration (Torus L)) : w X ∈ Icc (0 : ℝ) 1 := by
    refine ⟨sq_nonneg _, ?_⟩
    have h := f.factor_mem_Icc X.1 X.2
    simpa only [w, one_pow] using pow_le_pow_left₀ h.1 h.2 2
  have hTilt := trialUpper_tiltedMean_abs_sub_le hw hw₀ (trialUpper_count_integrable L hβ hm hD) hZ
    (Real.rpow_pos_of_pos hu (17 / 8 : ℝ)) (fun s hs ↦ (hLog s hs).1) (fun s hs ↦ (hLog s hs).2)
  exact trialUpper_density_error_of_tiltedMean hu (pow_pos L.property _) hNorm hTilt

private theorem trialUpper_gaussian_complete_square {g t : ℝ} (hg : 0 ≤ g) (ha : 0 < 1 - t * g)
    (d z : ℂ) :
    ‖z‖ ^ 2 - t * ‖d + Real.sqrt g • z‖ ^ 2 =
      (1 - t * g) * ‖z + (-t * Real.sqrt g / (1 - t * g)) • d‖ ^ 2 -
        (t / (1 - t * g)) * ‖d‖ ^ 2 := by
  let r := Real.sqrt g
  let a := 1 - t * r ^ 2
  have ha : 0 < a := by simpa only [a, r, Real.sq_sqrt hg] using ha
  rw [← Real.sq_sqrt hg, Real.sqrt_sq (Real.sqrt_nonneg g)]
  change ‖z‖ ^ 2 - t * ‖d + r • z‖ ^ 2 = a * ‖z + (-t * r / a) • d‖ ^ 2 - (t / a) * ‖d‖ ^ 2
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  field_simp [show a ≠ 0 from ha.ne']
  dsimp only [a]
  ring

set_option maxHeartbeats 800000 in
/-- The exact one-mode Gaussian transform for every real parameter below
the variance pole, including the positive parameters needed for the count. -/
theorem trialUpper_modeGaussian_exp {q t : ℝ} (hq : 0 < q) (hq₁ : q < 1) (d : ℂ)
    (ha : 0 < 1 - t * (q / (1 - q))) :
    let a := 1 - t * (q / (1 - q))
    (∫ z, Real.exp (t * ‖d + z‖ ^ 2) ∂scatteringModeCoherentLaw q) =
      a⁻¹ * Real.exp ((t / a) * ‖d‖ ^ 2) := by
  intro a
  let g := q / (1 - q)
  let r := Real.sqrt g
  have hg : 0 ≤ g := (div_pos hq (sub_pos.2 hq₁)).le
  let c : ℂ := (-t * r / a) • d
  let f (z : ℂ) := Real.exp (t * ‖d + z‖ ^ 2)
  have hf : Continuous f := by unfold f; fun_prop
  have hr : Measurable (fun z : ℂ ↦ r • z) := by fun_prop
  change (∫ z, f z ∂(numberStateHusimiMeasure 0).map (fun z : ℂ ↦ r • z)) = _
  rw [integral_map hr.aemeasurable hf.measurable.aestronglyMeasurable, numberStateHusimiMeasure,
    integral_withDensity_eq_integral_toReal_smul (numberStateHusimiDensity_continuous 0).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hEq (z : ℂ) : (ENNReal.ofReal (numberStateHusimiDensity 0 z)).toReal • f (r • z) =
      (Real.exp ((t / a) * ‖d‖ ^ 2) / Real.pi) * Real.exp (-a * ‖z + c‖ ^ 2) := by
    simp only [smul_eq_mul, numberStateHusimiDensity, mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, f]
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-‖z‖ ^ 2) / Real.pi),
      div_mul_eq_mul_div, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    have h := trialUpper_gaussian_complete_square hg ha d z
    change ‖z‖ ^ 2 - t * ‖d + r • z‖ ^ 2 = a * ‖z + c‖ ^ 2 - (t / a) * ‖d‖ ^ 2 at h
    linear_combination -h
  rw [integral_congr_ae (Eventually.of_forall hEq), integral_const_mul,
    integral_shifted_scaled_complex_gaussian a ha c]
  field_simp [Real.pi_ne_zero, ha.ne']

private theorem trialUpper_log_remainder_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    -Real.log (1 - x) - x ≤ 2 * x ^ 2 := by
  have h : 0 < 1 - x := by linarith only [(abs_le.mp hx).2]
  have hLog := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hLog
  have hInv : (1 - x)⁻¹ - 1 - x = x ^ 2 / (1 - x) := by field_simp [h.ne']; ring
  have hNonneg : 0 ≤ x ^ 2 * (1 - 2 * x) :=
    mul_nonneg (sq_nonneg x) (by linarith only [(abs_le.mp hx).2])
  calc
    _ ≤ (1 - x)⁻¹ - 1 - x := sub_le_sub_right hLog _
    _ = x ^ 2 / (1 - x) := hInv
    _ ≤ _ := (div_le_iff₀ h).2 (by nlinarith only [hNonneg])

/-- The centered one-mode exponential moment consists of a thermal
quadratic remainder and the displaced coherent contribution. -/
theorem trialUpper_modeGaussian_centered_logExp {q t : ℝ} (hq : 0 < q) (hq₁ : q < 1) (d : ℂ) :
    let g := q / (1 - q)
    |t * g| ≤ 1 / 2 →
    let F := fun z : ℂ ↦ Real.exp (t * (‖d + z‖ ^ 2 - (g + ‖d‖ ^ 2)))
    Integrable F (scatteringModeCoherentLaw q) ∧
      Real.log (∫ z, F z ∂scatteringModeCoherentLaw q) ≤ 2 * t ^ 2 * g * (g + ‖d‖ ^ 2) := by
  intro g ht F
  let a := 1 - t * g
  have hg : 0 ≤ g := div_nonneg hq.le (sub_pos.2 hq₁).le
  have ha : 0 < a := by dsimp only [a]; linarith only [(abs_le.mp ht).2]
  have hHalf : (1 / 2 : ℝ) ≤ a := by dsimp only [a]; linarith only [(abs_le.mp ht).2]
  have hI : (∫ z, F z ∂scatteringModeCoherentLaw q) =
      a⁻¹ * Real.exp ((t / a) * ‖d‖ ^ 2 - t * (g + ‖d‖ ^ 2)) := by
    have hF (z : ℂ) : F z = Real.exp (-(t * (g + ‖d‖ ^ 2))) * Real.exp (t * ‖d + z‖ ^ 2) := by
      rw [← Real.exp_add]
      apply congrArg Real.exp
      ring
    simp_rw [hF]
    rw [integral_const_mul, trialUpper_modeGaussian_exp hq hq₁ d ha]
    change Real.exp _ * (a⁻¹ * Real.exp _) = _
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hIpos : 0 < ∫ z, F z ∂scatteringModeCoherentLaw q := by rw [hI]; positivity
  refine ⟨Integrable.of_integral_ne_zero hIpos.ne', ?_⟩
  rw [hI, Real.log_mul (inv_ne_zero ha.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
  have hDecomp : -Real.log a + ((t / a) * ‖d‖ ^ 2 - t * (g + ‖d‖ ^ 2)) =
      (-Real.log a - t * g) + (t ^ 2 * g * ‖d‖ ^ 2) / a := by
    field_simp [ha.ne']
    dsimp only [a]
    ring
  rw [hDecomp]
  have hNonneg : 0 ≤ (t ^ 2 * g * ‖d‖ ^ 2) * (2 * a - 1) :=
    mul_nonneg (by positivity) (by linarith only [hHalf])
  have hBound : t ^ 2 * g * ‖d‖ ^ 2 / a ≤ 2 * (t ^ 2 * g * ‖d‖ ^ 2) :=
    (div_le_iff₀ ha).2 (by nlinarith only [hNonneg])
  calc
    _ ≤ 2 * (t * g) ^ 2 + 2 * (t ^ 2 * g * ‖d‖ ^ 2) := add_le_add (trialUpper_log_remainder_le ht) hBound
    _ = _ := by ring

/-- Independence adds the centered thermal and coherent remainders over
any finite set of modes. -/
theorem trialUpper_finiteGaussianCenteredMoment_le {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (hq : ∀ i, 0 < q i) (hq₁ : ∀ i, q i < 1) (d : ι → ℂ) (t : ℝ) :
    let g := fun i ↦ q i / (1 - q i)
    (∀ i, |t * g i| ≤ 1 / 2) →
    (∫⁻ z, ENNReal.ofReal (Real.exp (t * ∑ i, (‖d i + z i‖ ^ 2 - (g i + ‖d i‖ ^ 2))))
      ∂scatteringFiniteModeCoherentLaw q) ≤
      ENNReal.ofReal (Real.exp (2 * t ^ 2 * ∑ i, g i * (g i + ‖d i‖ ^ 2))) := by
  intro g ht
  let F (i : ι) (z : ℂ) := Real.exp (t * (‖d i + z‖ ^ 2 - (g i + ‖d i‖ ^ 2)))
  have hM (i : ι) : Measurable (fun z ↦ ENNReal.ofReal (F i z)) := by dsimp only [F]; fun_prop
  have hFactor (z : ι → ℂ) :
      ENNReal.ofReal (Real.exp (t * ∑ i, (‖d i + z i‖ ^ 2 - (g i + ‖d i‖ ^ 2)))) =
      ∏ i, ENNReal.ofReal (F i (z i)) := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
  simp_rw [hFactor]
  rw [scatteringFiniteModeCoherentLaw, lintegral_fintype_prod_ennreal _ _ hM,
    Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _)]
  refine Finset.prod_le_prod (fun i _ ↦ ?_)
  obtain ⟨hI, hLog⟩ := trialUpper_modeGaussian_centered_logExp (hq i) (hq₁ i) (d i) (ht i)
  have hPos : 0 < ∫ z, F i z ∂scatteringModeCoherentLaw (q i) := integral_exp_pos hI
  have hExp := Real.exp_le_exp.2 hLog
  change Real.exp (Real.log (∫ z, F i z ∂scatteringModeCoherentLaw (q i))) ≤
    Real.exp (2 * t ^ 2 * g i * (g i + ‖d i‖ ^ 2)) at hExp
  rw [Real.exp_log hPos] at hExp
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ ↦ Real.exp_nonneg _), mul_assoc]
  exact ENNReal.ofReal_le_ofReal (by simpa only [mul_assoc] using hExp)

private theorem trialUpper_shiftedFiniteOrbital_norm_sq (L : SideLength) (D : ℝ)
    {A : Finset Mode} (hA : (0 : Mode) ∈ A) (z : Mode → ℂ) :
    let d := fun k : Mode ↦ if k = 0 then constantOrbitalDisplacement L D else 0
    ‖scatteringTorusShift L D + scatteringFiniteTorusOrbital L A z‖ ^ 2 =
      ∑ k ∈ A, ‖d k + z k‖ ^ 2 := by
  intro d
  have hShift : (∑ k ∈ A, d k • scatteringTorusMode L k) = scatteringTorusShift L D := by
    rw [Finset.sum_eq_single_of_mem 0 hA (fun k _ hk ↦ by simp [d, hk])]
    simp [d, scatteringTorusShift]
  rw [← hShift, scatteringFiniteTorusOrbital, ← Finset.sum_add_distrib]
  simp_rw [← add_smul]
  rw [@norm_sq_eq_re_inner ℂ, (orthonormal_scatteringTorusMode L).inner_sum]
  change (∑ k ∈ A, conj (d k + z k) * (d k + z k)).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

set_option maxHeartbeats 1000000 in
/-- The full physical Gaussian intensity satisfies a centered quadratic
log-moment bound, with the variance cap multiplying the sum of all mean
mode occupations and the squared shift. -/
theorem trialUpper_gaussianIntensity_centered_logExp_le (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (D : ℝ) {t M : ℝ} (hM : 0 ≤ M) (ht : |t| * M ≤ 1 / 2) :
    let q := massiveIdealModeWeight L β m
    let g := fun k ↦ q k / (1 - q k)
    let a := (∑' k, g k) + ‖constantOrbitalDisplacement L D‖ ^ 2
    let γ := scatteringMassiveCoherentModeLaw L β m
    let F := fun z ↦ Real.exp (t * (‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2 - a))
    (∀ k, g k ≤ M) → Integrable F γ ∧ Real.log (∫ z, F z ∂γ) ≤ 2 * t ^ 2 * M * a := by
  intro q g a γ F hgM
  let d (k : Mode) := if k = 0 then constantOrbitalDisplacement L D else 0
  let A := scatteringCoherentModeExhaustion
  let aN (n : ℕ) := (∑ k ∈ A n, g k) + ‖constantOrbitalDisplacement L D‖ ^ 2
  let G (n : ℕ) (z : Mode → ℂ) := ENNReal.ofReal (Real.exp (t *
    ∑ k ∈ A n, (‖d k + z k‖ ^ 2 - (g k + ‖d k‖ ^ 2))))
  have hq (k : Mode) : 0 < q k := Real.exp_pos _
  have hq₁ (k : Mode) : q k < 1 := Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos hβ (add_pos_of_nonneg_of_pos
      (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _)) hm)))
  have hg₀ (k : Mode) : 0 ≤ g k := div_nonneg (hq k).le (sub_pos.2 (hq₁ k)).le
  have hgS : Summable g := summable_massiveIdealCoherentVariance L hβ hm
  have hdSum (n : ℕ) : (∑ k ∈ A n, ‖d k‖ ^ 2) = ‖constantOrbitalDisplacement L D‖ ^ 2 := by
    rw [Finset.sum_eq_single_of_mem 0 (scatteringCoherentModeExhaustion_has_zero n)
      (fun k _ hk ↦ by simp [d, hk])]
    simp [d]
  have hAN (n : ℕ) : (∑ k ∈ A n, (g k + ‖d k‖ ^ 2)) = aN n := by
    rw [Finset.sum_add_distrib, hdSum]
  have htK (k : Mode) : |t * g k| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (hg₀ k)]
    exact (mul_le_mul_of_nonneg_left (hgM k) (abs_nonneg _)).trans ht
  have hGM (n : ℕ) : Measurable (G n) := by
    apply (Real.measurable_exp.comp ((Finset.measurable_fun_sum _ (fun k _ ↦ ?_)).const_mul t)).ennreal_ofReal
    have hk : Measurable (fun z : Mode → ℂ ↦ d k + z k) := measurable_const.add (measurable_pi_apply k)
    exact (hk.norm.pow_const 2).sub_const _
  have hFinite (n : ℕ) : (∫⁻ z, G n z ∂γ) ≤ ENNReal.ofReal (Real.exp (2 * t ^ 2 * M * a)) := by
    let H (z : A n → ℂ) := ENNReal.ofReal (Real.exp (t *
      ∑ k : A n, (‖d k.val + z k‖ ^ 2 - (g k.val + ‖d k.val‖ ^ 2))))
    have hHM : Measurable H := by
      apply (Real.measurable_exp.comp ((Finset.measurable_fun_sum _ (fun k _ ↦ ?_)).const_mul t)).ennreal_ofReal
      have hk : Measurable (fun z : A n → ℂ ↦ d k.val + z k) := measurable_const.add (measurable_pi_apply k)
      exact (hk.norm.pow_const 2).sub_const _
    have hGH (z : Mode → ℂ) : G n z = H ((A n).restrict z) := by
      change G n z = ENNReal.ofReal (Real.exp (t *
        ∑ k : A n, (‖d k.val + z k.val‖ ^ 2 - (g k.val + ‖d k.val‖ ^ 2))))
      rw [Finset.sum_coe_sort (A n) (fun k ↦ ‖d k + z k‖ ^ 2 - (g k + ‖d k‖ ^ 2))]
    simp_rw [hGH]
    rw [← lintegral_map hHM (measurable_pi_iff.2 fun k ↦ measurable_pi_apply k.val),
      scatteringMassiveCoherentModeLaw_map_restrict]
    refine (trialUpper_finiteGaussianCenteredMoment_le (fun k : A n ↦ q k.val) (fun k ↦ hq k.val)
      (fun k ↦ hq₁ k.val) (fun k ↦ d k.val) t (fun k ↦ htK k.val)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    change 2 * t ^ 2 * ∑ k : A n, (g k.val * (g k.val + ‖d k.val‖ ^ 2)) ≤ 2 * t ^ 2 * M * a
    rw [Finset.sum_coe_sort (A n) (fun k ↦ g k * (g k + ‖d k‖ ^ 2))]
    have hRow (k : Mode) : g k * (g k + ‖d k‖ ^ 2) ≤ M * (g k + ‖d k‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (hgM k) (add_nonneg (hg₀ k) (sq_nonneg _))
    have hSum := Finset.sum_le_sum (s := A n) (fun k _ ↦ hRow k)
    rw [← Finset.mul_sum, hAN] at hSum
    have haLe : aN n ≤ a := add_le_add_left (hgS.sum_le_tsum (A n) (fun k _ ↦ hg₀ k)) _
    rw [mul_assoc (2 * t ^ 2)]
    exact mul_le_mul_of_nonneg_left (hSum.trans (mul_le_mul_of_nonneg_left haLe hM)) (by positivity)
  have hLimit : ∀ᵐ z ∂γ, Tendsto (fun n ↦ G n z) atTop (𝓝 (ENNReal.ofReal (F z))) := by
    filter_upwards [ae_memℓp_scatteringMassiveCoherentModeLaw L hβ hm] with z hz
    have hNorm := ((tendsto_const_nhds (x := scatteringTorusShift L D)).add
      ((tendsto_scatteringFiniteTorusOrbital L hz).comp tendsto_scatteringCoherentModeExhaustion)).norm.pow 2
    have hCenter : Tendsto aN atTop (𝓝 a) :=
      (hgS.hasSum.comp tendsto_scatteringCoherentModeExhaustion).add tendsto_const_nhds
    have hExp := (ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
      ((hNorm.sub hCenter).const_mul t)
    have hGN (n : ℕ) : G n z = ENNReal.ofReal (Real.exp (t *
        (‖scatteringTorusShift L D + scatteringFiniteTorusOrbital L (A n) z‖ ^ 2 - aN n))) := by
      dsimp only [G]
      rw [Finset.sum_sub_distrib, hAN, trialUpper_shiftedFiniteOrbital_norm_sq L D
        (scatteringCoherentModeExhaustion_has_zero n) z]
    simpa only [hGN, F, A, Function.comp_def] using hExp
  have hIn : (∫⁻ z, ENNReal.ofReal (F z) ∂γ) ≤ ENNReal.ofReal (Real.exp (2 * t ^ 2 * M * a)) := calc
    _ = ∫⁻ z, liminf (fun n ↦ G n z) atTop ∂γ := lintegral_congr_ae (hLimit.mono fun _ h ↦ h.liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ z, G n z ∂γ) atTop := lintegral_liminf_le hGM
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hFinite)
  have hFM : AEMeasurable F γ := Real.measurable_exp.comp_aemeasurable
    (((aemeasurable_trialUpper_gaussianIntensity L hβ hm D).sub_const a).const_mul t)
  have hInt : Integrable F γ := ⟨hFM.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).2
      (hIn.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)] at hIn
  have hLe := ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le |>.1 hIn
  exact (Real.log_le_log (integral_exp_pos hInt) hLe).trans_eq (Real.log_exp _)

set_option maxHeartbeats 4000000 in
/-- The actual massive Weyl particle count has the required quadratic
log-moment bound whenever the displacement plus thermal density is bounded. -/
theorem trialUpper_weylCount_logExp_le (L : SideLength) {β m D t B : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hm₁ : m ≤ 1) (hD : 0 ≤ D) (ht : |t| ≤ 1)
    (hSmall : 4 * |t| ≤ β * m) (hB : D + massiveIdealBoxDensity L β m ≤ B) :
    let ν := weylDisplacedThermalPosition L hβ hm D
    let a := (D + massiveIdealBoxDensity L β m) * L.val ^ 3
    Integrable (fun x ↦ Real.exp (t * ((x.1 : ℝ) - a))) ν ∧
      Real.log (∫ x, Real.exp (t * ((x.1 : ℝ) - a)) ∂ν) ≤
        (8 * B / β + B) * L.val ^ 3 * t ^ 2 / m := by
  intro ν a
  let V := L.val ^ 3
  let q := Real.exp t - 1
  let M := (β * m)⁻¹
  let γ := scatteringMassiveCoherentModeLaw L β m
  let G := fun k ↦ massiveIdealModeWeight L β m k / (1 - massiveIdealModeWeight L β m k)
  let Y := fun z ↦ ‖scatteringTorusShift L D + scatteringTorusOrbital L z‖ ^ 2
  have hV : 0 < V := pow_pos L.property _
  have hβm : 0 < β * m := mul_pos hβ hm
  have hM : 0 ≤ M := inv_nonneg.mpr hβm.le
  have hGM (k : Mode) : G k ≤ M := by
    have hGap : β * m ≤ idealModeGap L β m k := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg rescaledKineticCoefficient_pos.le (sq_nonneg _))) hβ.le
    rw [show G k = boseOccupation (idealModeGap L β m k) from
      scatteringMassiveCoherentVariance_eq_boseOccupation L hβ hm k]
    exact (boseOccupation_le_inv_gap (hβm.trans_le hGap)).trans
      (by simpa only [one_div] using (div_le_div_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num) hβm hGap))
  have hMean : (∫ z, Y z ∂γ) = a := integral_scatteringTorusOrbital_shift_norm_sq L hβ hm hD
  have ha : a ≤ B * V := mul_le_mul_of_nonneg_right hB hV.le
  have hB₀ : 0 ≤ B := nonneg_of_mul_nonneg_left ((integral_nonneg (fun _ ↦ sq_nonneg _)).trans
    (hMean.symm ▸ ha)) hV
  have hCenter : (∑' k, G k) + ‖constantOrbitalDisplacement L D‖ ^ 2 = a := by
    simp_rw [show ∀ k, G k = boseOccupation (idealModeGap L β m k) from
      scatteringMassiveCoherentVariance_eq_boseOccupation L hβ hm]
    have hShift : ‖constantOrbitalDisplacement L D‖ ^ 2 = D * V := by
      rw [constantOrbitalDisplacement, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg hD hV.le)]
    rw [hShift]
    dsimp only [a, massiveIdealBoxDensity]
    rw [add_mul, div_mul_cancel₀ _ hV.ne', add_comm]
  have htSq : t ^ 2 ≤ |t| := by
    rw [← sq_abs t, pow_two]
    exact mul_le_of_le_one_left (abs_nonneg _) ht
  have hq : |q| ≤ 2 * |t| := calc
    _ = |q - t + t| := by rw [sub_add_cancel]
    _ ≤ |q - t| + |t| := abs_add_le _ _
    _ ≤ _ := by linarith only [Real.abs_exp_sub_one_sub_id_le ht, htSq]
  have hqM : |q| * M ≤ 1 / 2 := by
    rw [show M = (β * m)⁻¹ from rfl, ← div_eq_mul_inv]
    exact (div_le_iff₀ hβm).2 (by linarith only [hq, hSmall])
  have hGauss := trialUpper_gaussianIntensity_centered_logExp_le L hβ hm D hM hqM hGM
  change Integrable (fun z ↦ Real.exp (q * (Y z - ((∑' k, G k) + ‖constantOrbitalDisplacement L D‖ ^ 2)))) γ ∧
    Real.log (∫ z, Real.exp (q * (Y z - ((∑' k, G k) + ‖constantOrbitalDisplacement L D‖ ^ 2))) ∂γ) ≤
      2 * q ^ 2 * M * ((∑' k, G k) + ‖constantOrbitalDisplacement L D‖ ^ 2) at hGauss
  rw [hCenter] at hGauss
  have hGaussBound := hGauss.2.trans (mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * q ^ 2 * M by positivity))
  have hEq : 2 * q ^ 2 * M * (B * V) = (2 * B / β) * V * q ^ 2 / m := by
    dsimp only [M]
    field_simp [hβ.ne', hm.ne']
  rw [hEq] at hGaussBound
  have hInputMean : (∫ z, Y z ∂γ) ≤ B * V := by rw [hMean]; exact ha
  have hInputInt : Integrable (fun z ↦ Real.exp (q * (Y z - ∫ y, Y y ∂γ))) γ := by
    rw [hMean]
    exact hGauss.1
  have hInputLog : Real.log (∫ z, Real.exp (q * (Y z - ∫ y, Y y ∂γ)) ∂γ) ≤
      (2 * B / β) * V * q ^ 2 / m := by
    rw [hMean]
    exact hGaussBound
  have h := trialUpper_weylCount_centered_logExp_le L hβ hm hm₁ hD (B := B) (C := 2 * B / β) ht
    (div_nonneg (mul_nonneg (by norm_num) hB₀) hβ.le) hInputMean hInputInt hInputLog
  have hCountMean : (∫ x : CoherentPositionConfiguration (Torus L), (x.1 : ℝ) ∂ν) = a :=
    integral_weylDisplacedThermalPosition_count L hβ hm hD
  change Integrable (fun x ↦ Real.exp (t * ((x.1 : ℝ) - ∫ X, (X.1 : ℝ) ∂ν))) ν ∧
    Real.log (∫ x, Real.exp (t * ((x.1 : ℝ) - ∫ X, (X.1 : ℝ) ∂ν)) ∂ν) ≤
      (4 * (2 * B / β) + B) * V * t ^ 2 / m at h
  rw [hCountMean, show 4 * (2 * B / β) + B = 8 * B / β + B by ring] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- The mean density after the physical Jastrow tilt differs from the
massive thermal density plus the displacement by at most `O(u^(7/8))`.
The two-sided particle count exponential estimates follow from the full
Gaussian Cox law. -/
theorem trialUpper_weylScattering_countDensity_le_of_normalization (L : SideLength)
    {β₀ β u D : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ ≤ β) (hu : 0 < u) (hu₁ : u ≤ 1)
    (hSmall : 4 * u ^ (7 / 8 : ℝ) ≤ β₀) (hD : 0 ≤ D) (f : ScatteringTrialProfile L) (A B : ℝ) :
    let V := L.val ^ 3
    let m := u ^ (5 / 4 : ℝ)
    let ν := weylDisplacedThermalPosition L (hβ₀.trans_le hβ) (Real.rpow_pos_of_pos hu (5 / 4 : ℝ)) D
    let w := fun X : CoherentPositionConfiguration (Torus L) ↦ f.factor X.1 X.2 ^ 2
    let Z := ∫ x, w x ∂ν
    (-Real.log Z ≤ A * V * u ^ 3) → D + massiveIdealBoxDensity L β m ≤ B →
    abs (((∫ x, w x * (x.1 : ℝ) ∂ν) / Z) / V - (D + massiveIdealBoxDensity L β m)) ≤
      (A + (8 * B / β₀ + B)) * u ^ (7 / 8 : ℝ) := by
  intro V m ν w Z hNorm hDensity
  let t := u ^ (17 / 8 : ℝ)
  let C := 8 * B / β₀ + B
  have hm : 0 < m := Real.rpow_pos_of_pos hu (5 / 4 : ℝ)
  have hm₁ : m ≤ 1 := Real.rpow_le_one hu.le hu₁ (by norm_num)
  have ht : 0 < t := Real.rpow_pos_of_pos hu (17 / 8 : ℝ)
  have ht₁ : t ≤ 1 := Real.rpow_le_one hu.le hu₁ (by norm_num)
  have hβ' : 0 < β := hβ₀.trans_le hβ
  have hV : 0 < V := pow_pos L.property _
  have hMean : (∫ x : CoherentPositionConfiguration (Torus L), (x.1 : ℝ) ∂ν) =
      (D + massiveIdealBoxDensity L β m) * V := integral_weylDisplacedThermalPosition_count L hβ' hm hD
  have hB₀ : 0 ≤ B := hDensity.trans' (nonneg_of_mul_nonneg_left
    (hMean ▸ integral_nonneg (fun x : CoherentPositionConfiguration (Torus L) ↦ Nat.cast_nonneg x.1)) hV)
  have hSmall' : 4 * t ≤ β * m := by
    have hTm : t = u ^ (7 / 8 : ℝ) * m := by
      rw [show m = u ^ (5 / 4 : ℝ) from rfl, ← Real.rpow_add hu]
      norm_num [t]
    rw [hTm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hSmall.trans hβ) hm.le
  have hLog (s : ℝ) (hs : s ∈ ({-t, t} : Set ℝ)) :
      Integrable (fun x ↦ Real.exp (s * ((x.1 : ℝ) - ∫ y, (y.1 : ℝ) ∂ν))) ν ∧
      Real.log (∫ x, Real.exp (s * ((x.1 : ℝ) - ∫ y, (y.1 : ℝ) ∂ν)) ∂ν) ≤ C * V * t ^ 2 / m := by
    have hAbs : |s| = t := by
      rcases (Set.mem_insert_iff.1 hs) with h | h
      · rw [h, abs_neg, abs_of_pos ht]
      · rw [Set.mem_singleton_iff.1 h, abs_of_pos ht]
    have hSq : s ^ 2 = t ^ 2 := by rw [← sq_abs, hAbs]
    have h := trialUpper_weylCount_logExp_le L hβ' hm hm₁ hD (hAbs ▸ ht₁) (hAbs ▸ hSmall') hDensity
    rw [hMean]
    refine ⟨h.1, h.2.trans ?_⟩
    rw [hSq]
    apply div_le_div_of_nonneg_right _ hm.le
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ hV.le) (sq_nonneg _)
    exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) hβ₀ hβ) _
  have h := trialUpper_weylScattering_countDensity_le L hβ' hu hD f A C hNorm hLog
  rw [hMean, mul_div_cancel_right₀ _ hV.ne'] at h
  exact h

end
end BoseEinstein
