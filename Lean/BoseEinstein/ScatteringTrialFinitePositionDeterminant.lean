import BoseEinstein.ScatteringTrialPhysicalFiniteGaussian

/-!
# The determinant formula for the actual finite Weyl position measure
-/

namespace BoseEinstein

open MeasureTheory Filter Set WithLp
open scoped ENNReal BigOperators ComplexConjugate ComplexOrder Matrix
open private measurable_scatteringTorusCoxKernel scatteringTorusCoxKernel finite_coxKernel_shift_eq
  from BoseEinstein.ScatteringTrialFullGaussianPosition

noncomputable section

local instance scatteringFiniteDeterminantOrbitalMeasurableSpace (L : SideLength) :
    MeasurableSpace (ScatteringTorusOrbital L) := borel _

local instance scatteringFiniteDeterminantOrbitalBorelSpace (L : SideLength) :
    BorelSpace (ScatteringTorusOrbital L) := ⟨rfl⟩

private theorem measurable_finiteShiftedCox (L : SideLength) (A : Finset Mode) {D : ℝ} (hD : 0 ≤ D) :
    Measurable (fun z : A → ℂ ↦ coherentPoissonPosition (coherentIntensity volume
      (fun x ↦ (Real.sqrt D : ℂ) + scatteringFiniteModeAmplitude L A z x))) := by
  let j (z : A → ℂ) (k : Mode) := if hk : k ∈ A then z ⟨k, hk⟩ else 0
  have hj : Measurable j := measurable_pi_iff.mpr (fun k ↦ by
    by_cases hk : k ∈ A
    · simpa only [j, dite_eq_left hk] using (measurable_pi_apply (⟨k, hk⟩ : A))
    · simp [j, hk])
  have he (z : A → ℂ) : A.restrict (j z) = z := by
    funext k
    exact dite_eq_left k.property
  have hEq : (fun z : A → ℂ ↦ coherentPoissonPosition (coherentIntensity volume
      (fun x ↦ (Real.sqrt D : ℂ) + scatteringFiniteModeAmplitude L A z x))) =
      fun z ↦ scatteringTorusCoxKernel L (scatteringTorusShift L D + scatteringFiniteTorusOrbital L A (j z)) := by
    funext z
    rw [finite_coxKernel_shift_eq L A hD (j z), he]
  rw [hEq]
  have hc : Measurable (fun u : ScatteringTorusOrbital L ↦ scatteringTorusShift L D + u) :=
    (continuous_const.add continuous_id).measurable
  exact (measurable_scatteringTorusCoxKernel L).comp (hc.comp
    ((measurable_scatteringFiniteTorusOrbital L A).comp hj))

private theorem coherentPoissonPosition_generating_weighted {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] {g : Ω → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1)
    {φ : Ω → ℂ} (hφ : Measurable φ) (hφ₂ : Integrable (fun x ↦ ‖φ x‖ ^ 2) μ) :
    (∫⁻ X, ∏ i, g (X.2 i) ∂coherentPoissonPosition (coherentIntensity μ φ)) =
      ENNReal.ofReal (Real.exp (-(∫⁻ x, (1 - g x) * ENNReal.ofReal (‖φ x‖ ^ 2) ∂μ).toReal)) := by
  let ν := coherentIntensity μ φ
  let : IsFiniteMeasure ν := isFiniteMeasure_coherentIntensity μ φ hφ₂
  have hν : (∫⁻ x, g x ∂ν) ≤ ν univ := by
    simpa only [lintegral_const, one_mul] using lintegral_mono (μ := ν) hg₁
  have hfin := hν.trans_lt (measure_lt_top ν univ)
  have hsub : (∫⁻ x, (1 - g x) ∂ν) = ν univ - ∫⁻ x, g x ∂ν := by
    rw [lintegral_sub hg hfin.ne (Eventually.of_forall hg₁), lintegral_const, one_mul]
  have hDen : (∫⁻ x, (1 - g x) ∂ν) =
      ∫⁻ x, (1 - g x) * ENNReal.ofReal (‖φ x‖ ^ 2) ∂μ := by
    have hg' : Measurable (fun x ↦ 1 - g x) := measurable_const.sub hg
    rw [show ν = μ.withDensity (fun x ↦ ENNReal.ofReal (‖φ x‖ ^ 2)) from rfl,
      lintegral_withDensity_eq_lintegral_mul _ (hφ.norm.pow_const 2).ennreal_ofReal hg']
    exact lintegral_congr (fun _ ↦ mul_comm _ _)
  rw [coherentPoissonPosition_generating ν hg hfin.ne, ← hDen, hsub,
    ENNReal.toReal_sub_of_le hν (measure_ne_top _ _), measureReal_def, neg_sub]

/-- Gaussian determinant and source factor for the actual finite
vacuum-replacement Weyl measurement. -/
theorem lintegral_weylDisplacedThermalTruncatedPosition_determinant
    (L : SideLength) (A : Finset Mode) (hA : (0 : Mode) ∈ A)
    {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D)
    {g : Torus L → ℝ≥0∞} (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    let W := scatteringFourierWeight L A (show Measurable (fun x ↦ 1 - g x) from measurable_const.sub hg)
      (fun _ ↦ tsub_le_self)
    let T := scatteringThermalNoiseMatrix (fun k : A ↦ massiveIdealModeWeight L β m k.val)
    let d := toLp 2 (scatteringFiniteThermalDisplacement L A D)
    (∫⁻ X, ∏ i, g (X.2 i) ∂weylDisplacedThermalTruncatedPosition L hβ hm D A) =
      ENNReal.ofReal (((scatteringGaussianPrecision W T).det.re)⁻¹ *
        Real.exp (-scatteringGaussianSource W T d)) := by
  intro W T d
  let q (k : A) := massiveIdealModeWeight L β m k.val
  let F (X : CoherentPositionConfiguration (Torus L)) := ∏ i, g (X.2 i)
  let J (z : A → ℂ) := coherentPoissonPosition (coherentIntensity volume
    (fun x ↦ (Real.sqrt D : ℂ) + scatteringFiniteModeAmplitude L A z x))
  let d₀ := scatteringFiniteThermalDisplacement L A D
  have hF : Measurable F := measurable_coherentPosition_of_sectors (fun n ↦
    Finset.measurable_fun_prod Finset.univ (fun i _ ↦ hg.comp (measurable_pi_apply i)))
  have hJ : Measurable J := measurable_finiteShiftedCox L A hD
  rw [weylDisplacedThermalTruncatedPosition_eq_cox L A hA hβ hm hD]
  change (∫⁻ X, F X ∂(scatteringFiniteModeCoherentLaw q).bind J) = _
  rw [Measure.lintegral_bind hJ.aemeasurable hF.aemeasurable]
  have hg' : Measurable (fun x ↦ 1 - g x) := measurable_const.sub hg
  refine (lintegral_congr (fun z ↦ ?_)).trans
    (lintegral_scatteringFinitePhysicalGaussian_weight L A hg' (fun _ ↦ tsub_le_self) q d₀)
  have hAφ (x : Torus L) := scatteringFiniteModeAmplitude_add_displacement L A hA hD z x
  unfold J
  simp_rw [← hAφ]
  have hφ : Measurable (scatteringFiniteModeAmplitude L A (d₀ + z)) :=
    ((continuous_scatteringFiniteModeAmplitude L A).comp
      (continuous_const.prodMk continuous_id)).measurable
  exact coherentPoissonPosition_generating_weighted volume hg hg₁ hφ
    (sq_integrable_scatteringFiniteModeAmplitude L A (d₀ + z))

end
end BoseEinstein

