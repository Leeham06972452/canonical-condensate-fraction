import BoseEinstein.ScatteringTrialFullGaussianPosition

/-!
# Multiplicative position observables in the full Weyl state
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators
open private scatteringTorusCoxKernel measurable_scatteringTorusCoxKernel
  from BoseEinstein.ScatteringTrialFullGaussianPosition

noncomputable section

local instance (L : SideLength) : MeasurableSpace (ScatteringTorusOrbital L) := borel _

local instance (L : SideLength) : BorelSpace (ScatteringTorusOrbital L) := ⟨rfl⟩

/-- The random intensity of the full physical displaced thermal process. -/
def scatteringMassiveGaussianIntensity (L : SideLength) (D : ℝ) (z : Mode → ℂ) :
    Measure (Torus L) :=
  coherentIntensity volume (scatteringTorusShift L D + scatteringTorusOrbital L z : ScatteringTorusOrbital L)

instance (L : SideLength) (D : ℝ) (z : Mode → ℂ) :
    IsFiniteMeasure (scatteringMassiveGaussianIntensity L D z) :=
  isFiniteMeasure_coherentIntensity _ _
    ((Lp.memLp (scatteringTorusShift L D + scatteringTorusOrbital L z)).integrable_norm_pow
      (by decide : (2 : ℕ) ≠ 0))

/-- The multiplicative generating functional of the actual full
displaced thermal position measurement is the Laplace functional of
its shifted physical Gaussian intensity. -/
theorem lintegral_weylDisplacedThermalPosition_generating (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) {g : Torus L → ℝ≥0∞}
    (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    (∫⁻ X, ∏ i, g (X.2 i) ∂weylDisplacedThermalPosition L hβ hm D) =
      ∫⁻ z, ENNReal.ofReal (Real.exp
        ((∫⁻ x, g x ∂scatteringMassiveGaussianIntensity L D z).toReal -
          (scatteringMassiveGaussianIntensity L D z).real univ))
        ∂scatteringMassiveCoherentModeLaw L β m := by
  let c := scatteringTorusShift L D
  let O := scatteringTorusOrbital L
  let K := scatteringTorusCoxKernel L
  let F (X : CoherentPositionConfiguration (Torus L)) := ∏ i, g (X.2 i)
  have hF : Measurable F := measurable_coherentPosition_of_sectors (fun n ↦
    Finset.measurable_fun_prod Finset.univ (fun i _ ↦ hg.comp (measurable_pi_apply i)))
  have hShift : Measurable (fun u : ScatteringTorusOrbital L ↦ c + u) :=
    (continuous_const.add continuous_id).measurable
  have hK : AEMeasurable (fun z ↦ K (c + O z)) (scatteringMassiveCoherentModeLaw L β m) :=
    (measurable_scatteringTorusCoxKernel L).comp_aemeasurable
      (hShift.comp_aemeasurable (aemeasurable_scatteringTorusOrbital L hβ hm))
  rw [weylDisplacedThermalPosition_eq_gaussianCox L hβ hm hD, scatteringMassiveGaussianCoxPosition,
    Measure.lintegral_bind hK hF.aemeasurable]
  apply lintegral_congr
  intro z
  let ν := scatteringMassiveGaussianIntensity L D z
  change (∫⁻ X, ∏ i, g (X.2 i) ∂coherentPoissonPosition ν) = _
  have hFinite : (∫⁻ x, g x ∂ν) ≠ ∞ :=
    ((lintegral_mono hg₁).trans_lt (by simp [measure_lt_top])).ne
  exact coherentPoissonPosition_generating ν hg hFinite


/-- The Gaussian generating functional with a nonnegative spatial
multiplier (1-g) in its exponent. -/
theorem lintegral_weylDisplacedThermalPosition_gaussianLaplace (L : SideLength) {β m D : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) {g : Torus L → ℝ≥0∞}
    (hg : Measurable g) (hg₁ : ∀ x, g x ≤ 1) :
    (∫⁻ X, ∏ i, g (X.2 i) ∂weylDisplacedThermalPosition L hβ hm D) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (-(∫⁻ x,
        (1 - g x) * ENNReal.ofReal
          (‖(scatteringTorusShift L D + scatteringTorusOrbital L z : ScatteringTorusOrbital L) x‖ ^ 2)).toReal))
        ∂scatteringMassiveCoherentModeLaw L β m := by
  rw [lintegral_weylDisplacedThermalPosition_generating L hβ hm hD hg hg₁]
  apply lintegral_congr
  intro z
  let ν := scatteringMassiveGaussianIntensity L D z
  let u := scatteringTorusShift L D + scatteringTorusOrbital L z
  have hν : (∫⁻ x, g x ∂ν) ≤ ν univ := by
    simpa only [lintegral_const, one_mul] using lintegral_mono (μ := ν) hg₁
  have hfin := hν.trans_lt (measure_lt_top ν univ)
  have hsub : (∫⁻ x, (1 - g x) ∂ν) = ν univ - ∫⁻ x, g x ∂ν := by
    rw [lintegral_sub hg hfin.ne (Eventually.of_forall hg₁), lintegral_const, one_mul]
  have hd : Measurable (fun x ↦ ENNReal.ofReal (‖u x‖ ^ 2)) :=
    ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
  have hDen : (∫⁻ x, (1 - g x) ∂ν) =
      ∫⁻ x, (1 - g x) * ENNReal.ofReal (‖u x‖ ^ 2) := by
    change (∫⁻ x, (1 - g x) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (‖u x‖ ^ 2))) = _
    have hg' : Measurable (fun x ↦ 1 - g x) := measurable_const.sub hg
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hg']
    exact lintegral_congr (fun _ ↦ mul_comm _ _)
  change ENNReal.ofReal (Real.exp ((∫⁻ x, g x ∂ν).toReal - ν.real univ)) =
    ENNReal.ofReal (Real.exp (-(∫⁻ x, (1 - g x) * ENNReal.ofReal (‖u x‖ ^ 2)).toReal))
  rw [← hDen, hsub, ENNReal.toReal_sub_of_le hν (measure_ne_top _ _), measureReal_def, neg_sub]

end
end BoseEinstein

