import BoseEinstein.ScatteringTrialFiniteBornCox
import BoseEinstein.ScatteringTrialCoherentContinuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# The full massive Weyl state has the Gaussian Cox position law
-/

namespace BoseEinstein

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology

noncomputable section

local instance (L : SideLength) : MeasurableSpace (ScatteringTorusOrbital L) := borel _

local instance (L : SideLength) : BorelSpace (ScatteringTorusOrbital L) := ⟨rfl⟩

/-- The physical displacement supported in the torus zero mode. -/
def scatteringTorusShift (L : SideLength) (D : ℝ) : ScatteringTorusOrbital L :=
  constantOrbitalDisplacement L D • scatteringTorusMode L 0

theorem scatteringTorusShift_ae (L : SideLength) {D : ℝ} (hD : 0 ≤ D) :
    scatteringTorusShift L D =ᵐ[volume] fun _ ↦ (Real.sqrt D : ℂ) := by
  filter_upwards [Lp.coeFn_smul (constantOrbitalDisplacement L D) (scatteringTorusMode L 0),
    scatteringTorusMode_ae L 0] with x hx hplane
  rw [scatteringTorusShift, hx, Pi.smul_apply, smul_eq_mul, hplane, planeWave_zero,
    constantOrbitalDisplacement, Real.sqrt_mul hD, Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀, mul_one]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pow_pos L.property 3)).ne'

private def scatteringTorusCoxKernel (L : SideLength) (u : ScatteringTorusOrbital L) :
    Measure (CoherentPositionConfiguration (Torus L)) :=
  coherentPoissonPosition (coherentIntensity volume u)

private instance (L : SideLength) (u : ScatteringTorusOrbital L) :
    IsProbabilityMeasure (scatteringTorusCoxKernel L u) := by
  have h := (Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  let : IsFiniteMeasure (coherentIntensity volume u) := isFiniteMeasure_coherentIntensity _ _ h
  unfold scatteringTorusCoxKernel
  infer_instance

private theorem measurable_scatteringTorusCoxKernel (L : SideLength) :
    Measurable (scatteringTorusCoxKernel L) :=
  Measure.measurable_of_measurable_coe _ (fun _ hS ↦
    (continuous_coherentPoissonPosition_orbital_apply L hS).measurable)

/-- Position process obtained by Poisson sampling the squared shifted
physical Fourier series with its full thermal Gaussian mode law. -/
def scatteringMassiveGaussianCoxPosition (L : SideLength) (β m D : ℝ) :
    Measure (CoherentPositionConfiguration (Torus L)) :=
  (scatteringMassiveCoherentModeLaw L β m).bind
    (fun z ↦ scatteringTorusCoxKernel L (scatteringTorusShift L D + scatteringTorusOrbital L z))

private theorem finite_coxKernel_shift_eq (L : SideLength) (A : Finset Mode)
    {D : ℝ} (hD : 0 ≤ D) (z : Mode → ℂ) :
    scatteringTorusCoxKernel L (scatteringTorusShift L D + scatteringFiniteTorusOrbital L A z) =
      coherentPoissonPosition (coherentIntensity volume
        (fun x ↦ (Real.sqrt D : ℂ) + scatteringFiniteModeAmplitude L A (A.restrict z) x)) := by
  unfold scatteringTorusCoxKernel
  congr 1
  apply withDensity_congr_ae
  filter_upwards [Lp.coeFn_add (scatteringTorusShift L D) (scatteringFiniteTorusOrbital L A z),
    scatteringTorusShift_ae L hD, scatteringFiniteTorusOrbital_ae L A z] with x hx hs hf
  rw [hx, Pi.add_apply, hs, hf]

private theorem tendsto_weylTruncatedPosition_apply (L : SideLength) {β m : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (D : ℝ) {S : Set (CoherentPositionConfiguration (Torus L))}
    (hS : MeasurableSet S) :
    Tendsto (fun A ↦ weylDisplacedThermalTruncatedPosition L hβ hm D A S)
      atTop (𝓝 (weylDisplacedThermalPosition L hβ hm D S)) := by
  let P := weylDisplacedThermalPosition L hβ hm D
  let P' := weylDisplacedThermalTruncatedPosition L hβ hm D
  have hTV := tendsto_weylDisplacedThermalTruncatedPosition_totalVariation L hβ hm D
  have hBound (A : Finset Mode) :
      ENNReal.ofReal ‖(P' A).real S - P.real S‖ ≤
      ((P' A).toSignedMeasure - P.toSignedMeasure).totalVariation univ := by
    let q := (P' A).toSignedMeasure - P.toSignedMeasure
    have he : q S = (P' A).real S - P.real S := by
      simp [q, Measure.toSignedMeasure_apply_measurable hS, measureReal_def]
    rw [← he, ofReal_norm]
    exact (q.enorm_le_totalVariation S).trans (measure_mono (subset_univ S))
  have hZero : Tendsto (fun A ↦ ENNReal.ofReal ‖(P' A).real S - P.real S‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTV (fun _ ↦ bot_le) hBound
  have hn := ENNReal.continuousAt_toReal ENNReal.zero_ne_top |>.tendsto.comp hZero
  have hReal : Tendsto (fun A ↦ (P' A).real S) atTop (𝓝 (P.real S)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_zero, dist_eq_norm] using hn
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hReal
  change Tendsto (fun A ↦ ENNReal.ofReal (((P' A) S).toReal)) atTop
    (𝓝 (ENNReal.ofReal ((P S).toReal))) at h
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using h

set_option maxHeartbeats 1200000 in
/-- Exact Gaussian Cox identification of the physical position
measurement in the full, countably infinite massive Weyl state. -/
theorem weylDisplacedThermalPosition_eq_gaussianCox
    (L : SideLength) {β m D : ℝ} (hβ : 0 < β) (hm : 0 < m) (hD : 0 ≤ D) :
    weylDisplacedThermalPosition L hβ hm D = scatteringMassiveGaussianCoxPosition L β m D := by
  let μ := scatteringMassiveCoherentModeLaw L β m
  let c := scatteringTorusShift L D
  let K := scatteringTorusCoxKernel L
  let A := scatteringCoherentModeExhaustion
  ext S hS
  let F (i : ℕ) (z : Mode → ℂ) := K (c + scatteringFiniteTorusOrbital L (A i) z) S
  let f (z : Mode → ℂ) := K (c + scatteringTorusOrbital L z) S
  have hC := continuous_coherentPoissonPosition_orbital_apply L hS
  have hc : Measurable (fun u : ScatteringTorusOrbital L ↦ c + u) :=
    (continuous_const.add continuous_id).measurable
  have hF (i) : Measurable (F i) :=
    hC.measurable.comp (hc.comp (measurable_scatteringFiniteTorusOrbital L (A i)))
  have hFA : ∀ᵐ z ∂μ, Tendsto (fun i ↦ F i z) atTop (𝓝 (f z)) := by
    filter_upwards [ae_memℓp_scatteringMassiveCoherentModeLaw L hβ hm] with z hz
    exact hC.continuousAt.tendsto.comp
      (tendsto_const_nhds.add ((tendsto_scatteringFiniteTorusOrbital L hz).comp
        tendsto_scatteringCoherentModeExhaustion))
  have hBound (i : ℕ) (z : Mode → ℂ) : F i z ≤ 1 := by
    exact (measure_mono (subset_univ S)).trans_eq (measure_univ (μ := K (c +
      scatteringFiniteTorusOrbital L (A i) z)))
  have hInt := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := F) (f := f)
    (fun _ ↦ 1) hF (fun i ↦ Eventually.of_forall (hBound i)) (by simp [μ]) hFA
  have hFinal : scatteringMassiveGaussianCoxPosition L β m D S = ∫⁻ z, f z ∂μ := by
    unfold scatteringMassiveGaussianCoxPosition
    exact Measure.bind_apply hS ((measurable_scatteringTorusCoxKernel L).comp_aemeasurable
      (hc.comp_aemeasurable (aemeasurable_scatteringTorusOrbital L hβ hm)))
  have hFinite (i) : weylDisplacedThermalTruncatedPosition L hβ hm D (A i) S = ∫⁻ z, F i z ∂μ := by
    rw [weylDisplacedThermalTruncatedPosition_eq_cox L (A i)
      (scatteringCoherentModeExhaustion_has_zero i) hβ hm hD]
    let G (z : A i → ℂ) := coherentPoissonPosition (coherentIntensity volume
      (fun x ↦ (Real.sqrt D : ℂ) + scatteringFiniteModeAmplitude L (A i) z x))
    have hG : Measurable G := by
      let j (z : A i → ℂ) (k : Mode) := if hk : k ∈ A i then z ⟨k, hk⟩ else 0
      have hj : Measurable j := measurable_pi_iff.mpr (fun k ↦ by
        by_cases hk : k ∈ A i
        · simpa only [j, dite_eq_left hk] using (measurable_pi_apply (⟨k, hk⟩ : A i))
        · simp [j, hk])
      have he (z : A i → ℂ) : (A i).restrict (j z) = z := by
        funext k
        exact dite_eq_left k.property
      have hG' : G = fun z ↦ K (c + scatteringFiniteTorusOrbital L (A i) (j z)) := by
        funext z
        exact ((finite_coxKernel_shift_eq L (A i) hD (j z)).trans (congrArg G (he z))).symm
      rw [hG']
      exact (measurable_scatteringTorusCoxKernel L).comp
        (hc.comp ((measurable_scatteringFiniteTorusOrbital L (A i)).comp hj))
    have hGS : Measurable (fun z ↦ G z S) := (Measure.measurable_coe hS).comp hG
    rw [Measure.bind_apply hS hG.aemeasurable, ← scatteringMassiveCoherentModeLaw_map_restrict,
      lintegral_map hGS (Finset.measurable_restrict _)]
    exact lintegral_congr (fun z ↦ congrArg (fun P : Measure _ ↦ P S)
      (finite_coxKernel_shift_eq L (A i) hD z).symm)
  rw [hFinal]
  refine tendsto_nhds_unique ((tendsto_weylTruncatedPosition_apply L hβ hm D hS).comp
    tendsto_scatteringCoherentModeExhaustion) ?_
  exact hInt.congr (fun i ↦ (hFinite i).symm)

end
end BoseEinstein

