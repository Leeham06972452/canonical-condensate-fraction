import BoseEinstein.SparseFieldTiltedStationarity
import BoseEinstein.SparseFieldTimeCut
import BoseEinstein.TorusHeatConvolution

/-! Normalizing the physical cut field tests and the free Gaussian packet. -/

namespace BoseEinstein

open MeasureTheory Filter Set
open OAI.HardSphere
open scoped ENNReal

noncomputable section

private theorem measurable_canonicalStaticFieldCutOneBodyDensity' (b : Box) (v : Interaction)
    (T : Temperature) {f : Torus b.side → ℝ} (hf : Measurable f) (s : ℝ) :
    Measurable (canonicalStaticFieldCutOneBodyDensity b v T f s) := by
  unfold canonicalStaticFieldCutOneBodyDensity
  exact Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_canonicalStaticFieldCutConfigurationDensity b v T hf s).comp
      (splitRootConfiguration b i).symm.measurable).lintegral_prod_right'

set_option maxHeartbeats 1700000 in
/-- The normalized raw cut field is the smearing of the actual tilted one-body density. -/
theorem lintegral_canonicalStaticFieldCutField_eq_oneBodyDensity (b : Box) (v : Interaction)
    (T : Temperature) (hZ : 0 < interactionPartitionFunction b v T)
    {f : Torus b.side → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ x, |f x| ≤ C) (s : ℝ)
    {g : Torus b.side → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) :
    let μ := canonicalStaticFieldLoopMeasure b v T f s
    (μ univ)⁻¹ * (∫⁻ p, ENNReal.ofReal (cutFieldSum b g p.2.1.1) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (g x) * canonicalStaticFieldCutOneBodyDensity b v T f s x := by
  intro μ
  let ν := canonicalStaticFieldTiltedLaw b v T f s
  let G (i : Fin b.particles) (p : CanonicalLoopSample b) := ENNReal.ofReal (g (p.2.1.1 i))
  let D := canonicalStaticFieldCutOneBodyDensity b v T f s
  have hD : Measurable D := measurable_canonicalStaticFieldCutOneBodyDensity' b v T hf s
  have hG (i : Fin b.particles) : Measurable (G i) :=
    hg.ennreal_ofReal.comp ((measurable_pi_apply i).comp measurable_snd.fst.fst)
  have hObs : (fun p : CanonicalLoopSample b ↦ ENNReal.ofReal (cutFieldSum b g p.2.1.1)) = fun p ↦ ∑ i, G i p :=
    funext fun p ↦ ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hg₀ (p.2.1.1 i))
  have hν : ν = (μ univ)⁻¹ • μ := canonicalStaticFieldTiltedLaw_eq_normalize b v T hf hfC hZ s
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← hν, hObs, lintegral_finsetSum _ (fun i _ ↦ hG i)]
  have hEval (i : Fin b.particles) : (∫⁻ p, G i p ∂ν) =
      ∫⁻ x, ENNReal.ofReal (g x) ∂ν.map (fun p ↦ p.2.1.1 i) :=
    (lintegral_map hg.ennreal_ofReal ((measurable_pi_apply i).comp measurable_snd.fst.fst)).symm
  simp_rw [hEval]
  rw [← lintegral_finsetSum_measure, map_canonicalStaticFieldTiltedLaw_cut_oneBody_eq_withDensity b v T hf hfC hZ s,
    lintegral_withDensity_eq_lintegral_mul _ hD hg.ennreal_ofReal]
  exact lintegral_congr (fun x ↦ mul_comm _ _)

/-- The free Gaussian column has unit mass and its squared mass is the heat return. -/
theorem freeTorusHeatColumn_mass_and_sq (L : SideLength) {l : ℝ} (hl : 0 < l) (z : Torus L) :
    let g (x : Torus L) := (freeTorusHeatKernel L l x z).toReal
    (∫⁻ x, ENNReal.ofReal (g x)) = 1 ∧
      (∫⁻ x, ENNReal.ofReal (g x ^ 2)) = freeTorusHeatKernel L (l + l) z z := by
  intro g
  have h (x : Torus L) : ENNReal.ofReal (g x) = freeTorusHeatKernel L l x z :=
    ENNReal.ofReal_toReal (freeTorusHeatKernel_ne_top L hl x z)
  refine ⟨by simp_rw [h]; exact lintegral_freeTorusHeatKernel_left L hl z, ?_⟩
  have hSq (x : Torus L) : ENNReal.ofReal (g x ^ 2) =
      freeTorusHeatKernel L l z x * freeTorusHeatKernel L l x z := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, h, pow_two, freeTorusHeatKernel_symm L l z x]
  simp_rw [hSq]
  exact lintegral_freeTorusHeatKernel_convolution L hl hl z z

end
end BoseEinstein
