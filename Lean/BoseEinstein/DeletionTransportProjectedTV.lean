import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Total variation of projected laws and mixtures

A measurable projection can only decrease the total variation of a difference
of laws. Taking a mixture with common weights averages the bounds on the
component differences.
-/

namespace BoseEinstein

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}

/-- An integrable nonnegative density defines the same law as a positive
measure coerced to a signed measure or as a signed density. -/
theorem deletion_withDensity_toSignedMeasure {f : X → ℝ} (hf : Integrable f μ)
    (hNonneg : 0 ≤ᵐ[μ] f) :
    @Measure.toSignedMeasure X _ (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (isFiniteMeasure_withDensity_ofReal hf.2) = μ.withDensityᵥ f := by
  let _ := isFiniteMeasure_withDensity_ofReal hf.2
  have hFinite : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact measure_ne_top _ _
  rw [← withDensityᵥ_toReal hf.aemeasurable.ennreal_ofReal hFinite]
  apply WithDensityᵥEq.congr_ae
  filter_upwards [hNonneg] with x hx
  exact ENNReal.toReal_ofReal hx

/-- Push-forward commutes with interpreting a finite positive law as a signed measure. -/
theorem deletion_toSignedMeasure_map {ν : Measure X} [IsFiniteMeasure ν]
    {φ : X → Y} (hφ : Measurable φ) :
    (ν.map φ).toSignedMeasure = ν.toSignedMeasure.map φ := by
  ext s hs
  rw [Measure.toSignedMeasure_apply_measurable hs, VectorMeasure.map_apply _ hφ hs,
    Measure.toSignedMeasure_apply_measurable (hφ hs), measureReal_def, measureReal_def,
    Measure.map_apply hφ hs]

/-- A push-forward identity for finite positive densities also holds as an identity
of signed densities. -/
theorem deletion_map_withDensityVec_of_eq {ν : Measure Y} {φ : X → Y}
    (hφ : Measurable φ) {f : X → ℝ} {g : Y → ℝ}
    (hf : Integrable f μ) (hg : Integrable g ν) (hf₀ : 0 ≤ᵐ[μ] f) (hg₀ : 0 ≤ᵐ[ν] g)
    (hEq : (μ.withDensity fun x ↦ ENNReal.ofReal (f x)).map φ =
      ν.withDensity fun y ↦ ENNReal.ofReal (g y)) :
    (μ.withDensityᵥ f).map φ = ν.withDensityᵥ g := by
  let _ := isFiniteMeasure_withDensity_ofReal hf.2
  let _ := isFiniteMeasure_withDensity_ofReal hg.2
  rw [← deletion_withDensity_toSignedMeasure hf hf₀, ← deletion_withDensity_toSignedMeasure hg hg₀,
    ← deletion_toSignedMeasure_map hφ]
  ext t ht
  rw [Measure.toSignedMeasure_apply_measurable ht, Measure.toSignedMeasure_apply_measurable ht,
    measureReal_def, measureReal_def, hEq]

/-- After a measurable projection, the total variation is bounded by the
integral of the absolute difference of the two original densities. -/
theorem deletionProjected_totalVariation_le {φ : X → Y} (hφ : Measurable φ) {f g : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    SignedMeasure.totalVariation ((μ.withDensityᵥ f).map φ - (μ.withDensityᵥ g).map φ) univ ≤
      ENNReal.ofReal (∫ x, |f x - g x| ∂μ) := by
  have hDiff : Integrable (fun x ↦ f x - g x) μ := hf.sub hg
  have hMap := (VectorMeasure.mapGm φ : SignedMeasure X →+ SignedMeasure Y).map_sub
    (μ.withDensityᵥ f) (μ.withDensityᵥ g)
  change (μ.withDensityᵥ f - μ.withDensityᵥ g).map φ =
    (μ.withDensityᵥ f).map φ - (μ.withDensityᵥ g).map φ at hMap
  rw [← hMap, ← withDensityᵥ_sub' hf hg, SignedMeasure.totalVariation_eq_variation]
  calc
    _ ≤ (((μ.withDensityᵥ fun x ↦ f x - g x).variation).map φ) univ :=
      VectorMeasure.variation_map_le _
    _ = _ := by
      rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ,
        Measure.variation_withDensityᵥ hDiff, withDensity_apply _ MeasurableSet.univ,
        setLIntegral_univ]
      simpa only [Real.norm_eq_abs] using (ofReal_integral_norm_eq_lintegral_enorm hDiff).symm

/-- For two finite mixtures with the same nonnegative weights, the bound
on total variation is the weighted sum of the component bounds. -/
theorem deletionMixture_totalVariation_le {I : Type*} (s : Finset I) (w : I → ℝ)
    (P Q : I → SignedMeasure Y) (ε : I → ℝ≥0∞) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hε : ∀ i ∈ s, (P i - Q i).totalVariation univ ≤ ε i) :
    ((∑ i ∈ s, w i • P i) - ∑ i ∈ s, w i • Q i).totalVariation univ ≤
      ∑ i ∈ s, ENNReal.ofReal (w i) * ε i := by
  have hMix : (∑ i ∈ s, w i • P i) - ∑ i ∈ s, w i • Q i = ∑ i ∈ s, w i • (P i - Q i) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
  rw [hMix, SignedMeasure.totalVariation_eq_variation]
  calc
    _ ≤ (∑ i ∈ s, (w i • (P i - Q i)).variation) univ :=
      VectorMeasure.variation_finsetSum_le s _ _
    _ = ∑ i ∈ s, ENNReal.ofReal (w i) * (P i - Q i).totalVariation univ := by
      rw [Measure.finsetSum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [VectorMeasure.variation_smul, Measure.coe_nnreal_smul_apply,
        ← SignedMeasure.totalVariation_eq_variation, ← enorm_eq_nnnorm, ← ofReal_norm,
        Real.norm_of_nonneg (hw i hi)]
    _ ≤ _ := Finset.sum_le_sum fun i hi ↦ by
      gcongr
      exact hε i hi

end
end BoseEinstein
