import BoseEinstein.CanonicalSelectedHusimiLowFieldMoment
import BoseEinstein.CanonicalSelectedHusimiPhaseMoments

/-!
# The low-field phase limit from the canonical intensity moments
-/

namespace BoseEinstein

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- The actual low-mode marginal converges in characteristic to the
uniform phase with squared radius `d` when its intensity and fourth
moment satisfy the two asymptotic bounds. -/
theorem tendsto_husimiLowFieldCharacteristic_circle_of_moments
    {ι : Type*} {l : Filter ι} {b : ι → Box} {v : ι → Interaction}
    (s : ∀ i, SectorSpectralTrial (b i) (v i)) (S T : ι → Finset Mode) (a : ℂ)
    {d : ℝ} (hd : 0 ≤ d) {ε₂ ε₄ : ι → ℝ}
    (h₂ : Tendsto ε₂ l (𝓝 0)) (h₄ : Tendsto ε₄ l (𝓝 0))
    (hI₄ : ∀ᶠ i in l, Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) ((s i).husimiLowFieldMeasure (S i) (T i)))
    (hLower : ∀ᶠ i in l, d - ε₂ i ≤ ∫ z, ‖z‖ ^ 2 ∂(s i).husimiLowFieldMeasure (S i) (T i))
    (hUpper : ∀ᶠ i in l, (∫ z, ‖z‖ ^ 4 ∂(s i).husimiLowFieldMeasure (S i) (T i)) ≤ d ^ 2 + ε₄ i) :
    Tendsto (fun i ↦ ∫ z, husimiLowFieldCharacteristic (b i).side (S i) a z
      ∂((s i).selectedHusimiSplitMeasure (S i) (T i)).fst) l
      (𝓝 (∫ u : Circle, husimiFieldPhase a ((u : ℂ) * (Real.sqrt d : ℂ)) ∂husimiPhaseHaar)) := by
  have hError : Tendsto (fun i ↦ (2 * ‖a‖) * Real.sqrt (Real.sqrt (ε₄ i + 2 * d * ε₂ i))) l (𝓝 0) := by
    simpa only [mul_zero, add_zero, Real.sqrt_zero] using ((h₄.add (h₂.const_mul (2 * d))).sqrt.sqrt.const_mul (2 * ‖a‖))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hError
    (Eventually.of_forall (fun _ ↦ norm_nonneg _))
  filter_upwards [hI₄, hLower, hUpper] with i hi₄ hlo hup
  exact (s i).norm_integral_husimiLowField_sub_circle_le_of_moments (S i) (T i) a hd
    ((s i).integrable_husimiLowField_norm_sq (S i) (T i)) hi₄ hlo hup

end
end BoseEinstein
