import BoseEinstein.CanonicalSharpGlobalStitch
import BoseEinstein.CanonicalSupportAboveSaturation

/-! # Global canonical support in the original physical units -/

namespace BoseEinstein

open Filter
open scoped Topology

noncomputable section

/-- In the thermodynamic-then-dilute order the exact bulk derivative gives a
supporting line for every physical particle sector, with any positive
tolerance at each fixed dilute parameter. Forbidden sectors have infinite
free energy. -/
theorem eventually_physical_canonicalSupportingLine
    {ι : Type*} {l : Filter ι} (v : Interaction) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (T : ι → Temperature) (hρ₀ : Tendsto ρ l (𝓝 0))
    {β₀ b₀ : ℝ} (hβ₀ : 0 < β₀)
    (hβ : ∀ᶠ i in l, β₀ ≤ scaledInverseTemperature (ρ i) (T i))
    (hb : Tendsto (fun i ↦ zetaThreeHalves * scaledInverseTemperature (ρ i) (T i) ^ (-(3 / 2 : ℝ)))
      l (𝓝 b₀))
    (ε : ι → ℝ) (hε : ∀ᶠ i in l, 0 < ε i) :
    ∀ᶠ i in l, ∀ᶠ B in thermodynamic (ρ i), ∀ j : ℕ,
      ((canonicalFreeEnergy B v (T i) + deriv (canonicalBulkFreeEnergy v (T i)) (ρ i) *
        ((j : ℝ) - B.particles) - ε i * |(j : ℝ) - B.particles| : ℝ) : EReal) ≤
        canonicalFreeEnergyEReal (B.withParticles j) v (T i) := by
  let A (i : ι) := canonicalKineticDilationAmplitude (densityDilationScale (hρ i))
  let δ (i : ι) := ε i * (A i).val
  have hδ : ∀ᶠ i in l, 0 < δ i := hε.mono fun i hi ↦ mul_pos hi (A i).property
  have hScaled := eventually_densityDilation_canonicalSupportingLine_across_saturation
    v ρ hρ T hρ₀ hβ₀ hβ hb δ hδ
  have hSupport := eventually_canonicalSharpSupportingLine_of_dilated_support v ρ hρ T hρ₀ δ hScaled
  filter_upwards [hSupport] with i hi
  filter_upwards [hi] with B hB j
  have h := hB j
  change ((canonicalFreeEnergy B v (T i) + deriv (canonicalBulkFreeEnergy v (T i)) (ρ i) *
    ((j : ℝ) - B.particles) - (δ i / (A i).val) * |(j : ℝ) - B.particles| : ℝ) : EReal) ≤ _ at h
  rwa [show δ i / (A i).val = ε i from mul_div_cancel_right₀ _ (A i).property.ne'] at h

end
end BoseEinstein
